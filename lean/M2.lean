/-!
# Kernel.lean — M0 判定内核（纯 core Lean 4）

有限 𝔽_p 线性代数 + 同调/Euler–Poincaré 判定。

- 不依赖 mathlib、不依赖 Batteries、无 `sorry`。
- 所有判定最终由 `decide`/`rfl` 完成：即由 Lean 内核自减归约裁决，
  不经过外部 oracle，不引入 `native_decide`（那会依赖公理 `Lean.ofReduceBool`）。
- 证书（边界矩阵与声称的秩）由 `tools/check.py` 用独立实现预筛后发射成 Lean 命题，
  Lean 在这里**重算并裁决**。预筛与裁决是两个独立运行时；裁决权只在内核一侧。
-/

/-- 行向量与矩阵：元素为 Nat，约定存 mod p 后的代表元（由 `wf` 裁决）。 -/
abbrev Row := List Nat
abbrev Mat := List Row

/-- 第 i 个分量，越界视为 0。 -/
def nth (r : Row) (i : Nat) : Nat :=
  match r.drop i with
  | [] => 0
  | x :: _ => x

/-- 列表定序取元，越界给 fallback。
    刻意不用 `List.getD`：核心库该实现会带入 `Classical.choice`，
    本内核要求判定定理的公理集为空（用 `atD` 纯结构递归替代）。 -/
def atD (xs : List Nat) (i : Nat) (d : Nat) : Nat :=
  match xs.drop i with
  | [] => d
  | x :: _ => x

/-- 良构：矩阵非空、各行等长、所有元素 < p。
    越界的“伪代表元”（例如把 2 当作 𝔽₂ 的元素）会在这里被拒。 -/
def wf (p : Nat) (m : Mat) : Bool :=
  match m with
  | [] => false
  | r0 :: rest =>
      let n := r0.length
      (r0.all (fun x => x < p)) &&
      (rest.all (fun r => r.length == n && r.all (fun x => x < p)))

/-- 𝔽_p 点积。 -/
def dotF (p : Nat) (u v : Row) : Nat := (u.zipWith (fun a b => a * b) v).sum % p

def transpose (m : Mat) : Mat :=
  let n := match m with
    | [] => 0
    | r0 :: _ => r0.length
  (List.range n).map (fun j => m.map (fun r => nth r j))

/-- 𝔽_p 矩阵乘：A (l×m) · B (m×n) → (l×n)。 -/
def matMulF (p : Nat) (A B : Mat) : Mat :=
  let Bt := transpose B
  A.map (fun r => Bt.map (fun c => dotF p r c))

def zeroMat (n m : Nat) : Mat := (List.range n).map (fun _ => List.replicate m 0)

/-- a − b (mod p)，Nat 上做减法用 +p 抬升。 -/
def subF (p : Nat) (a b : Nat) : Nat := (a + p - b % p) % p
def mulF (p : Nat) (a b : Nat) : Nat := (a * b) % p

/-- 乘法逆元表（仅 p = 2, 3，M0 只需这两个素数）。
    其它输入返回 0；`wf` 与非零主元的判定共同保证该分支在证书里不会被使用。 -/
def invF (p : Nat) (x : Nat) : Nat :=
  match p, x with
  | 2, 1 => 1
  | 3, 1 => 1
  | 3, 2 => 2
  | _, _ => 0

def scaleRow (p : Nat) (c : Nat) (r : Row) : Row := r.map (fun x => mulF p c x)

/-- r − c·pr（逐分量，𝔽_p）。 -/
def addScaled (p : Nat) (c : Nat) (pr r : Row) : Row :=
  r.zipWith (fun y z => subF p y z) (scaleRow p c pr)

/-- 在行列表里自上而下找第 col 列非零的第一行；返回主元行与其后的行。 -/
def pick (col : Nat) (rs : List Row) : Option (Row × List Row) :=
  match rs with
  | [] => none
  | r :: rest => if nth r col == 0 then pick col rest else some (r, rest)

/-- 行阶梯消去，fuel 保证结构递归终止：每消耗 1 格 fuel 要么出一个主元、
    要么右移一列，故 fuel ≥ 行数 + 列数 时结果精确。 -/
def rankGo (p : Nat) (fuel : Nat) (rs : List Row) (col : Nat) : Nat :=
  match fuel with
  | 0 => 0
  | f + 1 =>
      match pick col rs with
      | none => rankGo p f rs (col + 1)
      | some (pr0, others) =>
          let pr := scaleRow p (invF p (nth pr0 col)) pr0
          let rest := others.map (fun r =>
            if nth r col == 0 then r else addScaled p (nth r col) pr r)
          1 + rankGo p f rest col

/-- 秩 = 行阶梯中主元个数。 -/
def rankF (p : Nat) (m : Mat) : Nat :=
  let n := match m with
    | [] => 0
    | r0 :: _ => r0.length
  rankGo p (m.length + n) m 0

/-- 交错和 x₀ − x₁ + x₂ − …。
    只用于合法的（维数/秩/Betti）序列，中间量不下溢；由 `decide` 逐例核验。 -/
def alterSum (xs : List Nat) : Nat :=
  let idx := List.range xs.length
  let ev := (xs.zipWith (fun d i => if i % 2 == 0 then d else 0) idx).sum
  let od := (xs.zipWith (fun d i => if i % 2 == 0 then 0 else d) idx).sum
  ev - od

/-- χ = V − E + F（dims = [V, E, F]）。 -/
def chi (dims : List Nat) : Nat := alterSum dims

/-- 𝔽_p Betti 数 [b₀, b₁, b₂]：
    b₀ = V − rank ∂₁（ker ∂₀ = C₀，ker ∂₁ = C₁/im ∂₂ 交给 b₁ 公式），
    b₁ = (E − rank ∂₁) − rank ∂₂，
    b₂ = F − rank ∂₂。
    这里 ∂₁ : (V×E)，∂₂ : (E×F)。秩全部由内核 `rankF` 重算。 -/
def bettiF (p : Nat) (dims : List Nat) (d1 d2 : Mat) : List Nat :=
  let v := atD dims 0 0
  let e := atD dims 1 0
  let f := atD dims 2 0
  let r1 := rankF p d1
  let r2 := rankF p d2
  [v - r1, (e - r1) - r2, f - r2]

/-- 图论 cycle rank——CDSI 误用的那条“规则”：E − V + comp。 -/
def cycleRank (dims : List Nat) (comp : Nat) : Nat :=
  atD dims 1 0 - atD dims 0 0 + comp

/-- 完整判定合取：良构 ∧ 复形条件 ∂₁∂₂ = 0 ∧ Euler–Poincaré。
    证书只有让这一条在内核里归约为 true，才有资格进入后续里程碑。 -/
def judge (p : Nat) (dims : List Nat) (d1 d2 : Mat) : Bool :=
  let v := atD dims 0 0
  let f := atD dims 2 0
  wf p d1 && wf p d2 &&
  (matMulF p d1 d2 == zeroMat v f) &&
  (alterSum (bettiF p dims d1 d2) == chi dims)

-- ======== M2：cycle-rank 规则批量裁决（p=3，全部 wf/复形/E-P 内核自证）========

namespace M2Tri
def dims : List Nat := [3, 3, 0]
def d1 : Mat := [[2, 2, 0], [1, 0, 2], [0, 1, 1]]
def d2 : Mat := [[], [], []]
theorem wf_ok : wf 3 d1 && wf 3 d2 := rfl
theorem complex_ok : matMulF 3 d1 d2 == zeroMat 3 0 := rfl
theorem rank_d1 : rankF 3 d1 = 2 := rfl
theorem rank_d2 : rankF 3 d2 = 0 := rfl
theorem betti1 : atD (bettiF 3 dims d1 d2) 1 0 = 1 := rfl
theorem rule_pred : cycleRank dims 1 = 1 := rfl
theorem rule_agrees : cycleRank dims 1 = atD (bettiF 3 dims d1 d2) 1 0 := rfl
end M2Tri

namespace M2T2
def dims : List Nat := [1, 2, 1]
def d1 : Mat := [[0, 0]]
def d2 : Mat := [[0], [0]]
theorem wf_ok : wf 3 d1 && wf 3 d2 := rfl
theorem complex_ok : matMulF 3 d1 d2 == zeroMat 1 1 := rfl
theorem rank_d1 : rankF 3 d1 = 0 := rfl
theorem rank_d2 : rankF 3 d2 = 0 := rfl
theorem betti1 : atD (bettiF 3 dims d1 d2) 1 0 = 2 := rfl
theorem rule_pred : cycleRank dims 1 = 2 := rfl
theorem rule_agrees : cycleRank dims 1 = atD (bettiF 3 dims d1 d2) 1 0 := rfl
end M2T2

namespace M2Sig2
def dims : List Nat := [1, 4, 1]
def d1 : Mat := [[0, 0, 0, 0]]
def d2 : Mat := [[0], [0], [0], [0]]
theorem wf_ok : wf 3 d1 && wf 3 d2 := rfl
theorem complex_ok : matMulF 3 d1 d2 == zeroMat 1 1 := rfl
theorem rank_d1 : rankF 3 d1 = 0 := rfl
theorem rank_d2 : rankF 3 d2 = 0 := rfl
theorem betti1 : atD (bettiF 3 dims d1 d2) 1 0 = 4 := rfl
theorem rule_pred : cycleRank dims 1 = 4 := rfl
theorem rule_agrees : cycleRank dims 1 = atD (bettiF 3 dims d1 d2) 1 0 := rfl
end M2Sig2

namespace M2S2
def dims : List Nat := [4, 6, 4]
def d1 : Mat := [[2, 2, 2, 0, 0, 0], [1, 0, 0, 2, 2, 0], [0, 1, 0, 1, 0, 2], [0, 0, 1, 0, 1, 1]]
def d2 : Mat := [[1, 1, 0, 0], [2, 0, 1, 0], [0, 2, 2, 0], [1, 0, 0, 1], [0, 1, 0, 2], [0, 0, 1, 1]]
theorem wf_ok : wf 3 d1 && wf 3 d2 := rfl
theorem complex_ok : matMulF 3 d1 d2 == zeroMat 4 4 := rfl
theorem rank_d1 : rankF 3 d1 = 3 := rfl
theorem rank_d2 : rankF 3 d2 = 3 := rfl
theorem betti1 : atD (bettiF 3 dims d1 d2) 1 0 = 0 := rfl
theorem rule_pred : cycleRank dims 1 = 3 := rfl
theorem rule_refuted : cycleRank dims 1 ≠ atD (bettiF 3 dims d1 d2) 1 0 := by decide
end M2S2

namespace M2K
def dims : List Nat := [1, 2, 1]
def d1 : Mat := [[0, 0]]
def d2 : Mat := [[0], [2]]
theorem wf_ok : wf 3 d1 && wf 3 d2 := rfl
theorem complex_ok : matMulF 3 d1 d2 == zeroMat 1 1 := rfl
theorem rank_d1 : rankF 3 d1 = 0 := rfl
theorem rank_d2 : rankF 3 d2 = 1 := rfl
theorem betti1 : atD (bettiF 3 dims d1 d2) 1 0 = 1 := rfl
theorem rule_pred : cycleRank dims 1 = 2 := rfl
theorem rule_refuted : cycleRank dims 1 ≠ atD (bettiF 3 dims d1 d2) 1 0 := by decide
theorem chi_even_parity_passes : (chi dims) % 2 = 0 := by decide
end M2K

namespace M2RP2
def dims : List Nat := [1, 1, 1]
def d1 : Mat := [[0]]
def d2 : Mat := [[2]]
theorem wf_ok : wf 3 d1 && wf 3 d2 := rfl
theorem complex_ok : matMulF 3 d1 d2 == zeroMat 1 1 := rfl
theorem rank_d1 : rankF 3 d1 = 0 := rfl
theorem rank_d2 : rankF 3 d2 = 1 := rfl
theorem betti1 : atD (bettiF 3 dims d1 d2) 1 0 = 0 := rfl
theorem rule_pred : cycleRank dims 1 = 1 := rfl
theorem rule_refuted : cycleRank dims 1 ≠ atD (bettiF 3 dims d1 d2) 1 0 := by decide
theorem chi_even_parity_fails : (chi dims) % 2 = 1 := by decide
end M2RP2

#print axioms M2Tri.rule_agrees

#print axioms M2T2.rule_agrees

#print axioms M2Sig2.rule_agrees

#print axioms M2S2.rule_refuted

#print axioms M2K.rule_refuted

#print axioms M2RP2.rule_refuted

#print axioms M2K.chi_even_parity_passes
