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

/-!
# CertDefs.lean — M1 声明式证书验证（在 Kernel.lean 之后使用）

M1 原则：判定不再调用任何消元算法。每个子空间（ker/im，含平凡情形 C₀、∂₃=0）
由三类**纯等式**证书裁决：

1. `kerClosed`：每个基向量满足 ∂·b = 0（逐条矩阵-向量乘法归约）；
2. `leftInvOK`：基具有左逆 N·B = Iₖ（可逆性见证，纯矩阵乘法）；
3. `kerCover` / `plainCover` / `imCover`：完备性见证——
   - ker：对**整个** ambient 空间 𝔽_pⁿ 穷举（有限域上小维数可行），
     每个 x 要么 ∂x ≠ 0（内核自算），要么给出系数 c 使 x = Σ cᵢbᵢ（内核自算）；
   - im：∂ 的每一列都必须等于基的给定组合。

于是 dim ker、dim im 都是“被见证的”，Betti 数由证书维数直接给出；
Kernel.lean 的 rankF（M0 的高斯消去）在 M1 只作为**被测对象**出现——
一致性方程 rankF = 证书维数 若失败，M1 文件当场编译失败。

生成端（tools/check.py）同样不用消元：基、左逆、组合系数全部由
穷举搜索 + 排列式余子式（伴随矩阵）求得——第三种独立技术。
-/

/-- 矩阵作用于列向量：(A: m×n) · (x: n) → m -/
def matVecF (p : Nat) (A : Mat) (x : List Nat) : List Nat :=
  A.map (fun r => dotF p r x)

/-- 恒等矩阵 -/
def eyeK (k : Nat) : Mat :=
  (List.range k).map (fun i => (List.range k).map (fun j => if i == j then 1 else 0))

/-- 第 j 列（作为向量，长度 = 行数） -/
def nthCol (m : Mat) (j : Nat) : List Nat := m.map (fun r => nth r j)

/-- 基向量组合：Σᵢ cᵢ·Bᵢ（每个 Bᵢ 长 n；空基给出零向量） -/
def combF (p n : Nat) (B : Mat) (c : List Nat) : List Nat :=
  (List.range n).map (fun j => dotF p c (B.map (fun b => nth b j)))

/-- 𝔽_pⁿ 的全部向量（数字序无关紧要；不用 List.bind，core 无此字段） -/
def vecsP (p : Nat) (n : Nat) : List (List Nat) :=
  match n with
  | 0 => [[]]
  | k + 1 =>
      let extended := (vecsP p k).map (fun pre => (List.range p).map (fun d => d :: pre))
      extended.foldl (fun acc xs => acc ++ xs) []

/-- 基的每个向量都在核里：∀b∈B, ∂·b = 0 -/
def kerClosed (p : Nat) (d : Mat) (B : Mat) : Bool :=
  B.all (fun b => (matVecF p d b).all (fun y => y == 0))

/-- 左逆见证：N（k×len b）乘上"B 的列化矩阵"（基向量作列）= Iₖ ⟹ B 线性无关 -/
def leftInvOK (p : Nat) (N : Mat) (B : Mat) : Bool :=
  matMulF p N (transpose B) == eyeK N.length

/-- ker 完备性：穷举 x ∈ 𝔽_pⁿ（n = d 的列数 = dim Cᵢ）。
    每个 x：要么 ∂x ≠ 0（当场自证不在核内），要么 x = comb(B,c)。 -/
def kerCover (p : Nat) (d : Mat) (B : Mat) (coeffs : List (List Nat)) : Bool :=
  let n := match d with
    | [] => 0
    | r0 :: _ => r0.length
  let vs := vecsP p n
  vs.length == coeffs.length &&
  ((vs.zip coeffs).all (fun x_c =>
    let x := x_c.1
    let c := x_c.2
    (matVecF p d x).any (fun y => y != 0) || combF p n B c == x))

/-- 恒等式完备（用于 ker ∂₀ = C₀：基=单位向量，∀x: x = comb(B,c)） -/
def plainCover (p n : Nat) (B : Mat) (coeffs : List (List Nat)) : Bool :=
  let vs := vecsP p n
  vs.length == coeffs.length &&
  ((vs.zip coeffs).all (fun x_c => combF p n B x_c.2 == x_c.1))

/-- im 完备性：d 的每一列 = 基的给定组合（cols：每列对应的系数表） -/
def imCover (p n : Nat) (d : Mat) (B : Mat) (cols : List (List Nat)) : Bool :=
  ((transpose d).zipWith (fun col c => combF p n B c == col) cols).all id
  && (transpose d).length == cols.length

/-- 证书全合取：ker 三件套 + im 三件套（im 无 closed 检查：它是像，天然在核内由
    M0 的 complex_ok ∂₁∂₂=0 保证） -/
def certOK (p : Nat) (d : Mat) (nSrc : Nat)
    (kB kN : Mat) (kC : List (List Nat))
    (iB iN : Mat) (iC : List (List Nat)) : Bool :=
  kerClosed p d kB && leftInvOK p kN kB && kerCover p d kB kC &&
  leftInvOK p iN iB && imCover p nSrc d iB iC

/-- 证书维数 Betti：bᵢ = |ker基| − |im基|（维数由左逆见证） -/
def certBetti (k0 i1 k1 i2 k2 : Nat) : List Nat :=
  [k0 - i1, k1 - i2, k2]

-- ======== M0 定义段（p/dims/d1/d2 及 M0 判定，M1 复用）========

namespace Tetra
def p : Nat := 2
def dims : List Nat := [4, 6, 4]
def d1 : Mat := [[1, 1, 1, 0, 0, 0], [1, 0, 0, 1, 1, 0], [0, 1, 0, 1, 0, 1], [0, 0, 1, 0, 1, 1]]
def d2 : Mat := [[1, 1, 0, 0], [1, 0, 1, 0], [0, 1, 1, 0], [1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]]
theorem wf_ok : wf p d1 && wf p d2 := rfl
theorem complex_ok : matMulF p d1 d2 == zeroMat 4 4 := rfl
theorem rank_d1 : rankF p d1 = 3 := rfl
theorem rank_d2 : rankF p d2 = 3 := rfl
theorem betti : bettiF p dims d1 d2 = [1, 0, 1] := rfl
theorem euler_poincare : alterSum (bettiF p dims d1 d2) == chi dims := rfl
theorem judge_ok : judge p dims d1 d2 = true := rfl
theorem b1_is_zero : atD (bettiF p dims d1 d2) 1 0 = 0 := rfl
theorem cycle_rank_is_three : cycleRank dims 1 = 3 := rfl
theorem naive_rule_refuted : atD (bettiF p dims d1 d2) 1 0 ≠ cycleRank dims 1 := by decide
end Tetra

namespace RP2F2
def p : Nat := 2
def dims : List Nat := [1, 1, 1]
def d1 : Mat := [[0]]
def d2 : Mat := [[0]]
theorem wf_ok : wf p d1 && wf p d2 := rfl
theorem complex_ok : matMulF p d1 d2 == zeroMat 1 1 := rfl
theorem rank_d1 : rankF p d1 = 0 := rfl
theorem rank_d2 : rankF p d2 = 0 := rfl
theorem betti : bettiF p dims d1 d2 = [1, 1, 1] := rfl
theorem euler_poincare : alterSum (bettiF p dims d1 d2) == chi dims := rfl
theorem judge_ok : judge p dims d1 d2 = true := rfl
theorem naive_rule_coincides : atD (bettiF p dims d1 d2) 1 0 == cycleRank dims 1 := rfl
end RP2F2

namespace RP2F3
def p : Nat := 3
def dims : List Nat := [1, 1, 1]
def d1 : Mat := [[0]]
def d2 : Mat := [[2]]
theorem wf_ok : wf p d1 && wf p d2 := rfl
theorem complex_ok : matMulF p d1 d2 == zeroMat 1 1 := rfl
theorem rank_d1 : rankF p d1 = 0 := rfl
theorem rank_d2 : rankF p d2 = 1 := rfl
theorem betti : bettiF p dims d1 d2 = [1, 0, 0] := rfl
theorem euler_poincare : alterSum (bettiF p dims d1 d2) == chi dims := rfl
theorem judge_ok : judge p dims d1 d2 = true := rfl
theorem naive_rule_fails : atD (bettiF p dims d1 d2) 1 0 ≠ cycleRank dims 1 := by decide
theorem rule_swap_detected : atD (bettiF 2 [1, 1, 1] [[0]] [[0]]) 1 0 ≠ atD (bettiF 3 [1, 1, 1] [[0]] [[2]]) 1 0 := by decide
end RP2F3

-- ======== M1 证书部分：由 tools/check.py 穷举生成；判定=声明式等式 ========

-- ======== 消去法 rankF 在本节只出现在 agree_* 交叉核对中 ========

namespace M1Tetra
open Tetra
def k0B : Mat := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
def k0N : Mat := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
def k0C : List (List Nat) := [[0, 0, 0, 0], [1, 0, 0, 0], [0, 1, 0, 0], [1, 1, 0, 0], [0, 0, 1, 0], [1, 0, 1, 0], [0, 1, 1, 0], [1, 1, 1, 0], [0, 0, 0, 1], [1, 0, 0, 1], [0, 1, 0, 1], [1, 1, 0, 1], [0, 0, 1, 1], [1, 0, 1, 1], [0, 1, 1, 1], [1, 1, 1, 1]]
def k1B : Mat := [[1, 1, 0, 1, 0, 0], [1, 0, 1, 0, 1, 0], [0, 1, 1, 0, 0, 1]]
def k1N : Mat := [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]
def k1C : List (List Nat) := [[0, 0, 0], [], [], [], [], [], [], [], [], [], [], [1, 0, 0], [], [], [], [], [], [], [], [], [], [0, 1, 0], [], [], [], [], [], [], [], [], [1, 1, 0], [], [], [], [], [], [], [], [0, 0, 1], [], [], [], [], [], [], [1, 0, 1], [], [], [], [], [], [0, 1, 1], [], [], [], [], [1, 1, 1], [], [], [], [], [], [], []]
def k2B : Mat := [[1, 1, 1, 1]]
def k2N : Mat := [[0, 0, 0, 1]]
def k2C : List (List Nat) := [[0], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1]]
def i1B : Mat := [[1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1]]
def i1N : Mat := [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
def i1C : List (List Nat) := [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 0], [1, 0, 1], [0, 1, 1]]
def i2B : Mat := [[1, 1, 0, 1, 0, 0], [1, 0, 1, 0, 1, 0], [0, 1, 1, 0, 0, 1]]
def i2N : Mat := [[0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 1]]
def i2C : List (List Nat) := [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1]]
theorem i3_indp : leftInvOK p ([] : Mat) ([] : Mat) = true := rfl
theorem k0_indp : leftInvOK p k0N k0B = true := rfl
theorem k0_cover : plainCover p 4 k0B k0C = true := rfl
theorem k1_closed : kerClosed p d1 k1B = true := rfl
theorem k1_indp : leftInvOK p k1N k1B = true := rfl
theorem k1_cover : kerCover p d1 k1B k1C = true := rfl
theorem i1_indp : leftInvOK p i1N i1B = true := rfl
theorem i1_cover : imCover p 4 d1 i1B i1C = true := rfl
theorem k2_closed : kerClosed p d2 k2B = true := rfl
theorem k2_indp : leftInvOK p k2N k2B = true := rfl
theorem k2_cover : kerCover p d2 k2B k2C = true := rfl
theorem i2_indp : leftInvOK p i2N i2B = true := rfl
theorem i2_cover : imCover p 6 d2 i2B i2C = true := rfl
theorem im2_in_ker : matMulF p d1 d2 == zeroMat 4 4 := rfl
theorem betti_cert : certBetti k0B.length i1B.length k1B.length i2B.length k2B.length = [1, 0, 1] := rfl
theorem euler_certified : alterSum (certBetti k0B.length i1B.length k1B.length i2B.length k2B.length) == chi dims := rfl
theorem cert_d1 : certOK p d1 4 k1B k1N k1C i1B i1N i1C = true := rfl
theorem cert_d2 : certOK p d2 6 k2B k2N k2C i2B i2N i2C = true := rfl
theorem agree_rank_d1 : rankF p d1 = i1B.length := rfl
theorem agree_rank_d2 : rankF p d2 = i2B.length := rfl
theorem agree_ker1_dim : atD dims 1 0 - rankF p d1 = k1B.length := rfl
theorem agree_ker2_dim : atD dims 2 0 - rankF p d2 = k2B.length := rfl
end M1Tetra

namespace M1RP2F2
open RP2F2
def k0B : Mat := [[1]]
def k0N : Mat := [[1]]
def k0C : List (List Nat) := [[0], [1]]
def k1B : Mat := [[1]]
def k1N : Mat := [[1]]
def k1C : List (List Nat) := [[0], [1]]
def k2B : Mat := [[1]]
def k2N : Mat := [[1]]
def k2C : List (List Nat) := [[0], [1]]
def i1B : Mat := []
def i1N : Mat := []
def i1C : List (List Nat) := [[]]
def i2B : Mat := []
def i2N : Mat := []
def i2C : List (List Nat) := [[]]
theorem i3_indp : leftInvOK p ([] : Mat) ([] : Mat) = true := rfl
theorem k0_indp : leftInvOK p k0N k0B = true := rfl
theorem k0_cover : plainCover p 1 k0B k0C = true := rfl
theorem k1_closed : kerClosed p d1 k1B = true := rfl
theorem k1_indp : leftInvOK p k1N k1B = true := rfl
theorem k1_cover : kerCover p d1 k1B k1C = true := rfl
theorem i1_indp : leftInvOK p i1N i1B = true := rfl
theorem i1_cover : imCover p 1 d1 i1B i1C = true := rfl
theorem k2_closed : kerClosed p d2 k2B = true := rfl
theorem k2_indp : leftInvOK p k2N k2B = true := rfl
theorem k2_cover : kerCover p d2 k2B k2C = true := rfl
theorem i2_indp : leftInvOK p i2N i2B = true := rfl
theorem i2_cover : imCover p 1 d2 i2B i2C = true := rfl
theorem im2_in_ker : matMulF p d1 d2 == zeroMat 1 1 := rfl
theorem betti_cert : certBetti k0B.length i1B.length k1B.length i2B.length k2B.length = [1, 1, 1] := rfl
theorem euler_certified : alterSum (certBetti k0B.length i1B.length k1B.length i2B.length k2B.length) == chi dims := rfl
theorem cert_d1 : certOK p d1 1 k1B k1N k1C i1B i1N i1C = true := rfl
theorem cert_d2 : certOK p d2 1 k2B k2N k2C i2B i2N i2C = true := rfl
theorem agree_rank_d1 : rankF p d1 = i1B.length := rfl
theorem agree_rank_d2 : rankF p d2 = i2B.length := rfl
theorem agree_ker1_dim : atD dims 1 0 - rankF p d1 = k1B.length := rfl
theorem agree_ker2_dim : atD dims 2 0 - rankF p d2 = k2B.length := rfl
end M1RP2F2

namespace M1RP2F3
open RP2F3
def k0B : Mat := [[1]]
def k0N : Mat := [[1]]
def k0C : List (List Nat) := [[0], [1], [2]]
def k1B : Mat := [[1]]
def k1N : Mat := [[1]]
def k1C : List (List Nat) := [[0], [1], [2]]
def k2B : Mat := []
def k2N : Mat := []
def k2C : List (List Nat) := [[], [], []]
def i1B : Mat := []
def i1N : Mat := []
def i1C : List (List Nat) := [[]]
def i2B : Mat := [[2]]
def i2N : Mat := [[2]]
def i2C : List (List Nat) := [[1]]
theorem i3_indp : leftInvOK p ([] : Mat) ([] : Mat) = true := rfl
theorem k0_indp : leftInvOK p k0N k0B = true := rfl
theorem k0_cover : plainCover p 1 k0B k0C = true := rfl
theorem k1_closed : kerClosed p d1 k1B = true := rfl
theorem k1_indp : leftInvOK p k1N k1B = true := rfl
theorem k1_cover : kerCover p d1 k1B k1C = true := rfl
theorem i1_indp : leftInvOK p i1N i1B = true := rfl
theorem i1_cover : imCover p 1 d1 i1B i1C = true := rfl
theorem k2_closed : kerClosed p d2 k2B = true := rfl
theorem k2_indp : leftInvOK p k2N k2B = true := rfl
theorem k2_cover : kerCover p d2 k2B k2C = true := rfl
theorem i2_indp : leftInvOK p i2N i2B = true := rfl
theorem i2_cover : imCover p 1 d2 i2B i2C = true := rfl
theorem im2_in_ker : matMulF p d1 d2 == zeroMat 1 1 := rfl
theorem betti_cert : certBetti k0B.length i1B.length k1B.length i2B.length k2B.length = [1, 0, 0] := rfl
theorem euler_certified : alterSum (certBetti k0B.length i1B.length k1B.length i2B.length k2B.length) == chi dims := rfl
theorem cert_d1 : certOK p d1 1 k1B k1N k1C i1B i1N i1C = true := rfl
theorem cert_d2 : certOK p d2 1 k2B k2N k2C i2B i2N i2C = true := rfl
theorem agree_rank_d1 : rankF p d1 = i1B.length := rfl
theorem agree_rank_d2 : rankF p d2 = i2B.length := rfl
theorem agree_ker1_dim : atD dims 1 0 - rankF p d1 = k1B.length := rfl
theorem agree_ker2_dim : atD dims 2 0 - rankF p d2 = k2B.length := rfl
end M1RP2F3

#print axioms M1Tetra.betti_cert

#print axioms M1Tetra.euler_certified

#print axioms M1Tetra.k1_cover

#print axioms M1Tetra.agree_rank_d1

#print axioms M1RP2F3.betti_cert

#print axioms M1RP2F2.betti_cert
