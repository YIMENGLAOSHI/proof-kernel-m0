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
