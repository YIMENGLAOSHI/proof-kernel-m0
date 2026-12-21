/-!
# Bias.lean — M2.5：偏差恒等式的条件一般形

M2 的测绘结果（六实例 6/6 一致）在此升格为一般定理，形如：

  cycleRank(V,E,comp) = b₁ + rank ∂₂   （Nat 算术，需 v ≤ e 表示条件）

其中关联矩阵秩引理 r₁ = V − comp 作为**显式假设**进入——该引理的每图证书
（森林基 + 左逆 + 列覆盖，M1 声明式工具）由 tools/check.py 生成在 M25.lean，
内核逐图裁决；本文件只裁"给定引理 ⇒ 恒等式"的纯算术步。

诚实条款：Nat 减法截断要求 v ≤ e（无孤立点的连通图满足）；
带孤立点的图应在 ℤ 表示下重述（F4 表示截断的同族问题，登记不掩盖）。

公理档位（PKI-2 口径）：omega 的证明使用 Lean 标准三公理
[propext, Classical.choice, Quot.sound]——本文件定理如实登记为
**AXIOM-DEPENDENT（标准三，非 sorry，非 ofReduceBool）**，
与 Recognition.lean 的空集 THEOREM 档区分。
-/

/-- 偏差恒等式（条件一般形）：给定关联矩阵秩引理与良构界 -/
theorem bias_identity {v e r1 r2 comp : Nat}
    (h1 : r1 = v - comp) (hb : r1 + r2 ≤ e) (hv : v ≤ e) (hcv : comp ≤ v) :
    e - v + comp = (e - r1 - r2) + r2 := by
  omega

/-- 规则永不低估（同假设下）：b₁ ≤ cycleRank -/
theorem cycle_never_underestimates {v e r1 r2 comp : Nat}
    (h1 : r1 = v - comp) (hb : r1 + r2 ≤ e) (hv : v ≤ e) (hcv : comp ≤ v) :
    e - r1 - r2 ≤ e - v + comp := by
  omega

/-- 偏差恰等于 rank ∂₂：cycle − b₁ = r₂（在 cycle ≥ b₁ 意义下的减法形式） -/
theorem bias_equals_rank_d2 {v e r1 r2 comp : Nat}
    (h1 : r1 = v - comp) (hb : r1 + r2 ≤ e) (hv : v ≤ e) (hcv : comp ≤ v) :
    (e - v + comp) - (e - r1 - r2) = r2 := by
  omega

#print axioms bias_identity
#print axioms cycle_never_underestimates
#print axioms bias_equals_rank_d2
