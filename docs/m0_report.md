# M0 判定报告（2026-12-21）

环境：`Lean (version 4.37.1, x86_64-w64-windows-gnu, commit 6be762c4573d467cf3159beda61a8e74cc269a36, Release)`，
Python 3.12.12（仅标准库），Windows。无 mathlib、无 Batteries 依赖，无 `sorry`，无 `native_decide`。

## 1. 全链路输出（`python tools/check.py`，退出码 0）

```text
[prescreen] tetra: d1*d2=0 (Z) 通过; rank_Q = (3, 3)
[prescreen] tetra p=2: 候选值与独立预筛一致 (faithful=True)
[prescreen] rp2: d1*d2=0 (Z) 通过; rank_Q = (0, 1)
[prescreen] rp2 p=2: 候选值与独立预筛一致 (faithful=False)
[prescreen] rp2 p=3: 候选值与独立预筛一致 (faithful=True)
[kernel] M0.lean: 全部命题由 Lean 内核裁决通过（0 error）
  'Tetra.rank_d1' does not depend on any axioms
  'Tetra.judge_ok' does not depend on any axioms
  'Tetra.naive_rule_refuted' does not depend on any axioms
  'RP2F2.naive_rule_coincides' does not depend on any axioms
  'RP2F3.naive_rule_fails' does not depend on any axioms
  'RP2F3.rule_swap_detected' does not depend on any axioms
[negative-control] N1_wrong_rank @line 142: REJECTED(符合预期)
[negative-control] N2_broken_complex @line 143: REJECTED(符合预期)
[negative-control] N3_illegal_representative @line 144: REJECTED(符合预期)

RESULT: ALL GREEN
```

## 2. 三条判定内容（内核重算，非引用）

### T1 正例：四面体边界 = S² 三角剖分（𝔽₂）

- 证书源数据（`certificates/cell_complexes.json`）：V=4, E=6, F=4，Z 上带符号 `∂₁`（4×6）、`∂₂`（6×4）。
- 内核独立验证：`wf`（良构）、`∂₁∂₂ = 0`（复形条件）、`rank ∂₁ = 3`、`rank ∂₂ = 3`、
  `betti = [1,0,1]`、`χ = V−E+F = 2 = b₀−b₁+b₂`、`judge = true`。全部 `rfl` 级归约通过。

### T2 反例（CDSI 之病的判例）：`cycle rank ≠ b₁`

同一复形上，图论规则 `cycle_rank = E − V + comp = 6 − 4 + 1 = 3`，
而内核算出的真值 `b₁(𝔽₂) = (E − r₁) − r₂ = (6−3) − 3 = 0`。

```lean
theorem b1_is_zero : atD (bettiF p dims d1 d2) 1 0 = 0 := rfl
theorem cycle_rank_is_three : cycleRank dims 1 = 3 := rfl
theorem naive_rule_refuted : atD (bettiF p dims d1 d2) 1 0 ≠ cycleRank dims 1 := by decide
```

CDSI README 里“面积低估 19%”的根因（把图的 cycle rank 当曲面 b₁）在此成为**内核盖章的反例**。

### T3 换约束规则：同一几何，不同系数域（挠的检测）

RP² 标准 CW：`dims=[1,1,1]`，`∂₁=[[0]]`，`∂₂` 的 ℤ 值为 `[[2]]`（贴附度 2）。

- 𝔽₂ 证书（约化后 `∂₂=[[0]]`，标记 `faithful=false`）：`betti=[1,1,1]`，`χ=1` 成立；
  且 naive 规则 `E−V+comp = 1` **恰好等于** `b₁(𝔽₂)=1`——`naive_rule_coincides` 把这
  “病规则通过单例测试”的事件留档成定理。
- 𝔽₃ 证书（`∂₂=[[2]]`，faithful）：`betti=[1,0,0]`，naive 规则 `1 ≠ 0` 被判反例。
- 跨约束判定：`rule_swap_detected : b₁(𝔽₂) ≠ b₁(𝔽₃)`（1 ≠ 0）——同一几何在换系数域
  后不变量不同，说明**裁判必须跟着约束规则一起换**，单点验证不可信。

## 3. 阴性对照（对抗性证明）

直接对 Tamper.lean 运行 lean，恰好三条 error，且行号逐条命中：

```text
Tamper.lean:143:51: error: Tactic `decide` proved that the proposition
  rankF 2 tetra_d1 = 4
is false
Tamper.lean:144:80: error: Tactic `decide` proved that the proposition
  judge 2 [4, 6, 4] tetra_d1 tampered_d2 = true
is false
Tamper.lean:145:79: error: Tactic `decide` proved that the proposition
  judge 2 [1, 1, 1] [[0]] [[2]] = true
is false
```

N1 = 谎报秩被拒；N2 = 破坏 `∂₁∂₂=0` 的“伪复形”被拒；N3 = 非法代表元（`2` 冒充 𝔽₂ 元素）被拒。
**内核是对手，不是统计器**——这就是与“模型打分”的本质区别。

## 4. 公理审计的发现与修复（如实记录）

首轮 `#print axioms` 显示 `propext, Classical.choice`。逐定理二分后定位：
泄漏源是核心库 `List.getD` 的实现（引入 `Classical.choice`），凡经 `dims.getD` /
`(...).getD` 的命题全部变脏，而 `rankF`、`wf`、`matMulF` 的 `rfl` 判定本就干净。
用纯结构递归的 `atD` 替换后，上表六条打印的定理公理集全部为空。
该发现本身即硬裁判红利的实例：一个“没人注意的实现细节”被审计显形，而不是被 loss 曲线掩盖。

## 5. M0 未做的事（拒绝超卖）

- 秩的 Lean 验证与 Python 预筛是**同数学异实现**，尚非独立见证；M1 换子式证书。
- 只覆盖 `p ∈ {2,3}` 的两个小复形；没有定理搜索、没有规则生成——那是 M2/M3。
- 没有对接 CDSI 真实索网数据：先把裁判本身铸出来。
