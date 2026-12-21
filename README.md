# proof-kernel-m0

数学形式化验证 MVP 的 **M0（通路验证）**：一条“证书 → 独立预筛 → Lean 内核裁决 → 阴性对照”的最小闭环，
**不训练任何模型、不需要实验设备**，正确性由 Lean 4 类型检查内核独家裁决。

> 背景：本仓库是 [ai-lean-math](https://github.com/YIMENGLAOSHI/ai-lean-math) 缺口盘点中
> “本机没有 Lean 工具链，所有编译结论均未验证”那一句的终结者；
> 也是 [CDSI](https://github.com/YIMENGLAOSHI/CDSI) 已证伪案例
> `cycle_rank = E−N+C ≠ b₁` 的**形式化判例**——当年没有人拦得住那个 19% 的面积低估，
> 因为没有一个骗不了的裁判。这里就是那个裁判的第一次开庭。

## 架构（判定权分配是整个项目的宪法）

```
certificates/cell_complexes.json     源数据：Z 上带符号边界矩阵 + 候选秩/Betti（仅候选！）
        │
tools/check.py                       独立预筛：fractions 精确 ℚ 消元 + mod-p 消元（Python 实现）
        │ 发射候选命题                  ——预筛不是裁判，只负责生成 Lean 定理
        ▼
lean/Kernel.lean + lean/M0.lean      唯一裁判：Lean 4.37.1 内核
        │                              秩/复形条件/Euler–Poincaré 全部由内核自减重算
        ▼
lean/Tamper.lean                     阴性对照：三条被篡改的伪定理必须逐条编译失败
```

## M0 判定结果（2026-12-21，Lean 4.37.1，无 mathlib，无 sorry，无 native_decide）

| # | 命题 | 内核裁决 | 公理依赖 |
|---|---|---|---|
| T1 | 四面体边界（S²）：`∂₁∂₂=0`、`rank ∂₁=3`、`rank ∂₂=3`、`betti=[1,0,1]`、`χ=b₀−b₁+b₂=2`、`judge=true` | 全部通过（`rfl`/`decide`） | **空** |
| T2 | 同一复形：真 `b₁=0` 而 CDSI 的 `cycle rank = E−V+comp = 3`，`0 ≠ 3` | **通过（反例成立）** | **空** |
| T3 | RP²（χ=1）：同一几何换系数——`b₁(𝔽₂)=1 ≠ b₁(𝔽₃)=0`（挠出现）；naive 规则在 𝔽₂ 下**恰好通过**、在 𝔽₃ 下**被判反例** | 全部通过 | **空** |
| N1 | 篡改：对 tetra 的 `d1` 声称 `rank=4`（真值 3） | **REJECTED** | — |
| N2 | 篡改：破坏 `∂₁∂₂=0` 后声称 `judge=true` | **REJECTED** | — |
| N3 | 篡改：把未约化的 `[[2]]` 当作 𝔽₂ 矩阵声称 `judge=true` | **REJECTED** | — |

`#print axioms` 审计原样记录在 `docs/m0_report.md`。所有等式判定为 term-mode `rfl`，
不等式判定为 `by decide`（构造性 Decidable 实例），公理集为空的代价是内核里
**不允许使用 `List.getD`**（其核心库实现带入 `Classical.choice`），已用纯结构递归 `atD` 替代。

## 为什么这算“硬裁判”而不算“AI 自评”

1. Python 侧只**提议**数值；Lean 侧用**不同实现**（纯 Nat 模 p 行阶梯 vs fractions 有理数消元）
   **重算并盖章**。提议者不是裁判。
2. 阴性对照证明对抗性：改一位证书，内核立刻拒绝——这正是 CDSI 的
   “方格被 Ellenbroek–Mao 证伪”式的外部打脸能力，第一次在形式层复现。
3. T3 的 `naive_rule_coincides` 把**病规则通过单例测试的机制**留档成定理：
   单点验证会让错误规则活得很好，这是“裁判必须多样/换约束再判”的形式化证据。

## 复现

```bash
# 依赖：lean 4.37.1（elan）+ python3（仅标准库）
elan toolchain install stable
python3 tools/check.py        # 预筛 + 发射 + 裁决 + 阴性对照，全绿退出码 0
# 或直接只读内核：
lean lean/M0.lean             # 0 error + 六行 "does not depend on any axioms"
lean lean/Tamper.lean         # 预期恰好三条 error（阴性对照必须失败）
```

## 边界与承诺（M0 不装 M1）

- M0 的秩判定与预筛是**同数学、异实现**；M1 将升级为独立**子式/阶梯证书**双侧核验，
  使“秩”这一概念本身也被外部见证。
- 系数域固定 `p ∈ {2,3}`，逆元表硬编码；更大复形需要 fuel 重估（当前 fuel = 行数+列数）。
- 全程无训练、无外部 API、无随机性。证书 JSON 是唯一输入面。

## 路线图挂钩

M1：独立秩证书（极大非零子式 + 行组合见证）；
M2：反例侧闭环（对“看起来对”的规则批量找见证，先杀 `cycle_rank` 的兄弟规则：`χ=2−2g` 对不可定向曲面）；
M3：“换约束规则”生成器——从已验证命题机械变形系数域/贴附度/单边条件，回灌 M1/M2，统计迁移成功率。
