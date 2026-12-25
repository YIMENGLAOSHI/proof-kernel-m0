# proof-kernel-m0

> [!NOTE]
> **📌 仓库状态** · 🟢 活跃 · `Lean` · 最近推送 2026-12-24 · 提交历史见 [commits](https://github.com/YIMENGLAOSHI/proof-kernel-m0/commits/main) · **审计工具族**
> 🏠 [账户主页](https://github.com/YIMENGLAOSHI) ｜ 🗂 [全目录 garden-index](https://github.com/YIMENGLAOSHI/garden-index) ｜ 📜 [运营登记 garden-registry](https://github.com/YIMENGLAOSHI/garden-registry)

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
tools/check.py                       预筛（第二技术）：fractions 精确 ℚ 消元，独立重算
        │ 发射候选命题                  M1 证书（第三技术）：穷举基/左逆/系数 + 排列式余子式
        ▼                              ——只生成，不裁决
lean/Kernel.lean + lean/M0.lean      裁判 A：Lean 内核重算（rankF，消去法）
lean/CertDefs.lean + lean/M1.lean    裁判 B：声明式等式见证（闭合/左逆/穷举覆盖），
        │                            rankF 在 M1 中被降级为被测对象（agree_* 交叉核对）
        ▼
lean/Tamper.lean + lean/Tamper2.lean 阴性对照：两组共 6 条被篡改伪定理必须逐条编译失败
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
| M1 | 换**声明式证书**重判全部同题：ker/im 基 + 左逆见证无关 + 全空间穷举覆盖（四面体 64 点逐点作证），Betti 由被见证维数给出，E-P 在证书上复证；`rankF` 降级为被测对象（`agree_*` 交叉核对） | 全部通过（`rfl`） | **空** |
| M1N1 | 伪证书：左逆 `N` 换成全零矩阵 | **REJECTED** | — |
| M1N2 | 伪证书：核基删掉一个真实环仍谎称覆盖 | **REJECTED** | — |
| M1N3 | 伪证书：像空间某列的组合系数改为全零 | **REJECTED** | — |

`#print axioms` 审计原样记录在 `docs/m0_report.md` 与 `docs/m1_report.md`。所有等式判定为 term-mode `rfl`，
不等式判定为 `by decide`（构造性 Decidable 实例），公理集为空的代价是内核里
**不允许使用 `List.getD`**（其核心库实现带入 `Classical.choice`），已用纯结构递归 `atD` 替代。

M1 开发中还留下一条真实判例：Python 穷举序与 Lean `vecsP` 枚举序错位（MSB vs LSB），
`p=2,n=1` 的实例恰好掩盖、`p=2,n=4/6` 的实例当场编译失败——**"部分通过"藏 bug，内核必咬**
（详见 `docs/m1_report.md`）。

## 为什么这算“硬裁判”而不算“AI 自评”

1. Python 侧只**提议**数值并用 ℚ 消元预筛；Lean 侧 M0 用不同实现（纯 Nat 模 p 行阶梯）
   **重算**，M1 更进一步用**声明式等式见证**（基+左逆+穷举覆盖）独立裁决——
   三种技术互相核对，提议者始终不是裁判。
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
lean lean/M1.lean             # 0 error：声明式证书判定 + agree_* 交叉核对
lean lean/Tamper.lean         # 预期 3 条 error（M0 阴性对照必须失败）
lean lean/Tamper2.lean        # 预期 6 条 error（M1 阴性对照必须失败，每伪定理 2 条）
```

## 边界与承诺

- ~~M0 的秩判定与预筛是同数学、异实现~~ **M1 已兑现**：判定侧改为声明式等式见证
  （穷举 + 排列余子式 + 左逆），与两侧消元实现构成三技术互证；`rankF` 仅作被测对象。
- 穷举覆盖受 `pⁿ` 规模限制（当前 n≤6, p≤3）；更大复形需阶梯证书（M1.5 备选）。
- 系数域固定 `p ∈ {2,3}`，逆元表硬编码；更大复形需要 fuel 重估（当前 fuel = 行数+列数）。
- 全程无训练、无外部 API、无随机性。证书 JSON 是唯一输入面。

## 两种输出格式（同源同据）

| 格式 | 位置 | 语义 |
|---|---|---|
| **裁判格式** | `certificates/` + `lean/` + `tools/` | 可复算判定回路本体 |
| **结论与证明格式（报告体）** | `reports/` | 把内核裁决翻译成通俗的新结论+证明+可声称边界+报告建议；每条数字挂回一个空公理集定理名 |

应用判例（同构不同类，`lean/APP.lean`，均空公理集）：
化学守恒量计数（S−R 病规则反例）、流行病学 OR↔RR 换装（常见场景被拒 / 罕见场景恰好通过的机制留档）、
GRIM 均值整除性（违反判定 + 61 点穷举封死舍入逃逸 + 合法对照防过度检举）；
对应报告体见 `reports/`，三条领域谎言见 `lean/Tamper3.lean`（REJECTED 3/3）。

M2 批量判例（`lean/M2.lean`，同构方法的"规则适用域测绘"形态）：
cycle-rank 规则六实例三符合三反例，偏差恒等式 `cycle = b₁ + rank ∂₂` 6/6 一致（一般化差
一条关联矩阵秩引理，M2.5 已立项）；χ 奇偶推论"恰好通过/当场失败"双留档；
报告体见 `reports/2026-12-21_曲面规则批量反例.md`，三条谎言见 `lean/Tamper4.lean`（REJECTED 3/3）。

5K 认识内核（`lean/Recognition.lean`，姊妹论纲 Groundwork 的形式化）：
T-A 指称跑在内容之前（构造性存在，安慰句"他们其实不认识他"内核判**假**）；
T-D R4 天花板（孪生世界 + Lawvere 对角：流传统计→理解的提取函数不存在，一般形 `tD_general` + 有限影子 `tD_no_candidate`）；
T-E 重播不修复（结构递归：链尾追加永不修复前缀断裂）；全部空公理集。
GRIM 跨表一致性判例（`AppGrim2`：三行单表全合法但 1+2≠4 被内核盖章违反 + 自洽对照防过度检举）。
报告体见 `reports/2026-12-21_Recognition内核5K.md`；谎言套件 `Tamper5.lean`（3/3 REJECTED）、
`Tamper3.lean` 扩至 4/4。

## 路线图挂钩

M1：✅ 独立秩/同调证书（基 + 左逆 + 穷举覆盖 + 排列式余子式生成端）——已完成；
M2：✅ 反例侧批量闭环（`lean/M2.lean`：六实例适用域测绘——cycle-rank 规则在 rank∂₂=0 类上符合、在 rank∂₂>0 类上被拒；χ 奇偶推论"恰好通过/当场失败"双留档；Tamper4 3/3 REJECTED）；
M2.5：✅ `Bias.lean` 条件一般形（omega；标准三公理，按 PKI-2 如实标 AXIOM-DEPENDENT）
+ `M25.lean` 六图关联矩阵秩引理的**森林证书**（`rank∂₁=V−comp` 被见证非算出，空公理集，
与 `rankF` 交叉一致）+ 偏差恒等式逐图闭合（`bias_certified`）；`Tamper6` 2/2 REJECTED。
引理的无假设自由证明（森林/连通性形式化）仍为待办。
M3：“换约束规则”生成器——从已验证命题机械变形系数域/贴附度/单边条件，回灌 M1/M2，统计迁移成功率；
5K：✅ `Recognition.lean`（T-A/T-D/T-E/T-B 内核化 + Tamper5 五条谎言 5/5 REJECTED）——已完成；
链衰减模型与 T-C 形式化列入后续。
