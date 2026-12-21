# 认识内核 5K：T-A / T-D / T-E 的形式裁决与方法论审计

日期：2026-12-21 ｜ 状态：Under Suspicion ｜ 判定载体：`lean/Recognition.lean` + `lean/Tamper5.lean`（Lean 4.37.1，全部空公理集）

## 摘要

姊妹论纲《Known-for, Known-as, Known-by, Known-when, Known-where》的 Groundwork 章提出五条定理，其中三条（T-A 可能性、T-D R4 天花板、T-E 收讫论）可形式化为有限模型上的可判定断言。本报告交付其内核裁决：**指称可以跑在内容之前（T-A 构造性存在）；从流传统计到理解状态的提取函数不存在（T-D 孪生世界对角）；链尾追加永不修复前缀断裂（T-E 结构递归）**。三条对应的安慰性谎言（"他们其实不认识他""有指标能测认知""转发即修复"）全部被内核拒绝。附带交付 GRIM 跨表一致性判例（AppGrim2）。

## 1 两类常见误用

- **误用 A（安慰句）**："群众讨论外表，说明他们认识的只是名人而非科学家——他们并不真的认识他。" T-A 判定这句话在克里普克链模型内为**假**：指称全程存活，死的是涵义。用否认指称来安慰自己，等于否认了需要修复的对象本身。
- **误用 B（提取幻觉）**："只要有足够的行为统计（阅读量、点赞、留存），就能构造认知的度量。" T-D 判定：对孪生世界对（可见统计逐位相同、理解状态相反），任何候选提取函数在两点上取值必同——**R4 层不是缺数据，是逻辑上不存在**。

## 2 框架

链 = List Bool（每环 = 能否陈述 ground）；世界 = (feed 可见统计, 读者 knows)；`refPreserved` = 链非空；`senseCarried`/`canState` = 逐环全真；`candidateEs` = 枚举的四个候选提取函数（有限影子）。诚实条款随文声明：内核证明的是**模型内不可回避**，模型的哲学负担（孪生世界之可能性）由 Groundwork G.4 承担——与 proof-kernel 对化学/流行病学判例的边界声明同构。

## 3 结果：内核判例表

| 通俗结论 | Lean 定理 | 裁决 |
|---|---|---|
| 无内容知名度在语义学上可能（构造例 [false,false,false]） | `Rec.tA_reference_outruns_content` | 通过（decide） |
| 该链指称保持（安慰句为假的正面陈述） | `Rec.tA_reference_holds` | 通过（rfl） |
| 一般形：f-不可分辨孪生 ⇒ 无提取函数（Lawvere 对角） | `Rec.tD_general` | 通过 |
| 实例化：feed 投影上不存在 E 使 E(stats)=knows | `Rec.tD_no_extraction` | **R4 天花板成立** |
| 有限影子：四个候选函数无一拟合孪生对 | `Rec.tD_no_candidate` | 通过（decide） |
| 重播不修复：canState c=false ⇒ canState (c++[b])=false | `Rec.tE_no_republish_repair` | 通过（结构递归） |
| 空洞比样例证书：8 条语料 2 条携带 ground → 空洞 6 | `Rec.emptiness_cert` | 通过（rfl） |
| GRIM 跨表：三行单表全合法（0.5×2, 1.0×2, 1.0×4）但 1+2≠4 | `AppGrim2.cross_violation` | **跨表违反成立** |
| 跨表对照：总量 0.75×4=3=ΣTᵢ 且格点合法 | `AppGrim2.control_consistent` | 通过（防逢数必疑） |
| 谎言 L1"指称已死" / L2"存在提取函数" / L3"追加 true 环即修复" | `Tamper5.lean` | **3/3 REJECTED** |
| T-B 集体 Gettier：人群全真全确证但零知识（`tb_no_knowledge`）；聚合不变性（`tb_aggregation`，追加任意 deviant 信念仍零知识）；对照：一条 fromGround=true 即产生集体知识（`tb_control`） | `Recognition.lean` T-B 段 | 通过（空公理集） |
| 谎言 L4"人群确实知道了" / L5"真+确证即知识" | `Tamper5.lean` | **5/5 REJECTED** |
| 谎言 A4"跨表自洽"（1+2=4） | `Tamper3.lean` | **REJECTED** |

全部打印定理 `#print axioms` 为空集。

## 4 可声称 / 不可声称

- **可声称**：链模型内上述九项，逐条机器可验；R4 禁令由此获得"定理+schema"双背书（内核裁孪生对，registry 禁推理）。
- **不可声称**：① 内核不裁决"现实读者是否构成孪生世界"——那是 Groundwork 的哲学论负，模型可能性 ≠ 实际实例化；② 空洞比是**语料**的性质，不是任何心灵的性质（这正是 T-D 划的界）；③ `recall` 字段更名 `knows` 一处细节（Lean 4 保留词冲突）不影响定理内容，如实登记。

## 5 报告建议

1. 任何"知名度/触达/认知度"指标入档时，必须附 R4 禁令声明行（本报告 §4 句式可直接复用）。
2. 修复动作按 T-E 排序：**先接链（找到能陈述 ground 的接收者），再扩播**；只有转发的"修复"应记为 L3 同型谎言。
3. 跨表一致性（AppGrim2 型）应加入数据法证的默认套件：单表全绿不构成数据集合法。
4. 对"他们不认识他"式安慰句，按 T-A 判假——正确措辞是"他们认识他，但不知道他做过什么"，后者才可审计。

## 6 局限与未验证项

- T-B（集体 Gettier 天花板）与 T-C（劳动依赖）是概率/社会学论负，本内核未形式化；T-B 的有限影子（deviant-chain 模型）可入 M3 之后的内核扩展。
- 链模型无长度/衰减参数；引入"环的陈述保真度"后 T-E 需重证。

## 7 复现

```bash
python3 tools/check.py          # 全链路（M0+M1+APP+M2+REC，全绿 exit 0）
lean lean/Recognition.lean      # 5 定理 + 空公理集
lean lean/Tamper5.lean          # 预期 3 条 REJECTED
```
