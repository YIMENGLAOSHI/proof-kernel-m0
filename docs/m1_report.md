# M1 报告：独立证书判定（2026-12-21）

## 升级目标（M0 遗留的唯一口）

M0 中秩的 Lean 判定（`rankF` 行阶梯消去）与 Python 预筛（`fractions` 消元）是
**同一数学、两种实现**——若"消去法求秩"这个概念本身有理解性错误，两侧会一起错。
M1 把判定改为**声明式证书**：内核不再运行任何消去法，只验三类等式：

1. **闭合**（`kerClosed`）：基向量逐个过 `∂·b = 0`；
2. **无关**（`leftInvOK`）：给出左逆 `N`，验 `N·Bᵀ = Iₖ`——维数被见证，不是被算出；
3. **覆盖**（`kerCover`/`plainCover`/`imCover`）：对**整个** `𝔽_pⁿ` 穷举
   （四面体 `p=2, n=6` → 64 个点全列举），每个点要么当场 `∂x ≠ 0`（不在核，免证据），
   要么给出系数 `c` 使 `Σcᵢbᵢ = x`；像空间则要求**每一列**等于基的给定组合。

生成端同时换成第三套技术：基=贪心 + **排列展开余子式**独立性检验，左逆=逐行**穷举**，
组合系数=**穷举**——全程无消元。

## 判定结果（`python tools/check.py`，exit 0）

```text
[kernel] M1.lean: 全部通过（0 error）
  'M1Tetra.betti_cert' does not depend on any axioms
  'M1Tetra.euler_certified' does not depend on any axioms
  'M1Tetra.k1_cover' does not depend on any axioms
  'M1Tetra.agree_rank_d1' does not depend on any axioms
  'M1RP2F3.betti_cert' does not depend on any axioms
  'M1RP2F2.betti_cert' does not depend on any axioms
[negative-control] M1N1_fake_left_inverse: REJECTED(符合预期)
[negative-control] M1N2_short_basis_still_covers: REJECTED(符合预期)
[negative-control] M1N3_wrong_im_combos: REJECTED(符合预期)
```

每个实例（Tetra/𝔽₂、RP²/𝔽₂、RP²/𝔽₃）各 19 条定理，含：

- `betti_cert`：**证书维数 Betti**——`[|k₀|−|i₁|, |k₁|−|i₂|, |k₂|] = [1,0,1] / [1,1,1] / [1,0,0]`，
  完全不经 `rankF`；
- `euler_certified`：Euler–Poincaré 在证书维数上成立（不再是算法输出的一致性）；
- `agree_rank_d1/d2、agree_ker1_dim/ker2_dim`：M0 的消去法 `rankF` 被降级为**被测对象**，
  与证书维数逐条等式核对——算法与声明式见证若分歧，编译当场失败；
- `im2_in_ker`：`∂₁∂₂=0`（像入核）复核。

## 阴性对照（M1 新增三条，全部被内核拒绝）

| 编号 | 伪证书 | 内核反应 |
|---|---|---|
| M1N1 | 基不变，把左逆 `N` 换成全零矩阵 | REJECTED（`N·Bᵀ ≠ I`） |
| M1N2 | 从 `ker ∂₁` 基中删掉一个真实环，仍用原系数表谎称覆盖 | REJECTED（被删环对应的 x 无系数可表） |
| M1N3 | `im ∂₁` 第一列的组合系数改成全零（指鹿为马） | REJECTED（列 ≠ 组合） |

## 开发过程中的真实判例：`vecsP` 序不匹配

首次发射后内核拒绝 `plainCover p 4 k0B k0C`：Lean 侧 `vecsP` 是**新数字前插**
（LSB-first），Python 侧 `itertools.product` 是 MS-first——64 个点的 zip 配对整体错位。
`p=2, n=1` 时两种序恰好重合，所以 RP² 两个实例全绿、唯独四面体炸——
**"部分通过"掩盖的顺序 bug 被硬裁判当场抓住**。修复：Python 镜像 Lean 的枚举序，
并把"两侧枚举序必须一致"写进 `all_vecs` 的 docstring。这条与 M0 的 `List.getD`
泄漏同级：都是 loss 曲线型验证永远不会暴露、而内核必咬的细节。

## 与 M0 的关系：三角互证

```
   候选值（证书 JSON）
        │
  Python ℚ 消元 ──不一致──► 预筛拒绝（不发射）
        │一致
  Lean rankF（M0，算法）───┐
        │                  │ agree_* 等式：分歧即编译失败
  Lean 声明式证书（M1，见证）─┘
```

三种技术（分数消元 / 消去法归约 / 穷举+余子式+等式见证）互相裁决。
M1 之后，任何单一算法的系统性误解需要同时骗过另外两套独立机制才能留下"定理"。

## 边界（M1 不装 M2）

- 穷举覆盖要求 `pⁿ` 可行（当前 n≤6, p≤3，`𝔽₂⁶=64` 点是上限的 comfortably 一侧）；
  更大复形需换成"阶梯证书+逐列归约见证"（M1.5 可选）。
- 证书只裁决**已给定的有限复形**；复形从哪来（换约束生成）仍是 M3。
- 仍未做：从证书自动导出机器可携带的跨库证明（导出为独立 theorem 包）。
