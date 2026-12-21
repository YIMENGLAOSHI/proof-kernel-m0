#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""tools/check.py — M0+M1: 证书预筛 → Lean 定理发射 → 内核裁决 → 阴性对照。

分工（整个 MVP 的宪法）：
  * certificates/cell_complexes.json  源数据（Z 带符号边界矩阵 + 候选值，仅候选）
  * 本脚本 M0 预筛                     fractions 精确 ℚ 消元 + mod-p 消元（第二技术）
  * 本脚本 M1 证书生成                 纯穷举/排列式余子式/伴随（第三技术，不用消元）
  * lean/M0.lean                       内核用 rankF（消去法）重算裁决 —— M0
  * lean/M1.lean                       内核只验声明式等式（closed/indp/cover）—— M1，
                                       消去法 rankF 在此仅作被测对象交叉核对
  * lean/Tamper.lean, lean/Tamper2.lean 两组阴性对照，必须逐条编译失败

退出码 0 = 全绿。
"""
import json
import os
import re
import subprocess
import sys
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT = ROOT / "certificates" / "cell_complexes.json"
LEAN_DIR = ROOT / "lean"
LEAN_EXE = Path(os.path.expanduser("~")) / ".elan" / "bin" / "lean.exe"

# =====================================================================
# M0：ℚ 精确消元 + mod-p 消元（预筛侧，独立于 Lean 的另一实现）
# =====================================================================

def rank_q(mat):
    rows = [[Fraction(x) for x in r] for r in mat]
    n_rows, n_cols = len(rows), (len(rows[0]) if rows else 0)
    r = 0
    for c in range(n_cols):
        if r >= n_rows:
            break
        piv = next((i for i in range(r, n_rows) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        rows[r] = [x / rows[r][c] for x in rows[r]]
        for i in range(n_rows):
            if i != r and rows[i][c] != 0:
                k = rows[i][c]
                rows[i] = [a - k * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def mod_reduce(mat, p):
    return [[x % p for x in row] for row in mat]


def rank_fp(p, mat):
    rows = [[x % p for x in r] for r in mat]
    n_rows, n_cols = len(rows), (len(rows[0]) if rows else 0)
    inv = {a: next(b for b in range(1, p) if a * b % p == 1) for a in range(1, p)}
    r = 0
    for c in range(n_cols):
        if r >= n_rows:
            break
        piv = next((i for i in range(r, n_rows) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        rows[r] = [x * inv[rows[r][c]] % p for x in rows[r]]
        for i in range(n_rows):
            if i != r and rows[i][c] != 0:
                k = rows[i][c]
                rows[i] = [(a - k * b) % p for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def matmul_q(a, b):
    bt = list(zip(*b))
    return [[sum(x * y for x, y in zip(ra, cb)) for cb in bt] for ra in a]


def betti(dims, r1, r2):
    v, e, f = dims
    return [v - r1, e - r1 - r2, f - r2]


def alter_sum(xs):
    return sum(x for i, x in enumerate(xs) if i % 2 == 0) - \
        sum(x for i, x in enumerate(xs) if i % 2 == 1)


def lean_mat(mat):
    return "[" + ", ".join("[" + ", ".join(map(str, row)) + "]" for row in mat) + "]"


def lean_lol(xss):
    return "[" + ", ".join("[" + ", ".join(map(str, xs)) + "]" for xs in xss) + "]"


def lean_list(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


def pre_screen(cert):
    v, e, f = dims = cert["dims"]
    d1q, d2q = cert["d1_q"], cert["d2_q"]
    assert len(d1q) == v and all(len(r) == e for r in d1q), f'{cert["id"]}: d1 shape'
    assert len(d2q) == e and all(len(r) == f for r in d2q), f'{cert["id"]}: d2 shape'
    assert matmul_q(d1q, d2q) == [[0] * f for _ in range(v)], \
        f'{cert["id"]}: Z 复形条件 d1*d2=0 失败'
    r1q, r2q = rank_q(d1q), rank_q(d2q)
    print(f'[prescreen/M0] {cert["id"]}: d1*d2=0 (Z) 通过; rank_Q = ({r1q}, {r2q})')
    out = []
    for cl in cert["claims"]:
        p = cl["p"]
        d1p, d2p = mod_reduce(d1q, p), mod_reduce(d2q, p)
        r1p, r2p = rank_fp(p, d1p), rank_fp(p, d2p)
        faithful = (r1p == r1q and r2p == r2q)
        assert cl["faithful"] == faithful, f'{cert["id"]}/p={p}: faithful 标记与实际不符'
        assert cl["rank_d1"] == r1p and cl["rank_d2"] == r2p, f'{cert["id"]}/p={p}: 候选秩不等于预筛'
        assert cl["betti"] == betti(dims, r1p, r2p), f'{cert["id"]}/p={p}: 候选 Betti 不等于预筛'
        assert alter_sum(cl["betti"]) == v - e + f, f'{cert["id"]}/p={p}: 候选值违反 E-P'
        print(f'[prescreen/M0] {cert["id"]} p={p}: 候选值一致 (faithful={faithful})')
        out.append((p, d1p, d2p, cl))
    return out


# =====================================================================
# M1：穷举式证书生成 —— 全程不用消去法
#   独立性：s 个向量的全部 s×s 子式按排列展开求 det（余子式路线）
#   左逆：逐行在 𝔽_p^n 中穷举
#   覆盖/组合系数：在 𝔽_p^k 中穷举
# =====================================================================

def dot_mod(p, u, v):
    return sum(a * b for a, b in zip(u, v)) % p


def matvec(p, A, x):
    return [dot_mod(p, r, x) for r in A]


def det_perm(p, M):
    """排列展开行列式（Leibniz），M 为 k×k，元素已约化。k=0 → 1。"""
    k = len(M)
    if k == 0:
        return 1 % p
    s = 0
    for sigma in permutations(range(k)):
        invn = sum(1 for a in range(k) for b in range(a + 1, k) if sigma[a] > sigma[b])
        term = 1
        for i in range(k):
            term *= M[i][sigma[i]]
        s += term if invn % 2 == 0 else -term
    return s % p


def independent(p, vecs):
    """vecs（行=向量，长 n）线性无关 ⟺ ∃ 无关的 s×s 子式（列取遍组合）"""
    s = len(vecs)
    if s == 0:
        return True
    n = len(vecs[0])
    for cols in combinations(range(n), s):
        M = [[vecs[i][c] for i in range(s)] for c in cols]  # 行=选定坐标, 列=向量
        if det_perm(p, M) % p != 0:
            return True
    return False


def max_independent_subset(p, vecs):
    """贪心 + 子式独立性检验（返回索引；检验本身非消元）"""
    chosen = []
    for i in range(len(vecs)):
        if independent(p, [vecs[j] for j in chosen] + [vecs[i]]):
            chosen.append(i)
    return chosen


def find_left_inverse(p, B):
    """N (k×n): N·(B列化) = I_k。逐行穷举 𝔽_p^n。"""
    if not B:
        return []
    k, n = len(B), len(B[0])
    rows = []
    for i in range(k):
        found = None
        for r in product(range(p), repeat=n):
            if all(dot_mod(p, r, B[j]) == (1 if j == i else 0) for j in range(k)):
                found = list(r)
                break
        if found is None:
            raise AssertionError("left inverse not found for a purported basis")
        rows.append(found)
    return rows


def find_combo(p, B, x):
    """c ∈ 𝔽_p^k: Σ cᵢBᵢ = x（穷举）"""
    k = len(B)
    for c in product(range(p), repeat=k):
        if [sum(c[i] * B[i][j] for i in range(k)) % p for j in range(len(x))] == x:
            return list(c)
    raise AssertionError("membership failed")


def all_vecs(p, n):
    """严格镜像 Lean vecsP 的枚举顺序（新数字前插、外层按 prev 序）。
    两侧顺序必须逐点一致，否则 cover 的 zip 配对会错位。"""
    if n == 0:
        return [[]]
    prev = all_vecs(p, n - 1)
    return [[d] + pre for pre in prev for d in range(p)]


def gen_certificate(p, dims, d1, d2):
    v, e, f = dims
    # ker ∂₀ = C₀：单位基 + 恒等覆盖 + I 左逆
    k0B = [[1 if j == i else 0 for j in range(v)] for i in range(v)]
    k0N = [list(r) for r in eye(v)] if v else []
    k0C = all_vecs(p, v)  # 单位基下系数即向量本身
    # im ∂₁：d1 列的极大无关组
    cols1 = [ [d1[i][j] for i in range(v)] for j in range(e) ]
    i1idx = max_independent_subset(p, cols1)
    i1B = [cols1[j] for j in i1idx]
    i1N = find_left_inverse(p, i1B)
    i1C = [find_combo(p, i1B, c) for c in cols1]
    # ker ∂₁：穷举判定 + 极大无关组为基 + 逐点组合系数（非核点给占位 []）
    ker1 = [x for x in all_vecs(p, e) if all(y == 0 for y in matvec(p, d1, x))]
    bidx = max_independent_subset(p, ker1)
    k1B = [ker1[j] for j in bidx]
    k1N = find_left_inverse(p, k1B)
    k1C = []
    for x in all_vecs(p, e):
        if all(y == 0 for y in matvec(p, d1, x)):
            k1C.append(find_combo(p, k1B, x))
        else:
            k1C.append([])
    # im ∂₂ / ker ∂₂ 同理
    cols2 = [ [d2[i][j] for i in range(e)] for j in range(f) ]
    i2idx = max_independent_subset(p, cols2)
    i2B = [cols2[j] for j in i2idx]
    i2N = find_left_inverse(p, i2B)
    i2C = [find_combo(p, i2B, c) for c in cols2]
    ker2 = [x for x in all_vecs(p, f) if all(y == 0 for y in matvec(p, d2, x))]
    bidx2 = max_independent_subset(p, ker2)
    k2B = [ker2[j] for j in bidx2]
    k2N = find_left_inverse(p, k2B)
    k2C = []
    for x in all_vecs(p, f):
        if all(y == 0 for y in matvec(p, d2, x)):
            k2C.append(find_combo(p, k2B, x))
        else:
            k2C.append([])
    return {
        "k0": (k0B, k0N, k0C), "k1": (k1B, k1N, k1C), "k2": (k2B, k2N, k2C),
        "i1": (i1B, i1N, i1C), "i2": (i2B, i2N, i2C),
    }


def eye(n):
    return [[1 if j == i else 0 for j in range(n)] for i in range(n)]


# ---------- M1 发射 ----------
def emit_m1_ns(name, base_ns, p, dims, cert, betti_expected):
    v, e, f = dims
    k0B, k0N, k0C = cert["k0"]
    k1B, k1N, k1C = cert["k1"]
    k2B, k2N, k2C = cert["k2"]
    i1B, i1N, i1C = cert["i1"]
    i2B, i2N, i2C = cert["i2"]
    lines = [
        f"namespace {name}",
        f"open {base_ns}",
        f"def k0B : Mat := {lean_mat(k0B)}",
        f"def k0N : Mat := {lean_mat(k0N)}",
        f"def k0C : List (List Nat) := {lean_lol(k0C)}",
        f"def k1B : Mat := {lean_mat(k1B)}",
        f"def k1N : Mat := {lean_mat(k1N)}",
        f"def k1C : List (List Nat) := {lean_lol(k1C)}",
        f"def k2B : Mat := {lean_mat(k2B)}",
        f"def k2N : Mat := {lean_mat(k2N)}",
        f"def k2C : List (List Nat) := {lean_lol(k2C)}",
        f"def i1B : Mat := {lean_mat(i1B)}",
        f"def i1N : Mat := {lean_mat(i1N)}",
        f"def i1C : List (List Nat) := {lean_lol(i1C)}",
        f"def i2B : Mat := {lean_mat(i2B)}",
        f"def i2N : Mat := {lean_mat(i2N)}",
        f"def i2C : List (List Nat) := {lean_lol(i2C)}",
        # --- 平凡 im ∂₃ = {0}：空基（indp 与 cover 均自动成立） ---
        "theorem i3_indp : leftInvOK p ([] : Mat) ([] : Mat) = true := rfl",
        # --- ker ∂₀ = C₀ ---
        f"theorem k0_indp : leftInvOK p k0N k0B = true := rfl",
        f"theorem k0_cover : plainCover p {v} k0B k0C = true := rfl",
        # --- ∂₁ 证书 ---
        "theorem k1_closed : kerClosed p d1 k1B = true := rfl",
        "theorem k1_indp : leftInvOK p k1N k1B = true := rfl",
        "theorem k1_cover : kerCover p d1 k1B k1C = true := rfl",
        "theorem i1_indp : leftInvOK p i1N i1B = true := rfl",
        f"theorem i1_cover : imCover p {v} d1 i1B i1C = true := rfl",
        # --- ∂₂ 证书 ---
        "theorem k2_closed : kerClosed p d2 k2B = true := rfl",
        "theorem k2_indp : leftInvOK p k2N k2B = true := rfl",
        "theorem k2_cover : kerCover p d2 k2B k2C = true := rfl",
        "theorem i2_indp : leftInvOK p i2N i2B = true := rfl",
        f"theorem i2_cover : imCover p {e} d2 i2B i2C = true := rfl",
        # --- 复形（像入核）：∂₁∂₂ = 0 ---
        f"theorem im2_in_ker : matMulF p d1 d2 == zeroMat {v} {f} := rfl",
        # --- 证书 Betti 与 E-P（此时 Betti 完全由被见证维数给出） ---
        f"theorem betti_cert : certBetti k0B.length i1B.length k1B.length i2B.length k2B.length = {lean_list(betti_expected)} := rfl",
        f"theorem euler_certified : alterSum (certBetti k0B.length i1B.length k1B.length i2B.length k2B.length) == chi dims := rfl",
        # --- 总体判定合取（注意 imCover 的 n = 基向量长度 = d 的行数） ---
        f"theorem cert_d1 : certOK p d1 {v} k1B k1N k1C i1B i1N i1C = true := rfl",
        f"theorem cert_d2 : certOK p d2 {e} k2B k2N k2C i2B i2N i2C = true := rfl",
        # --- M0 算法降级为被测对象：rankF 必须与证书维数一致 ---
        "theorem agree_rank_d1 : rankF p d1 = i1B.length := rfl",
        "theorem agree_rank_d2 : rankF p d2 = i2B.length := rfl",
        "theorem agree_ker1_dim : atD dims 1 0 - rankF p d1 = k1B.length := rfl",
        "theorem agree_ker2_dim : atD dims 2 0 - rankF p d2 = k2B.length := rfl",
        f"end {name}",
    ]
    return "\n".join(lines)


def build_m1(kernel_src, certdefs_src, screened):
    parts = [
        kernel_src.rstrip("\n"),
        certdefs_src.rstrip("\n"),
        "-- ======== M0 定义段（p/dims/d1/d2 及 M0 判定，M1 复用）========",
    ]
    parts += m0_ns_blocks(screened)
    parts += [
        "-- ======== M1 证书部分：由 tools/check.py 穷举生成；判定=声明式等式 ========",
        "-- ======== 消去法 rankF 在本节只出现在 agree_* 交叉核对中 ========",
    ]
    base_ns = {"tetra": "Tetra", "rp2": "RP2"}
    for cert, claims in screened:
        for (p, d1, d2, cl) in claims:
            certc = gen_certificate(p, cert["dims"], d1, d2)
            if cert["id"] == "tetra":
                base, ns = "Tetra", "M1Tetra"
            else:
                base, ns = f"RP2F{p}", f"M1RP2F{p}"
            parts.append(emit_m1_ns(ns, base, p, cert["dims"], certc, cl["betti"]))
    parts += [
        "#print axioms M1Tetra.betti_cert",
        "#print axioms M1Tetra.euler_certified",
        "#print axioms M1Tetra.k1_cover",
        "#print axioms M1Tetra.agree_rank_d1",
        "#print axioms M1RP2F3.betti_cert",
        "#print axioms M1RP2F2.betti_cert",
    ]
    return "\n\n".join(parts) + "\n", {(c["id"], cl[0]): cl for c, cls in screened for cl in cls}


# ---------- 阴性对照 M1：三种伪证书必须被内核拒绝 ----------
def build_tamper_m1(kernel_src, certdefs_src, tetra_cert, tetra_d1):
    c = tetra_cert
    # T1 伪造左逆（全零 N）；T2 基删一个仍谎称覆盖；T3 第一列系数全零（指鹿为马）
    k1B_short = c["k1"][0][:-1]
    k, i1B_len = len(c["i1"][0]), len(c["i1"][0])
    bad_i1C = [[0] * i1B_len] + c["i1"][2][1:]
    kernel_head = kernel_src.rstrip("\n") + "\n\n" + certdefs_src.rstrip("\n")
    kl = len(kernel_head.splitlines())
    tail = [
        "",
        "-- ======== M1 阴性对照：三条伪证书必须逐条编译失败 ========",
        f"def d1t : Mat := {lean_mat(tetra_d1)}",
        f"def k1B : Mat := {lean_mat(c['k1'][0])}",
        f"def k1N_bad : Mat := {lean_mat([[0] * 6, [0] * 6, [0] * 6])}",
        f"def k1C : List (List Nat) := {lean_lol(c['k1'][2])}",
        f"def i1B : Mat := {lean_mat(c['i1'][0])}",
        f"def i1N : Mat := {lean_mat(c['i1'][1])}",
        f"def i1C_bad : List (List Nat) := {lean_lol(bad_i1C)}",
        "theorem M1N1_fake_left_inverse : leftInvOK 2 k1N_bad k1B = true := rfl",
        "theorem M1N2_short_basis_still_covers :"
        " kerCover 2 d1t (" + lean_mat(k1B_short) + ") k1C = true := rfl",
        "theorem M1N3_wrong_im_combos : imCover 2 4 d1t i1B i1C_bad = true := rfl",
    ]
    text = kernel_head + "\n" + "\n".join(tail) + "\n"
    marks = {
        "M1N1_fake_left_inverse": kl + 9,
        "M1N2_short_basis_still_covers": kl + 10,
        "M1N3_wrong_im_combos": kl + 11,
    }
    return text, marks


# ---------- 运行 ----------
def run_lean(path):
    r = subprocess.run([str(LEAN_EXE), str(path)], capture_output=True,
                       text=True, encoding="utf-8", errors="replace", timeout=2400)
    return (r.stdout or "") + (r.stderr or "")


def judge_pass(label, path, expect_errors=0, name_re=None, marks=None):
    out = run_lean(path)
    errs = out.count("error:")
    ok = (errs == expect_errors) if marks is None else True
    if errs != expect_errors:
        ok = False
        print(f"[kernel] {label}: error 数 {errs} ≠ 预期 {expect_errors}")
        print(out[:2500])
    if marks:
        err_lines = {int(m.group(1)) for m in re.finditer(rf"{name_re}:(\d+):\d+: error:", out)}
        for nm, ln in marks.items():
            rejected = any(abs(e - ln) <= 3 for e in err_lines)
            print(f"[negative-control] {nm} @line {ln}: " +
                  ("REJECTED(符合预期)" if rejected else "ACCEPTED(严重！)"))
            ok = ok and rejected
    else:
        print(f"[kernel] {label}: {'全部通过（0 error）' if errs == 0 else '见上'}")
    for line in out.splitlines():
        if "axioms" in line:
            print("  " + line.strip())
    return ok


def m0_ns_blocks(screened):
    blocks = []
    for cert, claims in screened:
        for (p, d1, d2, cl) in claims:
            ns = cert["lean_namespace"] + (f"F{p}" if cert["id"] == "rp2" else "")
            blocks.append(emit_ns(ns, p, cert["dims"], d1, d2, cl, EXTRAS[(cert["id"], p)]))
    return blocks


def build_m0(kernel_src, screened):
    parts = [kernel_src.rstrip("\n"),
             "-- ======== 以下由 tools/check.py 从证书发射；判定权在 Lean 内核 ========"]
    parts += m0_ns_blocks(screened)
    parts += [
        "#print axioms Tetra.rank_d1",
        "#print axioms Tetra.judge_ok",
        "#print axioms Tetra.naive_rule_refuted",
        "#print axioms RP2F2.naive_rule_coincides",
        "#print axioms RP2F3.naive_rule_fails",
        "#print axioms RP2F3.rule_swap_detected",
    ]
    return "\n\n".join(parts) + "\n"


def emit_ns(name, p, dims, d1, d2, cl, extras):
    v, _, f = dims
    return "\n".join(
        [
            f"namespace {name}",
            f"def p : Nat := {p}",
            f"def dims : List Nat := {lean_list(dims)}",
            f"def d1 : Mat := {lean_mat(d1)}",
            f"def d2 : Mat := {lean_mat(d2)}",
            "theorem wf_ok : wf p d1 && wf p d2 := rfl",
            f"theorem complex_ok : matMulF p d1 d2 == zeroMat {v} {f} := rfl",
            f"theorem rank_d1 : rankF p d1 = {cl['rank_d1']} := rfl",
            f"theorem rank_d2 : rankF p d2 = {cl['rank_d2']} := rfl",
            f"theorem betti : bettiF p dims d1 d2 = {lean_list(cl['betti'])} := rfl",
            "theorem euler_poincare : alterSum (bettiF p dims d1 d2) == chi dims := rfl",
            "theorem judge_ok : judge p dims d1 d2 = true := rfl",
        ]
        + extras + [f"end {name}"]
    )


EXTRAS = {
    ("tetra", 2): [
        "theorem b1_is_zero : atD (bettiF p dims d1 d2) 1 0 = 0 := rfl",
        "theorem cycle_rank_is_three : cycleRank dims 1 = 3 := rfl",
        "theorem naive_rule_refuted : atD (bettiF p dims d1 d2) 1 0 ≠ cycleRank dims 1 := by decide",
    ],
    ("rp2", 2): [
        "theorem naive_rule_coincides : atD (bettiF p dims d1 d2) 1 0 == cycleRank dims 1 := rfl",
    ],
    ("rp2", 3): [
        "theorem naive_rule_fails : atD (bettiF p dims d1 d2) 1 0 ≠ cycleRank dims 1 := by decide",
        "theorem rule_swap_detected : atD (bettiF 2 [1, 1, 1] [[0]] [[0]]) 1 0 ≠"
        " atD (bettiF 3 [1, 1, 1] [[0]] [[2]]) 1 0 := by decide",
    ],
}


def build_tamper(kernel_src, d1_reduced):
    d2t = [[1, 1, 0, 0], [1, 0, 1, 0], [0, 1, 1, 0], [1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]]
    d2t[3][0] = 0
    kernel = kernel_src.rstrip("\n")
    kl = len(kernel.splitlines())
    tail = [
        "",
        "-- ======== M0 阴性对照：以下三条 theorem 必须逐条编译失败 ========",
        f"def tetra_d1 : Mat := {lean_mat(d1_reduced)}",
        f"def tampered_d2 : Mat := {lean_mat(d2t)}",
        "theorem N1_wrong_rank : rankF 2 tetra_d1 = 4 := by decide",
        "theorem N2_broken_complex : judge 2 [4, 6, 4] tetra_d1 tampered_d2 = true := by decide",
        "theorem N3_illegal_representative : judge 2 [1, 1, 1] [[0]] [[2]] = true := by decide",
    ]
    text = kernel + "\n" + "\n".join(tail) + "\n"
    marks = {"N1_wrong_rank": kl + 4, "N2_broken_complex": kl + 5,
             "N3_illegal_representative": kl + 6}
    return text, marks


# =====================================================================
# APP：同构不同类——三个新领域判例（化学守恒量 / 流行病学 OR↔RR / GRIM）
# 每个判例同样给出：真裁决 + 病规则反例 + 病规则恰好通过的机制留档
# =====================================================================

APPS = ROOT / "certificates" / "applications.json"


def build_app(kernel_src, certdefs_src):
    apps = json.loads(APPS.read_text(encoding="utf-8"))
    # ---- chem ----
    chem = next(a for a in apps["apps"] if a["id"] == "chem_conservation")
    p = chem["p"]
    nmat = chem["matrix"]
    r = rank_fp(p, nmat)
    assert r == chem["claims"]["rank"], "chem rank 预筛失败"
    # ker 基（穷举）
    ker = [x for x in all_vecs(p, 2) if all(y == 0 for y in matvec(p, nmat, x))]
    bidx = max_independent_subset(p, ker)
    kB = [ker[j] for j in bidx]
    kN = find_left_inverse(p, kB)
    kC = []
    for x in all_vecs(p, 2):
        if all(y == 0 for y in matvec(p, nmat, x)):
            kC.append(find_combo(p, kB, x))
        else:
            kC.append([])
    assert len(kB) == chem["claims"]["true_count"]
    # ---- epi ----
    epi = next(a for a in apps["apps"] if a["id"] == "epi_or_rr")["claims"]
    co, cd = epi["common_or_num"], epi["common_or_den"]
    cr, cs = epi["common_rr_num"], epi["common_rr_den"]
    ro, rd = epi["rare_or_num"], epi["rare_or_den"]
    rr, rs = epi["rare_rr_num"], epi["rare_rr_den"]
    assert co * 1000 != cr * cd and co * 1000 - cr * cd > (cr * cd) // 10
    assert rr * rd - ro * rs <= (rr * rd) // 10  # rare: |99000-90000|=9000 ≤ 9900
    # ---- grim ----
    g = next(a for a in apps["apps"] if a["id"] == "grim_integer")["claims"]
    assert g["scaled_prod"] == 42 * 8 and g["ok_prod"] == 425 * 8
    assert (5 * 34) - 168 == 2 and abs(5 * 33 - 168) == 3  # 容差 2 严格小于无解

    sections = [
        "\nnamespace AppChem",
        f"def nmat : Mat := {lean_mat(nmat)}",
        f"def kB : Mat := {lean_mat(kB)}",
        f"def kN : Mat := {lean_mat(kN)}",
        f"def kC : List (List Nat) := {lean_lol(kC)}",
        f"theorem rank_claim : rankF {p} nmat = {r} := rfl",
        f"theorem ker_closed : kerClosed {p} nmat kB = true := rfl",
        f"theorem ker_indp : leftInvOK {p} kN kB = true := rfl",
        f"theorem ker_cover : kerCover {p} nmat kB kC = true := rfl",
        "theorem true_count : 2 - rankF 2 nmat = 1 := rfl",
        "theorem naive_count : 2 - 2 = 0 := rfl",
        "theorem naive_rule_refuted : (2 - rankF 2 nmat) ≠ (2 - 2) := by decide",
        "end AppChem",
        "\nnamespace AppEpi",
        "theorem or_common_val : (3600 : Nat) = 6 * 600 := rfl",
        "theorem rr_common_val : (4000 : Nat) = 4 * 1000 := rfl",
        "theorem or_ne_rr_common : 3600 * 1000 ≠ 4000 * 600 := by decide",
        "theorem or_rr_far_common : 3600 * 1000 - 4000 * 600 > (4000 * 600) / 10 := by decide",
        "theorem or_rr_close_rare : (100 * 990 - 90 * 1000) * 10 ≤ 100 * 990 := by decide",
        "end AppEpi",
        "\nnamespace AppGrim",
        "theorem exact_fail : (42 * 8) % 10 ≠ 0 := by decide",
        "theorem escape_closed :"
        " (List.range 61).all (fun s => Nat.max (5 * s) 168 - Nat.min (5 * s) 168 >= 2) = true := by decide",
        "theorem ok_control : (425 * 8) % 100 == 0 := by decide",
        "theorem ok_control3 : (4125 * 8) % 1000 == 0 := by decide",
        "end AppGrim",
        "\nnamespace AppGrim2",
        "theorem row1_legal : (5 * 2) % 10 == 0 := rfl",
        "theorem row2_legal : (10 * 2) % 10 == 0 := rfl",
        "theorem total_legal_single : (10 * 4) % 10 == 0 := rfl",
        "theorem sums_T : 5 * 2 / 10 = 1 ∧ 10 * 2 / 10 = 2 ∧ 10 * 4 / 10 = 4 := by decide",
        "theorem cross_violation : 1 + 2 ≠ 4 := by decide",
        "theorem control_consistent : (75 * 4) % 100 == 0 ∧ 75 * 4 / 100 = 1 + 2 := by decide",
        "end AppGrim2",
        "#print axioms AppChem.naive_rule_refuted",
        "#print axioms AppChem.ker_cover",
        "#print axioms AppEpi.or_rr_far_common",
        "#print axioms AppEpi.or_rr_close_rare",
        "#print axioms AppGrim.escape_closed",
        "#print axioms AppGrim.ok_control",
        "#print axioms AppGrim2.cross_violation",
        "#print axioms AppGrim2.control_consistent",
    ]
    text = "\n".join([kernel_src.rstrip("\n"), certdefs_src.rstrip("\n")] + sections) + "\n"

    kl_text = "\n".join([kernel_src.rstrip("\n"), certdefs_src.rstrip("\n")])
    kl = len(kl_text.splitlines())
    tail = [
        "",
        "-- ======== 应用层阴性对照：四条领域谎言必须逐条 REJECTED ========",
        "theorem A1_rank_lie : rankF 2 [[1,1],[1,1]] = 2 := by decide",
        "theorem A2_or_equals_rr : 3600 * 1000 = 4000 * 600 := by decide",
        "theorem A3_grim_clean : (42 * 8) % 10 == 0 := by decide",
        "theorem A4_cross_clean : 1 + 2 = 4 := by decide",
    ]
    tam = kl_text + "\n" + "\n".join(tail) + "\n"
    marks = {"A1_rank_lie": kl + 3, "A2_or_equals_rr": kl + 4,
             "A3_grim_clean": kl + 5, "A4_cross_clean": kl + 6}
    return text, tam, marks


# =====================================================================
# M2：批量反例闭环——cycle-rank 规则（b₁ ?= E−V+comp）的适用域测绘
#   六实例（p=3 定向规约）：rank∂₂=0 组（三角图/T²/Σ₂）内核判"符合"；
#   rank∂₂>0 组（S²/Klein/RP²）内核判"反例"；χ 奇偶推论在 Klein 上"恰好通过"、
#   在 RP² 上"当场失败"——双层留档。
# =====================================================================

M2_INSTANCES = [
    # (ns, dims, d1_mod3, d2_mod3, expect)  expect: "agree" | "refute"
    ("M2Tri", [3, 3, 0],
     [[2, 2, 0], [1, 0, 2], [0, 1, 1]],
     [[], [], []], "agree"),
    ("M2T2", [1, 2, 1],
     [[0, 0]],
     [[0], [0]], "agree"),
    ("M2Sig2", [1, 4, 1],
     [[0, 0, 0, 0]],
     [[0], [0], [0], [0]], "agree"),
    ("M2S2", [4, 6, 4],
     [[2, 2, 2, 0, 0, 0], [1, 0, 0, 2, 2, 0], [0, 1, 0, 1, 0, 2], [0, 0, 1, 0, 1, 1]],
     [[1, 1, 0, 0], [2, 0, 1, 0], [0, 2, 2, 0], [1, 0, 0, 1], [0, 1, 0, 2], [0, 0, 1, 1]], "refute"),
    ("M2K", [1, 2, 1],
     [[0, 0]],
     [[0], [2]], "refute"),
    ("M2RP2", [1, 1, 1],
     [[0]],
     [[2]], "refute"),
]


def build_m2(kernel_src):
    parts = [kernel_src.rstrip("\n"),
             "-- ======== M2：cycle-rank 规则批量裁决（p=3，全部 wf/复形/E-P 内核自证）========"]
    summary = []
    for (ns, dims, d1, d2, expect) in M2_INSTANCES:
        p = 3
        v, e, f = dims
        prod = matmul_q(d1, d2 if f else [[] for _ in range(v)])
        assert all(x % 3 == 0 for row in prod for x in row), f"{ns}: 复形条件预筛失败"
        r1 = rank_fp(p, d1)
        r2 = rank_fp(p, d2) if f else 0
        b1 = (e - r1) - r2
        cyc = e - v + 1
        ok = (b1 == cyc)
        assert (expect == "agree") == ok, f"{ns}: 预筛与预期违背 (b1={b1}, rule={cyc})"
        chi = v - e + f
        lines = [
            f"namespace {ns}",
            f"def dims : List Nat := {lean_list(dims)}",
            f"def d1 : Mat := {lean_mat(d1)}",
            f"def d2 : Mat := {lean_mat(d2)}",
            f"theorem wf_ok : wf 3 d1 && wf 3 d2 := rfl",
            f"theorem complex_ok : matMulF 3 d1 d2 == zeroMat {v} {f} := rfl",
            f"theorem rank_d1 : rankF 3 d1 = {r1} := rfl",
            f"theorem rank_d2 : rankF 3 d2 = {r2} := rfl",
            f"theorem betti1 : atD (bettiF 3 dims d1 d2) 1 0 = {b1} := rfl",
            f"theorem rule_pred : cycleRank dims 1 = {cyc} := rfl",
        ]
        if ok:
            lines.append("theorem rule_agrees : cycleRank dims 1 = atD (bettiF 3 dims d1 d2) 1 0 := rfl")
        else:
            lines.append("theorem rule_refuted : cycleRank dims 1 ≠ atD (bettiF 3 dims d1 d2) 1 0 := by decide")
        # χ 奇偶推论（另一条病规则："闭曲面 χ 必为偶数"）
        if ns == "M2K":
            lines.append("theorem chi_even_parity_passes : (chi dims) % 2 = 0 := by decide")
        if ns == "M2RP2":
            lines.append("theorem chi_even_parity_fails : (chi dims) % 2 = 1 := by decide")
        lines.append(f"end {ns}")
        parts.append("\n".join(lines))
        summary.append((ns, r2, b1, cyc, "agree" if ok else "REFUTED", chi))
    parts += [
        "#print axioms M2Tri.rule_agrees",
        "#print axioms M2T2.rule_agrees",
        "#print axioms M2Sig2.rule_agrees",
        "#print axioms M2S2.rule_refuted",
        "#print axioms M2K.rule_refuted",
        "#print axioms M2RP2.rule_refuted",
        "#print axioms M2K.chi_even_parity_passes",
    ]
    text = "\n\n".join(parts) + "\n"

    # tamper4：关于"符合组"的谎 + 复形破坏
    bad_d2 = [[1, 1, 0, 0], [2, 0, 1, 0], [0, 2, 2, 0], [0, 0, 0, 1], [0, 1, 0, 2], [0, 0, 1, 1]]
    kl = len(kernel_src.rstrip("\n").splitlines())
    tail = [
        "",
        "-- ======== M2 阴性对照：三条谎言必须逐条 REJECTED ========",
        "theorem B1_torus_not_refuted : (2 : Nat) ≠ 2 := by decide",
        "theorem B2_klein_agrees : (2 : Nat) = 1 := by decide",
        f"def bad_d2 : Mat := {lean_mat(bad_d2)}",
        f"def sd1 : Mat := {lean_mat(M2_INSTANCES[3][2])}",
        "theorem B3_broken_s2 : judge 3 [4, 6, 4] sd1 bad_d2 = true := by decide",
    ]
    tam = kernel_src.rstrip("\n") + "\n" + "\n".join(tail) + "\n"
    marks = {"B1_torus_not_refuted": kl + 3, "B2_klein_agrees": kl + 4, "B3_broken_s2": kl + 7}
    return text, tam, marks, summary


# =====================================================================
# M2.5：关联矩阵秩引理的逐图森林证书 + 偏差恒等式（Bias.lean 为条件一般形）
#   对每个 M2 实例：森林基（列的极大无关组）+ 左逆 + 全列覆盖系数
#   ⇒ rank ∂₁ = V − comp 被"见证"而非"算出"；恒等式在证书维数上逐图闭合。
# =====================================================================

def components(v, cols, p):
    par = list(range(v))

    def find(a):
        while par[a] != a:
            par[a] = par[par[a]]
            a = par[a]
        return a
    for c in cols:
        nz = [i for i, x in enumerate(c) if x % p != 0]
        for b in nz[1:]:
            ra, rb = find(nz[0]), find(b)
            if ra != rb:
                par[ra] = rb
    return len({find(i) for i in range(v)})


def build_m25(kernel_src, certdefs_src):
    parts = [kernel_src.rstrip("\n"), certdefs_src.rstrip("\n"),
             "-- ======== M2 定义段（M25 复用 d1/d2/dims）========"]
    for (ns, dims, d1, d2, _exp) in M2_INSTANCES:
        parts.append("\n".join([
            f"namespace {ns}",
            f"def dims : List Nat := {lean_list(dims)}",
            f"def d1 : Mat := {lean_mat(d1)}",
            f"def d2 : Mat := {lean_mat(d2)}",
            f"end {ns}",
        ]))
    parts.append("-- ======== M2.5：森林证书（穷举生成）；rank∂₁=V−comp 被见证 ========",)
    parts.append("-- ======== 偏差恒等式逐图闭合：cycle = (E−|F|−|G|) + |G| ========")
    first = None
    for (ns, dims, d1, d2, _exp) in M2_INSTANCES:
        p = 3
        v, e, f = dims
        cols1 = [[d1[i][j] for i in range(v)] for j in range(e)]
        fidx = max_independent_subset(p, cols1)
        fB = [cols1[j] for j in fidx]
        fN = find_left_inverse(p, fB)
        fC = [find_combo(p, fB, c) for c in cols1]
        comp = components(v, cols1, p)
        assert len(fB) == v - comp, f"{ns}: 森林规模 ≠ V−comp（{len(fB)} vs {v - comp}）"
        cols2 = [[d2[i][j] for i in range(e)] for j in range(f)] if f else []
        gidx = max_independent_subset(p, cols2)
        gB = [cols2[j] for j in gidx]
        gN = find_left_inverse(p, gB)
        gC = [find_combo(p, gB, c) for c in cols2]
        tns = "M25" + ns[2:]
        lines = [
            f"namespace {tns}",
            f"open {ns}",
            f"def fB : Mat := {lean_mat(fB)}",
            f"def fN : Mat := {lean_mat(fN)}",
            f"def fC : List (List Nat) := {lean_lol(fC)}",
            f"def gB : Mat := {lean_mat(gB)}",
            f"def gN : Mat := {lean_mat(gN)}",
            f"def gC : List (List Nat) := {lean_lol(gC)}",
            "theorem forest_indp : leftInvOK 3 fN fB = true := rfl",
            f"theorem forest_spans : imCover 3 {v} d1 fB fC = true := rfl",
            f"theorem forest_size : fB.length = {v} - {comp} := rfl",
            "theorem rank_agree : rankF 3 d1 = fB.length := rfl",
            "theorem g_indp : leftInvOK 3 gN gB = true := rfl",
            f"theorem g_spans : imCover 3 {e} d2 gB gC = true := rfl",
            "theorem g_agree : rankF 3 d2 = gB.length := rfl",
            "theorem bias_certified : cycleRank dims 1 = ((atD dims 1 0 - fB.length - gB.length) + gB.length) := rfl",
            "end " + tns,
        ]
        parts.append("\n".join(lines))
        if ns == "M2Tri":
            first = (tns, fB, fC, v, e)
    parts += [
        "#print axioms M25Tri.bias_certified",
        "#print axioms M25Tri.forest_spans",
        "#print axioms M25S2.bias_certified",
    ]
    text = "\n\n".join(parts) + "\n"

    # Tamper6：删边谎称覆盖 + 规模谎言（基于三角图森林）
    tns, fB, fC, v, e = first
    short = [row for row in fB[:-1]]
    tam = text + "\n".join([
        "",
        "-- ======== M2.5 阴性对照：两条伪证书必须逐条 REJECTED ========",
        f"theorem T6a_truncated_spans : imCover 3 {v} M2Tri.d1 {lean_mat(short)} {tns}.fC = true := by decide",
        f"theorem T6b_forest_size_lie : {tns}.fB.length = {v} := by decide",
    ]) + "\n"
    return text, tam


def main():
    if not LEAN_EXE.exists():
        print(f"FATAL: 找不到 lean.exe: {LEAN_EXE}")
        return 2
    certs_raw = json.loads(CERT.read_text(encoding="utf-8"))
    kernel_src = (LEAN_DIR / "Kernel.lean").read_text(encoding="utf-8")
    certdefs_src = (LEAN_DIR / "CertDefs.lean").read_text(encoding="utf-8")
    ok = True

    screened = []
    tetra_d1 = tetra_cert = None
    for cert in certs_raw["complexes"]:
        claims = pre_screen(cert)
        screened.append((cert, claims))
        if cert["id"] == "tetra":
            tetra_d1 = claims[0][1]
            tetra_cert = gen_certificate(claims[0][0], cert["dims"],
                                         claims[0][1], claims[0][2])

    # ---- M0 判定 ----
    (LEAN_DIR / "M0.lean").write_text(build_m0(kernel_src, screened), encoding="utf-8")
    ok = judge_pass("M0.lean", LEAN_DIR / "M0.lean") and ok

    # ---- M1 判定 ----
    m1_text, _ = build_m1(kernel_src, certdefs_src, screened)
    (LEAN_DIR / "M1.lean").write_text(m1_text, encoding="utf-8")
    ok = judge_pass("M1.lean", LEAN_DIR / "M1.lean") and ok

    # ---- M0 阴性对照 ----
    tam, marks = build_tamper(kernel_src, tetra_d1)
    (LEAN_DIR / "Tamper.lean").write_text(tam, encoding="utf-8")
    ok = judge_pass("Tamper.lean", LEAN_DIR / "Tamper.lean",
                    expect_errors=3, name_re=r"Tamper\.lean", marks=marks) and ok

    # ---- M1 阴性对照 ----
    tam2, marks2 = build_tamper_m1(kernel_src, certdefs_src, tetra_cert, tetra_d1)
    (LEAN_DIR / "Tamper2.lean").write_text(tam2, encoding="utf-8")
    ok = judge_pass("Tamper2.lean", LEAN_DIR / "Tamper2.lean",
                    expect_errors=6, name_re=r"Tamper2\.lean", marks=marks2) and ok

    # ---- 应用层：同构不同类（化学 / 流行病学 / GRIM）----
    app_text, app_tam, app_marks = build_app(kernel_src, certdefs_src)
    (LEAN_DIR / "APP.lean").write_text(app_text, encoding="utf-8")
    ok = judge_pass("APP.lean", LEAN_DIR / "APP.lean") and ok
    (LEAN_DIR / "Tamper3.lean").write_text(app_tam, encoding="utf-8")
    ok = judge_pass("Tamper3.lean", LEAN_DIR / "Tamper3.lean",
                    expect_errors=4, name_re=r"Tamper3\.lean", marks=app_marks) and ok

    # ---- M2：cycle-rank 规则批量裁决 ----
    m2_text, m2_tam, m2_marks, m2_summary = build_m2(kernel_src)
    (LEAN_DIR / "M2.lean").write_text(m2_text, encoding="utf-8")
    ok = judge_pass("M2.lean", LEAN_DIR / "M2.lean") and ok
    (LEAN_DIR / "Tamper4.lean").write_text(m2_tam, encoding="utf-8")
    ok = judge_pass("Tamper4.lean", LEAN_DIR / "Tamper4.lean",
                    expect_errors=3, name_re=r"Tamper4\.lean", marks=m2_marks) and ok
    print("\n[m2-summary] 规则适用域测绘（内核裁决后）：")
    for (ns, r2, b1, cyc, verd, chii) in m2_summary:
        print(f"  {ns:8s} rank∂₂={r2} 真b₁={b1} 规则={cyc} χ={chii} → {verd}")

    # ---- 5K 内核：Recognition.lean + Tamper5（五条谎言，含 T-B）----
    rec_path = LEAN_DIR / "Recognition.lean"
    if rec_path.exists():
        ok = judge_pass("Recognition.lean", rec_path) and ok
        rec_src = rec_path.read_text(encoding="utf-8")
        tam5 = rec_src.rstrip("\n") + "\n\n" + "\n".join([
            "-- ======== 5K 内核阴性对照：五条谎言必须逐条 REJECTED ========",
            "theorem L1_comfort_lie : Rec.refPreserved [false, false, false] = false := by decide",
            "theorem L2_extractor_exists : ∃ E ∈ Rec.candidateEs,",
            "    (E (Rec.visible Rec.w1) = Rec.w1.knows) && (E (Rec.visible Rec.w2) = Rec.w2.knows) := by decide",
            "theorem L3_republish_repairs : Rec.canState [false, true] = true := by decide",
            "theorem L4_crowd_knows : Rec.collectiveKnows Rec.gtCrowd = true := by decide",
            "theorem L5_truth_just_enough : Rec.gtCrowd.all (fun b => Rec.knowsG b) = true := by decide",
        ]) + "\n"
        (LEAN_DIR / "Tamper5.lean").write_text(tam5, encoding="utf-8")
        lines5 = tam5.splitlines()
        marks5 = {n: i + 1 for n in ("L1_comfort_lie", "L2_extractor_exists",
                                     "L3_republish_repairs", "L4_crowd_knows",
                                     "L5_truth_just_enough")
                  for i, l in enumerate(lines5) if l.startswith("theorem " + n)}
        ok = judge_pass("Tamper5.lean", LEAN_DIR / "Tamper5.lean",
                        expect_errors=5, name_re=r"Tamper5\.lean", marks=marks5) and ok

    # ---- M2.5：Bias.lean（条件一般形）+ M25.lean（逐图森林证书）+ Tamper6 ----
    bias_path = LEAN_DIR / "Bias.lean"
    if bias_path.exists():
        ok = judge_pass("Bias.lean", bias_path) and ok
    m25_text, m25_tam = build_m25(kernel_src, certdefs_src)
    (LEAN_DIR / "M25.lean").write_text(m25_text, encoding="utf-8")
    ok = judge_pass("M25.lean", LEAN_DIR / "M25.lean") and ok
    (LEAN_DIR / "Tamper6.lean").write_text(m25_tam, encoding="utf-8")
    t6lines = m25_tam.splitlines()
    marks6 = {n: i + 1 for n in ("T6a_truncated_spans", "T6b_forest_size_lie")
              for i, l in enumerate(t6lines) if l.startswith("theorem " + n)}
    ok = judge_pass("Tamper6.lean", LEAN_DIR / "Tamper6.lean",
                    expect_errors=2, name_re=r"Tamper6\.lean", marks=marks6) and ok

    print(f"\nRESULT: {'ALL GREEN' if ok else 'FAILED'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
