#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""tools/check.py — M0: 证书预筛 → Lean 定理发射 → 内核裁决 → 阴性对照。

分工（这是整个 MVP 的宪法）：
  * certificates/cell_complexes.json          源数据（Z 上带符号边界矩阵 + 候选秩/Betti）
  * 本脚本                                    独立实现（fractions 精确 ℚ 消元 + mod-p 消元）
                                              做预筛，并把候选值发射成 Lean 命题——只生成，不裁决
  * lean/Kernel.lean + lean/M0.lean           Lean 内核重算并裁决（唯一裁判；rfl/decide）
  * lean/Tamper.lean                          阴性对照：被篡改的“定理”必须按行号逐条编译失败

等式类判定用 term-mode `rfl`（纯 kernel 自减）；反向不等式（≠）用 `by decide`。
退出码 0 = 全绿。
"""
import json
import os
import re
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERT = ROOT / "certificates" / "cell_complexes.json"
LEAN_DIR = ROOT / "lean"
LEAN_EXE = Path(os.path.expanduser("~")) / ".elan" / "bin" / "lean.exe"


# ---------- 独立 ℚ 秩（分数消元；与 Lean 侧纯 mod-p Nat 算法是不同实现） ----------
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


def lean_list(xs):
    return "[" + ", ".join(map(str, xs)) + "]"


# ---------- 预筛 ----------
def pre_screen(cert):
    v, e, f = dims = cert["dims"]
    d1q, d2q = cert["d1_q"], cert["d2_q"]
    assert len(d1q) == v and all(len(r) == e for r in d1q), f'{cert["id"]}: d1 shape'
    assert len(d2q) == e and all(len(r) == f for r in d2q), f'{cert["id"]}: d2 shape'
    assert matmul_q(d1q, d2q) == [[0] * f for _ in range(v)], \
        f'{cert["id"]}: Z 复形条件 d1*d2=0 失败'
    r1q, r2q = rank_q(d1q), rank_q(d2q)
    print(f'[prescreen] {cert["id"]}: d1*d2=0 (Z) 通过; rank_Q = ({r1q}, {r2q})')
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
        print(f'[prescreen] {cert["id"]} p={p}: 候选值与独立预筛一致 (faithful={faithful})')
        out.append((p, d1p, d2p, cl))
    return out


# ---------- 发射正常裁决文件 ----------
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
        + extras
        + [f"end {name}"]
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


def build_m0(kernel_src, screened):
    parts = [kernel_src.rstrip("\n"),
             "-- ======== 以下由 tools/check.py 从证书发射；判定权在 Lean 内核 ========"]
    for cert, claims in screened:
        for (p, d1, d2, cl) in claims:
            ns = cert["lean_namespace"] + (f"F{p}" if cert["id"] == "rp2" else "")
            parts.append(emit_ns(ns, p, cert["dims"], d1, d2, cl, EXTRAS[(cert["id"], p)]))
    parts += [
        "#print axioms Tetra.rank_d1",
        "#print axioms Tetra.judge_ok",
        "#print axioms Tetra.naive_rule_refuted",
        "#print axioms RP2F2.naive_rule_coincides",
        "#print axioms RP2F3.naive_rule_fails",
        "#print axioms RP2F3.rule_swap_detected",
    ]
    return "\n\n".join(parts) + "\n"


# ---------- 发射阴性对照（记录每条伪定理所在行号，要求 lean 在对应行报 error） ----------
def build_tamper(kernel_src, d1_reduced):
    d2t = [[1, 1, 0, 0], [1, 0, 1, 0], [0, 1, 1, 0], [1, 0, 0, 1], [0, 1, 0, 1], [0, 0, 1, 1]]
    d2t[3][0] = 0  # 去掉 e3×f0 的 +1 → 复形条件破坏
    kernel = kernel_src.rstrip("\n")
    kl = len(kernel.splitlines())
    tail = [
        "",
        "-- ======== 阴性对照：以下三条 theorem 必须逐条编译失败 ========",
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


def run_lean(path):
    r = subprocess.run([str(LEAN_EXE), str(path)], capture_output=True,
                       text=True, encoding="utf-8", errors="replace", timeout=1200)
    return (r.stdout or "") + (r.stderr or "")


def main():
    if not LEAN_EXE.exists():
        print(f"FATAL: 找不到 lean.exe: {LEAN_EXE}")
        return 2
    certs_raw = json.loads(CERT.read_text(encoding="utf-8"))
    kernel_src = (LEAN_DIR / "Kernel.lean").read_text(encoding="utf-8")
    ok = True

    screened = []
    tetra_d1 = None
    for cert in certs_raw["complexes"]:
        claims = pre_screen(cert)
        screened.append((cert, claims))
        if cert["id"] == "tetra":
            tetra_d1 = claims[0][1]

    # ---- 正常裁决 ----
    m0 = build_m0(kernel_src, screened)
    (LEAN_DIR / "M0.lean").write_text(m0, encoding="utf-8")
    out = run_lean(LEAN_DIR / "M0.lean")
    errs = out.count("error:")
    if errs == 0:
        print("[kernel] M0.lean: 全部命题由 Lean 内核裁决通过（0 error）")
    else:
        ok = False
        print(f"[kernel] M0.lean: {errs} 个 error —— 裁决未通过：")
        print(out[:4000])
    for line in out.splitlines():
        if "axioms" in line:
            print("  " + line.strip())

    # ---- 阴性对照 ----
    tam, marks = build_tamper(kernel_src, tetra_d1)
    (LEAN_DIR / "Tamper.lean").write_text(tam, encoding="utf-8")
    out2 = run_lean(LEAN_DIR / "Tamper.lean")
    err_line_nos = {int(m.group(1)) for m in
                    re.finditer(r"Tamper\.lean:(\d+):\d+: error:", out2)}
    for name, ln in marks.items():
        rejected = any(abs(e - ln) <= 3 for e in err_line_nos)
        print(f"[negative-control] {name} @line {ln}: " +
              ("REJECTED(符合预期)" if rejected else "ACCEPTED(严重！)"))
        if not rejected:
            ok = False
    if not ok:
        print(out2[:4000])

    print(f"\nRESULT: {'ALL GREEN' if ok else 'FAILED'}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
