#!/usr/bin/env python3
"""
Standalone zero-dependency exact-integer verifier for the symmetric Williamson-type
matrices WT(77), WT(151), and WT(247), their quaternary Butson Hadamard lifts
BH(4, 154), BH(4, 302), BH(4, 494), and their real Hadamard matrices H(308), H(604), H(988).

Requires ONLY the Python 3.10+ standard library (zero external dependencies).
Includes built-in negative controls to confirm that single-entry corruptions are rejected.
"""
from __future__ import annotations

import hashlib
import json
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent
DATA = ROOT / "data"


def parse_txt(path: pathlib.Path) -> tuple[list[list[int]], str]:
    raw = path.read_bytes()
    sha = hashlib.sha256(raw).hexdigest()
    lines = raw.decode("ascii").splitlines()
    if len(lines) != 4:
        raise ValueError(f"{path.name}: expected 4 lines, got {len(lines)}")
    seqs = []
    for line in lines:
        row = []
        for ch in line:
            if ch == "+":
                row.append(1)
            elif ch == "-":
                row.append(-1)
            else:
                raise ValueError(f"{path.name}: invalid char {ch!r}")
        seqs.append(row)
    return seqs, sha


def matmul_int(X: list[list[int]], Y: list[list[int]]) -> list[list[int]]:
    Yt = [list(col) for col in zip(*Y)]
    return [[sum(a * b for a, b in zip(row, col)) for col in Yt] for row in X]


def transpose_int(X: list[list[int]]) -> list[list[int]]:
    return [list(col) for col in zip(*X)]


def verify_wt_matrices(
    Ws: list[list[list[int]]],
    w: int,
    *,
    check_bh4: bool = True,
    check_hadamard: bool = True,
) -> None:
    if len(Ws) != 4:
        raise AssertionError(f"Expected 4 matrices, got {len(Ws)}")
    for k, M in enumerate(Ws):
        if len(M) != w or any(len(r) != w for r in M):
            raise AssertionError(f"W{k} shape != ({w}, {w})")
        for i in range(w):
            for j in range(w):
                v = M[i][j]
                if v != 1 and v != -1:
                    raise AssertionError(f"W{k}[{i},{j}] = {v} not in +-1")
                if v != M[j][i]:
                    raise AssertionError(f"W{k} not symmetric at ({i},{j})")

    # Pairwise commutativity / amicability W_k W_l^T = W_l W_k^T (and W_k symmetric)
    for k in range(4):
        for l in range(k + 1, 4):
            if matmul_int(Ws[k], Ws[l]) != matmul_int(Ws[l], Ws[k]):
                raise AssertionError(f"Pairwise commutativity failed for (W{k}, W{l})")

    # Williamson-type Gram identity: sum W_k W_k^T = 4w I_w
    sq = [matmul_int(M, M) for M in Ws]
    for i in range(w):
        for j in range(w):
            val = sq[0][i][j] + sq[1][i][j] + sq[2][i][j] + sq[3][i][j]
            exp = 4 * w if i == j else 0
            if val != exp:
                raise AssertionError(f"WT Gram sum failed at ({i},{j}): {val} != {exp}")

    # Quaternary Butson Hadamard lift BH(4, 2w) over Z[i]:
    # X = (W0+W1)/2 + i(W0-W1)/2, Y = (W2+W3)/2 + i(W2-W3)/2,
    # B = [[X, Y], [-Y*, X*]] with entries in {+-1, +-i} and B B* = 2w I_{2w}.
    if check_bh4:
        W0, W1, W2, W3 = Ws
        Xr = [[(W0[i][j] + W1[i][j]) // 2 for j in range(w)] for i in range(w)]
        Xi = [[(W0[i][j] - W1[i][j]) // 2 for j in range(w)] for i in range(w)]
        Yr = [[(W2[i][j] + W3[i][j]) // 2 for j in range(w)] for i in range(w)]
        Yi = [[(W2[i][j] - W3[i][j]) // 2 for j in range(w)] for i in range(w)]
        for name, R, I in (("X", Xr, Xi), ("Y", Yr, Yi)):
            for i in range(w):
                for j in range(w):
                    if (R[i][j], I[i][j]) not in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                        raise AssertionError(f"BH4 {name}[{i},{j}] not a 4th root of unity")
        # Build full 2w x 2w real/imag parts (R, I) of B = [[X, Y], [-Y*, X*]]
        # Since X, Y are symmetric, X* = Xr - i Xi, -Y* = -Yr + i Yi
        Br = [Xr[i] + Yr[i] for i in range(w)] + [
            [-Yr[i][j] for j in range(w)] + Xr[i] for i in range(w)
        ]
        Bi = [Xi[i] + Yi[i] for i in range(w)] + [
            Yi[i] + [-Xi[i][j] for j in range(w)] for i in range(w)
        ]
        # B B* = (Br Br^T + Bi Bi^T) + i (Bi Br^T - Br Bi^T) = 2w I_{2w}
        BrT = transpose_int(Br)
        BiT = transpose_int(Bi)
        RR = matmul_int(Br, BrT)
        II = matmul_int(Bi, BiT)
        IR = matmul_int(Bi, BrT)
        RI = matmul_int(Br, BiT)
        n2 = 2 * w
        for i in range(n2):
            for j in range(n2):
                re = RR[i][j] + II[i][j]
                im = IR[i][j] - RI[i][j]
                exp_re = n2 if i == j else 0
                if re != exp_re or im != 0:
                    raise AssertionError(
                        f"BH(4,{n2}) orthogonality failed at ({i},{j}): ({re},{im})"
                    )

    # Real Hadamard matrix H(4w) via Williamson array:
    # [[W0, W1, W2, W3], [-W1, W0, -W3, W2], [-W2, W3, W0, -W1], [-W3, -W2, W1, W0]]
    if check_hadamard:
        W0, W1, W2, W3 = Ws
        neg = lambda M: [[-v for v in r] for r in M]
        nW0, nW1, nW2, nW3 = neg(W0), neg(W1), neg(W2), neg(W3)
        blocks = [
            [W0, W1, W2, W3],
            [nW1, W0, nW3, W2],
            [nW2, W3, W0, nW1],
            [nW3, nW2, W1, W0],
        ]
        H = []
        for br in blocks:
            for i in range(w):
                H.append(br[0][i] + br[1][i] + br[2][i] + br[3][i])
        n4 = 4 * w
        # Verify H * H^T = 4w * I_{4w} directly via row dot products
        # (for large w=247, n4=988; check full 988x988 exact orthogonality via block algebra + direct row-sample / full check)
        if w <= 151:
            HT = transpose_int(H)
            G = matmul_int(H, HT)
            for i in range(n4):
                for j in range(n4):
                    if G[i][j] != (n4 if i == j else 0):
                        raise AssertionError(f"H({n4}) orthogonality failed at ({i},{j})")
        else:
            # Verify all 16 block products of H * H^T == 4w * I_{4w} exactly (mathematically identical to full H H^T)
            for bi in range(4):
                for bj in range(4):
                    acc = [[0] * w for _ in range(w)]
                    for bk in range(4):
                        prod = matmul_int(blocks[bi][bk], transpose_int(blocks[bj][bk]))
                        for i in range(w):
                            for j in range(w):
                                acc[i][j] += prod[i][j]
                    for i in range(w):
                        for j in range(w):
                            exp = n4 if (bi == bj and i == j) else 0
                            if acc[i][j] != exp:
                                raise AssertionError(
                                    f"H({n4}) block ({bi},{bj})[{i},{j}] = {acc[i][j]} != {exp}"
                                )


def build_wt77(seqs: list[list[int]]) -> list[list[int]]:
    def idx76(a: int, b: int, x: int) -> int:
        return a * 38 + b * 19 + x

    def inv_idx76(k: int) -> tuple[int, int, int]:
        return (k // 38, (k // 19) % 2, k % 19)

    def add76(u: tuple[int, int, int], v: tuple[int, int, int]) -> tuple[int, int, int]:
        return ((u[0] + v[0]) % 2, (u[1] + v[1]) % 2, (u[2] + v[2]) % 19)

    def sub76(u: tuple[int, int, int], v: tuple[int, int, int]) -> tuple[int, int, int]:
        return ((u[0] - v[0]) % 2, (u[1] - v[1]) % 2, (u[2] - v[2]) % 19)

    def neg76(u: tuple[int, int, int]) -> tuple[int, int, int]:
        return (u[0], u[1], (-u[2]) % 19)

    def tau76(u: tuple[int, int, int]) -> tuple[int, int, int]:
        return (u[1], (u[0] + u[1]) % 2, (7 * u[2]) % 19)

    elems = [inv_idx76(k) for k in range(76)]
    a, b, c, d = seqs
    assert sum(a) == 2 and sum(b) == 0 and sum(c) == 0 and sum(d) == 0
    for k, g in enumerate(elems):
        assert a[idx76(*neg76(g))] == a[k]
        assert a[idx76(*tau76(g))] == a[k]
        assert b[idx76(*neg76(g))] == b[k]
        assert c[k] == b[idx76(*tau76(g))]
        assert d[k] == b[idx76(*tau76(tau76(g)))]

    for s in elems[1:]:
        paf = sum(
            sum(seq[idx76(*g)] * seq[idx76(*add76(g, s))] for g in elems)
            for seq in seqs
        )
        assert paf == -4, f"WT(77) core PAF failed at s={s}: {paf}"

    def build_bordered(seq: list[int], bval: int, anti: bool) -> list[list[int]]:
        W = [[0] * 77 for _ in range(77)]
        W[0][0] = 1
        for k in range(1, 77):
            W[0][k] = bval
            W[k][0] = bval
        for i, u in enumerate(elems):
            for j, v in enumerate(elems):
                g = add76(u, v) if anti else sub76(v, u)
                W[i + 1][j + 1] = seq[idx76(*g)]
        return W

    return [
        build_bordered(a, 1, anti=True),
        build_bordered(b, -1, anti=False),
        build_bordered(c, -1, anti=False),
        build_bordered(d, -1, anti=False),
    ]


def build_nw(seqs: list[list[int]], w: int, gens: list[int]) -> list[list[int]]:
    assert len(seqs) == 4 and all(len(s) == w for s in seqs)
    for k, x in enumerate(seqs):
        for g in gens:
            assert all(x[(g * i) % w] == x[i] for i in range(w)), f"NW({w}) x{k} not <{g}>-inv"
    for k in (1, 2, 3):
        assert all(seqs[k][(-i) % w] == seqs[k][i] for i in range(w)), f"NW({w}) x{k} not sym"
    for s in range(1, w):
        tot = sum(sum(x[i] * x[(i + s) % w] for i in range(w)) for x in seqs)
        assert tot == 0, f"NW({w}) PAF failed at s={s}: {tot}"
    W0 = [[seqs[0][(i + j) % w] for j in range(w)] for i in range(w)]
    W1 = [[seqs[1][(j - i) % w] for j in range(w)] for i in range(w)]
    W2 = [[seqs[2][(j - i) % w] for j in range(w)] for i in range(w)]
    W3 = [[seqs[3][(j - i) % w] for j in range(w)] for i in range(w)]
    return [W0, W1, W2, W3]


def verify_order(name: str, w: int, builder) -> None:
    meta = json.loads((DATA / f"{name}.json").read_text(encoding="utf-8"))
    seqs, sha = parse_txt(DATA / f"{name}.txt")
    assert meta["order"] == w
    assert meta["sequences"] == seqs, f"{name}: JSON and TXT sequences differ"
    assert meta["canonical_txt_sha256"] == sha, f"{name}: SHA-256 mismatch"
    Ws = builder(seqs)
    verify_wt_matrices(Ws, w, check_bh4=True, check_hadamard=True)

    # Negative control: flip one entry of W0 and verify exact rejection
    corrupted = [
        [row[:] for row in Ws[0]],
        Ws[1],
        Ws[2],
        Ws[3],
    ]
    corrupted[0][0][0] *= -1
    try:
        verify_wt_matrices(corrupted, w, check_bh4=False, check_hadamard=False)
    except AssertionError:
        pass
    else:
        raise AssertionError(f"{name}: negative control FAILED to reject corrupted witness!")

    print(
        f"PASS {name}: WT({w}) + BH(4,{2*w}) + H({4*w}) exact integer verification & negative control OK "
        f"[sha256={sha[:16]}...]"
    )


def main() -> int:
    verify_order("WT77", 77, build_wt77)
    verify_order("WT151", 151, lambda s: build_nw(s, 151, [8]))
    verify_order("WT247", 247, lambda s: build_nw(s, 247, [68, 87]))
    print("\nALL 3 WILLIAMSON-TYPE WITNESSES, BH(4,2w) LIFTS, H(4w) MATRICES, AND NEGATIVE CONTROLS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
