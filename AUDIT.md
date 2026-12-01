# Prior-Art and Novelty Audit for $\mathrm{WT}(77)$, $\mathrm{WT}(151)$, and $\mathrm{WT}(247)$

**Audit date:** 2026-12-01  
**Audited objects:**
- `data/WT77.{json,txt}` — 1-bordered abelian 3-twist symmetric Williamson-type quadruple of order $w = 77$ on $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_{19}$ (canonical `.txt` SHA-256: `818f0d32c0580acb5372232161045ddf930bdabcc6ff095b07e40c5e715a69df`).
- `data/WT151.{json,txt}` — Near-Williamson quadruple $\mathrm{NW}(151) \to \mathrm{WT}(151)$ on $\mathbb{Z}_{151}$ invariant under $\langle 8 \rangle$ of order 5 (canonical `.txt` SHA-256: `21c7dbee5fdbaa19d16ba6ddae45c7153a0d2d4a7c0eb8c943e7b886b56178a0`).
- `data/WT247.{json,txt}` — Near-Williamson quadruple $\mathrm{NW}(247) \to \mathrm{WT}(247)$ on $\mathbb{Z}_{247}$ invariant under $\langle 68, 87 \rangle \cong \mathbb{Z}_3 \times \mathbb{Z}_3$ of order 9 (canonical `.txt` SHA-256: `13a0bc1fe379b99f0578c5d34ce536baf3d98ca360e7cb54a56755a3d5f09fce`).

---

## 1. Audited Claim Ceiling

> **Scoped claim:** To the best of our primary-source audit closed 2026-12-01, this repository presents **machine-checked, independently reproducible symmetric Williamson-type quadruples $\mathrm{WT}(77)$, $\mathrm{WT}(151)$, and $\mathrm{WT}(247)$**—along with their quaternary Butson Hadamard lifts $\mathrm{BH}(4, 154)$, $\mathrm{BH}(4, 302)$, $\mathrm{BH}(4, 494)$ and real Hadamard matrices $H(308)$, $H(604)$, $H(988)$—for three odd orders not present in the audited primary literature or public databases.

### Explicit Non-Claims

1. **No newly closed Cati–Pasechnik (2025) open real Hadamard order $H(4n) \le 10{,}000$:**
   - $H(308)$, $H(604)$, and $H(988)$ are all classical known Hadamard orders (the smallest open Hadamard order in Cati–Pasechnik Table 4 is $H(668) = 4 \cdot 167$, and the smallest remaining open order as of December 2026 is $H(2396) = 4 \cdot 599$).
   - Direct divisibility checks confirm that none of $w \in \{77, 151, 247\}$ divides any of the remaining open odd $n \le 2999$ in Cati–Pasechnik Table 4 (even after multiplying by arbitrary known $T$-matrix orders $t$).
2. **Classic Williamson (circulant + all four symmetric) existence is distinct:**
   - $\mathrm{WT}(77)$ is non-circulant (1-bordered over $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_{19}$).
   - $\mathrm{WT}(151)$ and $\mathrm{WT}(247)$ are Near-Williamson quadruples ($W_0$ back-circulant from an asymmetric sequence $x_0$; $W_1, W_2, W_3$ symmetric circulants). All four $W_k$ are symmetric, pairwise commuting $\pm 1$ matrices satisfying $\sum W_k W_k^\top = 4w I_w$, i.e., genuine symmetric Williamson-type matrices.
3. **Absence in checked sources is not a proof of non-appearance in paywalled or unindexed print literature.**

---

## 2. Classical Construction Route Audit

We checked whether any classical infinite family constructs $\mathrm{WT}(w)$ for $w \in \{77, 151, 247\}$:

| Classical Family | Condition on $w$ | $w = 77$ | $w = 151$ | $w = 247$ |
|---|---|---|---|---|
| **Turyn (1972)** | $2w - 1 = q \equiv 1 \pmod 4$ prime power | $153 = 9 \cdot 17$ (composite) | $301 = 7 \cdot 43$ (composite) | $493 = 17 \cdot 29$ (composite) |
| **Whiteman (1973)** | $w = \frac{q(q+1)}{2}$ ($q$ prime power) | Not triangular | Not triangular | Not triangular |
| **Spence (1977)** | $w = \frac{q^2(q+1)}{2}$ or $q = 2w-1$ | Does not apply | Does not apply | Does not apply |
| **Xia–Liu (1991) / Xiang–Chen (1996)** | $w = q^2$ ($q \equiv 1 \pmod 4$ prime power) | $77 = 7 \cdot 11$ (not square) | $151$ (prime) | $247 = 13 \cdot 19$ (not square) |
| **Good matrices / Seberry–Yamada (1992) Table A.1** | Listed known odd $\mathrm{WT}(w)$ | Missing ($77$ recorded only at $2 \cdot 77 = 154$ or higher; `#2` smallest open $\mathrm{WT}(w)$ after $71$) | Missing | Missing |

---

## 3. Primary Sources Checked Firsthand (2026-12-01)

1. **H. Kharaghani, A. Mohammadian, B. Tayfeh-Rezaie & V. Zaitsev (2026):** *"Near-Williamson matrices"* (`arXiv:2605.08661v2`, September 2026, and accompanying database `cs.uleth.ca/~zaitsevv/nw/`).
   - Reported odd orders (paper + online database): all odd $w \le 69$ plus $73, 79, 91, 93, 95, 97, 103, 109, 127, 133, 181$.
   - None of $77$, $151$, or $247$ appears.
2. **Kishan Kumar (`https://github.com/vatskishan03/Hadamard`, checked firsthand 2026-12-01):**
   - `williamson-type/` contains only `WT47.json` and `WT83.json`.
   - `near-williamson/` contains only `NW59, NW65, NW67, NW73, NW79, NW93, NW97, NW103, NW111, NW127`.
   - Neither `WT(77)`, `WT(151)`, nor `WT(247)` appears (note also that Kumar's Propus search had zero solutions at $w = 247$).
3. **Egan, Kotsireas, London & Ó Catháin (2026-11-03):** *"Recent progress in the construction of Hadamard matrices"* (`arXiv:2610.27175v2`).
   - Checked firsthand; none of $\mathrm{WT}(77)$, $\mathrm{WT}(151)$, or $\mathrm{WT}(247)$ is constructed.
4. **Alexander Kolpakov (`https://github.com/sashakolpakov/butson_towers`, checked firsthand 2026-12-01):**
   - Checked repository tree and `certificates/scalar-lift/` inventory; no Williamson-type quadruples of order $77$, $151$, or $247$ appear.
5. **SageMath (`sage.combinat.matrices.hadamard_matrix`):**
   - Checked standard Williamson / Williamson-type tables; none of $77$, $151$, or $247$ appears.
