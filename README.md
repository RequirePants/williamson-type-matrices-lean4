# Williamson-Type Matrices of Orders 77, 151, and 247 & Lean 4 Structural Library

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Exact integer witnesses, standalone zero-dependency verification (`verify.py`), quaternary Butson Hadamard lifts $\mathrm{BH}(4, 2w)$, real Hadamard matrices $H(4w)$, and a **9-module, kernel-verified Lean 4 structural theory library** for symmetric Williamson-type matrices $\mathrm{WT}(w)$ and bordered Goethals–Seidel constructions.

> **Scope note:** This repository presents three newly verified symmetric Williamson-type quadruples—$\mathrm{WT}(77)$, $\mathrm{WT}(151)$, and $\mathrm{WT}(247)$—together with their $\mathrm{BH}(4, 2w)$ and $H(4w)$ lifts and a formal Lean 4 structural library (zero `sorry`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only). It does **not** claim to settle any currently open Cati–Pasechnik (2025) real Hadamard order $H(4n) \le 10{,}000$; see [`AUDIT.md`](AUDIT.md) for the dated primary-source novelty audit.

---

## 1. Summary of Verified Williamson-Type Witnesses

Four $\pm 1$ matrices $W_0, W_1, W_2, W_3 \in \{\pm 1\}^{w \times w}$ form a **symmetric Williamson-type quadruple** $\mathrm{WT}(w)$ if each $W_k = W_k^\top$, they commute pairwise ($W_i W_j^\top = W_j W_i^\top$), and

$$W_0 W_0^\top + W_1 W_1^\top + W_2 W_2^\top + W_3 W_3^\top = 4w\,I_w.$$

Every symmetric commuting $\mathrm{WT}(w)$ yields:
- a **quaternary Butson Hadamard matrix** $\mathrm{BH}(4, 2w)$ over $\{\pm 1, \pm i\}$ via $X = \tfrac{1}{2}((W_0 + W_1) + i(W_0 - W_1))$, $Y = \tfrac{1}{2}((W_2 + W_3) + i(W_2 - W_3))$, $B = \begin{pmatrix} X & Y \\ -Y^* & X^* \end{pmatrix}$ (`NeonHad.bh4_of_sym_comm_wt`),
- a **real Hadamard matrix** $H(4w)$ via the Williamson array (`NeonHad.hadamard_of_wt`),
- **Cooper–Wallis products** $H(4tw)$ for every periodic $T$-matrix order $t$ (see companion repos [`periodic-t-matrices-211`](https://github.com/RequirePants/periodic-t-matrices-211) and [`periodic-t-matrices-139-307-313-331-421`](https://github.com/RequirePants/periodic-t-matrices-139-307-313-331-421)), and
- **Turyn / $\mathrm{BH}(4)$ products** $H(8uv)$ for any pair $\mathrm{WT}(u), \mathrm{WT}(v)$ (`NeonHad.hadamard_eight_mul_of_wt`).

| Order $w$ | Construction | Ambient Group & Symmetry | Row Sums | Lifts | Lean 4 Kernel Theorems | Canonical `.txt` SHA-256 |
|---:|---|---|---|---|---|---|
| **77** ($7 \cdot 11$) | 1-bordered abelian 3-twist | $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_{19}$, $\tau(a,b,x)=(b,a+b,7x)$ (order 3) | Core $(2,0,0,0)$; Full $(3,-1,-1,-1)$ | $\mathrm{BH}(4,154)$, $H(308)$ | `NeonHad.wt77_exists`, `NeonHad.hadamard_308_exists` | `818f0d32c0580acb5372232161045ddf930bdabcc6ff095b07e40c5e715a69df` |
| **151** (prime) | Near-Williamson $\mathrm{NW}(151)$ | $\mathbb{Z}_{151}$, $H = \langle 8 \rangle$ (order 5); $x_1, x_2, x_3$ symmetric | $(-19, 9, 9, -9)$ | $\mathrm{BH}(4,302)$, $H(604)$ | `NeonHad.wt151_exists`, `NeonHad.hadamard_604_exists` | `21c7dbee5fdbaa19d16ba6ddae45c7153a0d2d4a7c0eb8c943e7b886b56178a0` |
| **247** ($13 \cdot 19$) | Near-Williamson $\mathrm{NW}(247)$ | $\mathbb{Z}_{247}$, $H = \langle 68, 87 \rangle \cong \mathbb{Z}_3 \times \mathbb{Z}_3$ (order 9); $x_1, x_2, x_3$ symmetric | $(-17, 7, -19, 17)$ | $\mathrm{BH}(4,494)$, $H(988)$ | `NeonHad.wt247_exists`, `NeonHad.hadamard_988_exists` | `13a0bc1fe379b99f0578c5d34ce536baf3d98ca360e7cb54a56755a3d5f09fce` |

### Notable Structural Highlights

- **$\mathrm{WT}(77)$:** Closes the **second smallest previously open odd $\mathrm{WT}(w)$ order** (after $w = 71$), using a non-cyclic 1-bordered diagonal order-3 Singer-twist over $\mathbb{Z}_2 \times \mathbb{Z}_2 \times \mathbb{Z}_{19}$—demonstrating why cyclic 3-twist fails at $w = 77$ (`NeonHad.no_cyclic_bordered_3twist_wt77`, since $77 \equiv 2 \pmod 3$) while the non-cyclic $\mathbb{Z}_2^2 \times \mathbb{Z}_{19}$ Singer-twist succeeds.
- **$\mathrm{WT}(151)$:** Prime-order Near-Williamson quadruple on $\mathbb{Z}_{151}$ invariant under the order-5 subgroup $\langle 8 \rangle$.
- **$\mathrm{WT}(247)$:** Composite-order Near-Williamson quadruple on $\mathbb{Z}_{247}$ using a **2-generator non-cyclic multiplier subgroup** $H = \langle 68, 87 \rangle \cong \mathbb{Z}_3 \times \mathbb{Z}_3$ of order $9$ (whereas cyclic Propus searches on $247$ returned zero solutions).

---

## 2. Quick-Start Verification

### Exact Integer Python Verifier (Zero External Dependencies)

Requires only Python 3.10+ (standard library only):

```bash
python verify.py
```

`verify.py` performs full exact-integer checks for all three orders (`77`, `151`, `247`):
1. Parses both `data/WT<w>.json` and `data/WT<w>.txt`, verifies exact sequence equality and LF canonical SHA-256 hashes.
2. Verifies all group symmetries, multiplier/twist invariances, and exact integer periodic autocorrelations.
3. Explicitly constructs all four $w \times w$ matrices $W_0, W_1, W_2, W_3$ and checks $W_k \in \{\pm 1\}^{w \times w}$, $W_k = W_k^\top$, all $6$ pairwise commutativity equations $W_i W_j^\top = W_j W_i^\top$, and $\sum_{k=0}^3 W_k W_k^\top = 4w I_w$.
4. Explicitly constructs and verifies the quaternary Butson Hadamard matrices $\mathrm{BH}(4, 154)$, $\mathrm{BH}(4, 302)$, $\mathrm{BH}(4, 494)$ over $\mathbb{Z}[i]$ ($B B^* = 2w I_{2w}$).
5. Verifies exact integer orthogonality of $H(308)$, $H(604)$, and $H(988)$.
6. Executes built-in **negative controls** (flipping a single entry in each witness and asserting exact rejection).

### Lean 4 Kernel Verification

All 9 modules under [`lean/`](lean/) are self-contained Lean 4 files verified against `leanprover/lean4:v4.33.1` and `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Every theorem depends exclusively on the standard Lean axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`, zero `native_decide`, zero custom axioms). See [`lean/README.md`](lean/README.md) for full build instructions and theorem listings.

---

## 3. Lean 4 Structural Library Overview (`lean/`)

| Module | Lines | Key Machine-Checked Theorems |
|---|---:|---|
| [`WilliamsonTypeAbelian.lean`](lean/WilliamsonTypeAbelian.lean) | 874 | General abelian Near-Williamson (`wt_of_abelian_nearWilliamson`), 1-bordered `WT` (`wt_of_abelian_bordered`), 3-twist bordered `WT` (`wt_of_abelian_bordered_3twist`), non-abelian `L`/`R` bordered `WT` (`wt_of_nonabelian_bordered_LR`), `WT → H(4w)` (`hadamard_of_wt`), plus kernel-checked **`wt77_exists`** & **`hadamard_308_exists`** |
| [`WT151.lean`](lean/WT151.lean) | 452 | Kernel-checked **`wt151_exists`** & **`hadamard_604_exists`** |
| [`WT247.lean`](lean/WT247.lean) | 502 | Kernel-checked **`wt247_exists`** & **`hadamard_988_exists`** |
| [`WilliamsonTypeObstructions.lean`](lean/WilliamsonTypeObstructions.lean) | 739 | Cyclic 3-twist $x^2 + 3y^2$ spectral obstruction (`exists_sq_add_three_mul_sq_of_cyclic_bordered_3twist`), mod-3 / mod-9 impossibility (`no_cyclic_bordered_3twist_wt71`, `_wt77`, `_wt105`), $\mathbb{Z}_2$ compression PAF equivalence, free odd-action 4-squares obstruction & safe-prime corollary (`no_subgroup_nw_zmod_prime`) |
| [`WilliamsonTypeMultipliers.lean`](lean/WilliamsonTypeMultipliers.lean) | 1233 | Turyn doubling (`wt_double_of_sym_comm_wt`), **`WT(w) → BH(4, 2w)`** (`bh4_of_sym_comm_wt`), **`WT(u) × WT(v) → H(8uv)`** (`hadamard_eight_mul_of_wt`), `H(n) ⇒ 4 ∣ n`, no 2-variable odd multiplier, Symmetric PAF Parity Law, universal **`m ≡ 1 (mod 4)`** symmetric abelian linear `WT` multiplier obstruction, and **`no_sym_abelian_wt_mult_five`** |
| [`WilliamsonTypeStructure.lean`](lean/WilliamsonTypeStructure.lean) | 1672 | Unbordered & 1-bordered Asymmetric-Propus (`APropus → SymCommWT → BH(4, 2w) → H(4w)`), no odd symmetric abelian $T$-matrix (`no_sym_abelian_tmatrix_of_odd`), **non-circulant $3 \times 3$ Diagonal Pigeonhole obstruction** (`no_sym_comm_wt_mult_three`), and $3\times$-sharpened odd-quotient bounds (`no_invariant_nw_of_odd_quotient_bound`, `no_invariant_apropus_of_odd_quotient_bound`) |
| [`BorderedSpectralObstruction.lean`](lean/BorderedSpectralObstruction.lean) | 553 | Alternating-character 4-squares identity and fixed-set odd-quotient spectral obstruction for 1-bordered `APropus` (analytically eliminating $89$ cyclic spaces across $54$ open CP-2025 orders) |
| [`BorderedGoethalsSeidel.lean`](lean/BorderedGoethalsSeidel.lean) | 628 | Completely asymmetric 1-bordered Goethals–Seidel (`1B-AGS`) over arbitrary finite abelian groups + 2-twist & 3-twist reductions to $H(4(|G|+1))$ |
| [`Mod16BorderedObstruction.lean`](lean/Mod16BorderedObstruction.lean) | 684 | Binary PAF mod-4 law, symmetric double-shift mod-8 law, **Universal Mod-16 Alternating-Character Coupling Law** ($16 \mid \hat{a}(\chi) + \hat{b}(\chi) + 2$ on $\mathbb{Z}/8k\mathbb{Z}$), and pure conceptual zero-search refutation of 1-bordered `APropus(17)` on $\mathbb{Z}/16\mathbb{Z}$ (`no_bordered_apropus_zmod_16`) |

---

## 4. Repository Layout

```text
.
├── README.md
├── AUDIT.md                                 # Dated 2026-12-01 prior-art and novelty audit
├── DISCLOSURE.md                            # Human + AI authorship disclosure
├── CITATION.cff                             # Citation metadata
├── LICENSE                                  # MIT License
├── verify.py                                # Standalone zero-dependency exact-integer verifier
├── data/
│   ├── WT77.json / WT77.txt                 # Order 77 (1-bordered 3-twist on Z_2 x Z_2 x Z_19)
│   ├── WT151.json / WT151.txt               # Order 151 (Near-Williamson on Z_151, H=<8>)
│   └── WT247.json / WT247.txt               # Order 247 (Near-Williamson on Z_247, H=<68,87>)
└── lean/
    ├── README.md                            # Pinned toolchain, theorem catalog, build commands
    ├── WilliamsonTypeAbelian.lean
    ├── WT151.lean
    ├── WT247.lean
    ├── WilliamsonTypeObstructions.lean
    ├── WilliamsonTypeMultipliers.lean
    ├── WilliamsonTypeStructure.lean
    ├── BorderedSpectralObstruction.lean
    ├── BorderedGoethalsSeidel.lean
    └── Mod16BorderedObstruction.lean
```

---

## 5. Companion Repositories

- [`RequirePants/periodic-t-matrices-211`](https://github.com/RequirePants/periodic-t-matrices-211) — Periodic $T$-matrices of prime order $211$ (exact witness, certificates, and Lean 4 verification).
- [`RequirePants/periodic-t-matrices-139-307-313-331-421`](https://github.com/RequirePants/periodic-t-matrices-139-307-313-331-421) — Periodic $T$-matrices of prime orders $139, 307, 313, 331,$ and $421$ (exact witnesses, certificates, and Lean 4 verification).
