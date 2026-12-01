# Lean 4 Structural Library & Witness Proofs

All 9 `.lean` files in this directory are self-contained Lean 4 modules verified without `sorry`, `native_decide`, or custom axioms. Every main theorem depends solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Pinned Environment

- **Lean toolchain:** `leanprover/lean4:v4.33.1`
- **Upstream library:** [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (providing `FormalConjectures.Wikipedia.Hadamard` and its pinned Mathlib version)

## How to Verify Locally

Inside a built checkout of `google-deepmind/formal-conjectures` at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`:

```bash
for f in lean/*.lean; do
  lake env lean "$f"
done
```

## Module Index & Verified Main Theorems

1. **`WilliamsonTypeAbelian.lean`** (874 lines)
   - `NeonHad.wt_of_abelian_nearWilliamson` — General abelian Near-Williamson $\mathrm{NW}(G) \to \mathrm{WT}(|G|)$
   - `NeonHad.wt_of_abelian_bordered` — General 1-bordered abelian $\mathrm{WT}(|G|+1)$
   - `NeonHad.wt_of_abelian_bordered_3twist` — Diagonal order-3 automorphism twist $\mathrm{WT}(|G|+1)$
   - `NeonHad.wt_of_nonabelian_bordered_LR` — Non-abelian left/right regular representation bordered $\mathrm{WT}(|G|+1)$
   - `NeonHad.hadamard_of_wt` — General $\mathrm{WT}(w) \to H(4w)$
   - `NeonHad.wt77_exists`, `NeonHad.hadamard_308_exists` — Kernel-verified $\mathrm{WT}(77)$ & $H(308)$

2. **`WT151.lean`** (452 lines)
   - `NeonHad.wt151_exists`, `NeonHad.hadamard_604_exists` — Kernel-verified $\mathrm{WT}(151)$ & $H(604)$

3. **`WT247.lean`** (502 lines)
   - `NeonHad.wt247_exists`, `NeonHad.hadamard_988_exists` — Kernel-verified $\mathrm{WT}(247)$ & $H(988)$

4. **`WilliamsonTypeObstructions.lean`** (739 lines)
   - `NeonHad.exists_sq_add_three_mul_sq_of_cyclic_bordered_3twist` — Cyclic 3-twist spectral 4-squares reduction $w = x^2 + 3y^2$
   - `NeonHad.no_cyclic_bordered_3twist_of_mod_three_eq_two`, `no_cyclic_bordered_3twist_of_mod_nine_eq_six`
   - `NeonHad.no_cyclic_bordered_3twist_wt71`, `no_cyclic_bordered_3twist_wt77`, `no_cyclic_bordered_3twist_wt105`
   - `NeonHad.z2_compression_paf_equiv` — Exact $\mathbb{Z}_2$ quotient compression equivalence
   - `NeonHad.no_invariant_nw_of_free_odd_action_bound`, `NeonHad.no_subgroup_nw_zmod_prime` — Free odd-action 4-squares obstruction & safe-prime corollary

5. **`WilliamsonTypeMultipliers.lean`** (1233 lines)
   - `NeonHad.wt_double_of_sym_comm_wt` — Turyn doubling $\mathrm{WT}(w) \to \mathrm{WT}(2w)$
   - `NeonHad.bh4_of_sym_comm_wt` — Quaternary Butson Hadamard lift $\mathrm{WT}(w) \to \mathrm{BH}(4, 2w)$
   - `NeonHad.hadamard_of_bh4`, `NeonHad.bh4_kronecker`, `NeonHad.hadamard_eight_mul_of_wt` — $\mathrm{WT}(u) \times \mathrm{WT}(v) \to H(8uv)$
   - `NeonHad.hadamard_order_dvd_four` — Classical divisibility $H(n) \Rightarrow 4 \mid n$ ($n > 2$)
   - `NeonHad.no_two_var_wt_mult_of_odd` — No 2-variable odd linear `WT` multiplier
   - `NeonHad.paf_sym_mod_two`, `NeonHad.sym_wt_and_sum_mod_two`, `NeonHad.sym_wt_sub_sum_mod_four_of_zero` — Symmetric PAF Parity Law
   - `NeonHad.sym_abelian_wt_mult_mod_four_eq_one` — Universal $m \equiv 1 \pmod 4$ symmetric abelian linear `WT` multiplier obstruction
   - `NeonHad.no_sym_abelian_wt_mult_five` — Complete impossibility of $m = 5$ symmetric abelian linear `WT` multipliers

6. **`WilliamsonTypeStructure.lean`** (1672 lines)
   - `NeonHad.wt_of_abelian_asymmetric_propus`, `NeonHad.bh4_of_abelian_asymmetric_propus`, `NeonHad.hadamard_of_abelian_asymmetric_propus`
   - `NeonHad.wt_of_bordered_asymmetric_propus`
   - `NeonHad.no_sym_abelian_tmatrix_of_odd` — No odd symmetric abelian $T$-matrix
   - `NeonHad.no_sym_comm_wt_mult_three` — Non-circulant $3 \times 3$ Diagonal Pigeonhole obstruction ($m = 3$ linear `WT` multiplier impossible)
   - `NeonHad.sym_row_sum_bound_of_odd_quotient`, `NeonHad.no_invariant_nw_of_odd_quotient_bound`, `NeonHad.no_invariant_apropus_of_odd_quotient_bound` — $3\times$-sharpened odd-quotient bounds

7. **`BorderedSpectralObstruction.lean`** (553 lines)
   - Alternating-character 4-squares theorem and fixed-set odd-quotient spectral obstruction for 1-bordered `APropus` (analytically killing 89 cyclic spaces across 54 open CP-2025 orders)

8. **`BorderedGoethalsSeidel.lean`** (628 lines)
   - Completely asymmetric 1-bordered Goethals–Seidel (`1B-AGS`) construction over arbitrary finite abelian groups, plus 2-twist and 3-twist reductions to $H(4(|G|+1))$

9. **`Mod16BorderedObstruction.lean`** (684 lines)
   - `NeonHad.paf_sub_card_mod_four`, `NeonHad.sym_paf_two_mul_mod_eight`
   - `NeonHad.alt_char_sum_mod_sixteen_of_bordered_apropus` — Universal Mod-16 Alternating-Character Coupling Law ($16 \mid \hat{a}(\chi) + \hat{b}(\chi) + 2$ on $\mathbb{Z}/8k\mathbb{Z}$)
   - `NeonHad.no_bordered_apropus_zmod_16` — Pure conceptual zero-search refutation of 1-bordered `APropus(17)` on $\mathbb{Z}/16\mathbb{Z}$
