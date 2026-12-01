import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Universal Mod-16 Alternating-Character Coupling Law & Conceptual Refutation of 1-Bordered `APropus(17)`

This self-contained Lean 4 module (zero `sorry`, zero `native_decide`, standard axioms only)
resolves the Round 14 mystery of why cyclic 1-bordered Asymmetric Propus (`a, b` symmetric,
`c` arbitrary) succeeds on `w = 5, 7, 9, 11, 13, 15, 19, 21, 25, 27, 31, 35` yet has
exhaustively `0` solutions at `w = 17` (`ZMod 16`) — whereas completely asymmetric `1B-AGS(17)`
has `12,102` solutions:

1. **Universal Binary PAF Mod-4 Identity** (`paf_sub_card_mod_four`):
   On ANY finite abelian group `G` and ANY `c : G → {±1}`, `4 ∣ paf(c)(s) - |G|` for all `s`.

2. **Symmetric Double-Shift PAF Mod-8 Law on `ZMod (2 * m)`** (`sym_paf_two_mul_mod_eight`):
   For any symmetric `a : ZMod (2 * m) → {±1}` (`x g = (1 - a g) / 2`) and any `r`,
   `paf(a)(2r) ≡ 2m - 4·wt(x) + 4·(x r + x (m - r)) (mod 8)`.

3. **Universal Mod-16 Alternating-Character Coupling Law on `ZMod (8 * k)`**
   (`alt_char_sum_mod_sixteen_of_bordered_apropus`):
   For EVERY 1-bordered Asymmetric Propus triple `(a, b, c)` on `ZMod (8 * k)` (`k ≥ 1`,
   `a, b` symmetric with `∑ a = 0, ∑ b = -2`, `c` completely arbitrary,
   `paf(a)(s) + paf(b)(s) + 2·paf(c)(s) = -4` for `s ≠ 0`), letting `χ(g) = (-1)^g.val`:
   - `8 ∣ â(χ)`
   - **`16 ∣ â(χ) + b̂(χ) + 2`** (exact signed mod-16 coupling!)
   - `â(χ)² + b̂(χ)² + 2·ĉ(χ)² = 4·(8k + 1)`.

4. **Pure Conceptual Refutation of 1-Bordered `APropus(17)` on `ZMod 16`**
   (`no_bordered_apropus_zmod_16`):
   Zero search, zero `decide` on sequences: from Theorem 3 at `k = 2`, `â(χ) = 8u` and
   `b̂(χ) = 16t - 8u - 2` with `â(χ)² + b̂(χ)² ≤ 68` forces `(â(χ), b̂(χ)) = (0, -2)`,
   leaving `2·ĉ(χ)² = 64 ⇒ ĉ(χ)² = 32`, impossible over `ℤ`!

Credit: @RequirePants (owner), Gemini 4 Neon (discovery, proofs & formalization).
-/

namespace NeonHad

open scoped BigOperators

section Mod16Obstruction

/-- Periodic autocorrelation on a finite abelian group `G`. -/
def pafM {G : Type*} [AddCommGroup G] [Fintype G] (x : G → ℤ) (s : G) : ℤ :=
  ∑ g : G, x g * x (g + s)

/-- Alternating character `χ(g) = (-1)^(g.val)` on `ZMod (2 * m)`. -/
def zmodAltChar {m : ℕ} [NeZero m] (g : ZMod (2 * m)) : ℤ :=
  if g.val % 2 = 0 then 1 else -1

/-- **Theorem 1 (Universal Binary PAF Mod-4 Law)**:
For ANY `c : G → {±1}` on ANY finite abelian group `G` and ANY shift `s : G`,
`4 ∣ pafM c s - |G|`. -/
theorem paf_sub_card_mod_four {G : Type*} [AddCommGroup G] [Fintype G]
    (c : G → ℤ) (hpm : ∀ g, c g = 1 ∨ c g = -1) (s : G) :
    (4 : ℤ) ∣ pafM c s - (Fintype.card G : ℤ) := by
  let x : G → ℤ := fun g => (1 - c g) / 2
  have hcx : ∀ g, c g = 1 - 2 * x g := fun g => by
    dsimp [x]; rcases hpm g with h | h <;> simp [h]
  have hpaf_eq : pafM c s = (Fintype.card G : ℤ) - 4 * (∑ g : G, x g) +
      4 * (∑ g : G, x g * x (g + s)) := by
    have hterm : ∀ g : G, c g * c (g + s) = 1 - 2 * x g - 2 * x (g + s) + 4 * (x g * x (g + s)) := by
      intro g; rw [hcx g, hcx (g + s)]; ring
    simp only [pafM, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    have hsh : ∑ g : G, x (g + s) = ∑ g : G, x g := Equiv.sum_comp (Equiv.addRight s) x
    rw [hsh]; ring
  refine ⟨(∑ g : G, x g * x (g + s)) - ∑ g : G, x g, ?_⟩
  linarith

private lemma zmod_two_mul_eq_zero_iff {m : ℕ} [NeZero m] (z : ZMod (2 * m)) :
    z + z = 0 ↔ z = 0 ∨ z = (m : ZMod (2 * m)) := by
  have hpos : 0 < 2 * m := Nat.mul_pos (by decide) (NeZero.pos m)
  have : NeZero (2 * m) := ⟨Nat.ne_of_gt hpos⟩
  constructor
  · intro hz
    have hval : (z.val + z.val) % (2 * m) = 0 := by
      have := congrArg ZMod.val hz
      simpa [ZMod.val_add, ZMod.val_zero] using this
    have hlt : z.val < 2 * m := ZMod.val_lt z
    rcases Nat.dvd_of_mod_eq_zero hval with ⟨q, hq⟩
    have hq_cases : q = 0 ∨ q = 1 := by
      by_cases hq2 : 2 ≤ q
      · have : 2 * m * 2 ≤ 2 * m * q := Nat.mul_le_mul_left (2 * m) hq2
        omega
      · omega
    have hcases : z.val = 0 ∨ z.val = m := by rcases hq_cases with rfl | rfl <;> omega
    rcases hcases with h0 | hm
    · left; exact (ZMod.val_eq_zero z).mp h0
    · right
      have hvm : (m : ZMod (2 * m)).val = m := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      exact ZMod.val_injective (2 * m) (hm.trans hvm.symm)
  · rintro (rfl | rfl)
    · simp
    · have : (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = ((2 * m : ℕ) : ZMod (2 * m)) := by
        push_cast; ring
      rw [this, ZMod.natCast_self]

/-- **Theorem 2 (Symmetric Double-Shift PAF Mod-8 Law on `ZMod (2 * m)`)**:
For any symmetric `a : ZMod (2 * m) → {±1}` (`m ≥ 1`), letting `x g = (1 - a g) / 2`,
for every `r : ZMod (2 * m)`,
`8 ∣ pafM a (r + r) - (2 * m - 4 * ∑ g, x g + 4 * (x r + x ((m : ZMod (2 * m)) - r)))`. -/
theorem sym_paf_two_mul_mod_eight {m : ℕ} [NeZero m]
    (a : ZMod (2 * m) → ℤ) (hpm : ∀ g, a g = 1 ∨ a g = -1)
    (hsym : ∀ g, a (-g) = a g) (r : ZMod (2 * m)) :
    (8 : ℤ) ∣ pafM a (r + r) -
      (2 * (m : ℤ) - 4 * (∑ g : ZMod (2 * m), (1 - a g) / 2) +
        4 * ((1 - a r) / 2 + (1 - a ((m : ZMod (2 * m)) - r)) / 2)) := by
  have hpos : 0 < 2 * m := Nat.mul_pos (by decide) (NeZero.pos m)
  have : NeZero (2 * m) := ⟨Nat.ne_of_gt hpos⟩
  let x : ZMod (2 * m) → ℤ := fun g => (1 - a g) / 2
  have hcx : ∀ g, a g = 1 - 2 * x g := fun g => by
    dsimp [x]; rcases hpm g with h | h <;> simp [h]
  have hxsym : ∀ g, x (-g) = x g := fun g => by dsimp [x]; rw [hsym g]
  have hx01 : ∀ g, x g * x g = x g := fun g => by
    dsimp [x]; rcases hpm g with h | h <;> simp [h]
  have hpaf_eq : pafM a (r + r) = 2 * (m : ℤ) - 4 * (∑ g : ZMod (2 * m), x g) +
      4 * (∑ g : ZMod (2 * m), x g * x (g + (r + r))) := by
    have hterm : ∀ g : ZMod (2 * m), a g * a (g + (r + r)) =
        1 - 2 * x g - 2 * x (g + (r + r)) + 4 * (x g * x (g + (r + r))) := fun g => by
      rw [hcx g, hcx (g + (r + r))]; ring
    simp only [pafM, hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Nat.cast_mul, Nat.cast_ofNat]
    have hsh : ∑ g : ZMod (2 * m), x (g + (r + r)) = ∑ g : ZMod (2 * m), x g :=
      Equiv.sum_comp (Equiv.addRight (r + r)) x
    rw [hsh]; ring
  -- Now prove `2 ∣ (∑ g, x g * x (g + (r + r))) - (x r + x (m - r))` via involution `g ↦ -g - (r + r)`!
  let inv : ZMod (2 * m) → ZMod (2 * m) := fun g => -g - (r + r)
  have hinv_inv : ∀ g, inv (inv g) = g := fun g => by dsimp [inv]; abel
  have hinv_val : ∀ g, x (inv g) * x (inv g + (r + r)) = x g * x (g + (r + r)) := fun g => by
    dsimp [inv]
    have h1 : -g - (r + r) = -(g + (r + r)) := by abel
    have h2 : -g - (r + r) + (r + r) = -g := by abel
    rw [h2, h1, hxsym, hxsym, mul_comm]
  have hfix_iff : ∀ g : ZMod (2 * m), inv g = g ↔ g = -r ∨ g = (m : ZMod (2 * m)) - r := by
    intro g
    have heq : inv g = g ↔ (g + r) + (g + r) = 0 := by
      dsimp [inv]
      constructor
      · intro h
        have h1 : g + g + (r + r) = 0 := by
          calc g + g + (r + r) = g + (-g - (r + r)) + (r + r) :=
                congrArg (fun z => g + z + (r + r)) h.symm
            _ = 0 := by abel
        calc (g + r) + (g + r) = g + g + (r + r) := by abel
          _ = 0 := h1
      · intro h
        calc -g - (r + r) = g - ((g + r) + (g + r)) := by abel
          _ = g := by rw [h, sub_zero]
    rw [heq, zmod_two_mul_eq_zero_iff]
    constructor
    · rintro (h | h)
      · left; exact eq_neg_of_add_eq_zero_left h
      · right; exact eq_sub_of_add_eq h
    · rintro (rfl | rfl)
      · left; abel
      · right; abel
  have hne_fix : (-r : ZMod (2 * m)) ≠ (m : ZMod (2 * m)) - r := by
    intro h
    have hm0 : (m : ZMod (2 * m)) = 0 := by
      calc (m : ZMod (2 * m)) = ((m : ZMod (2 * m)) - r) + r := by abel
        _ = (-r) + r := by rw [← h]
        _ = 0 := by abel
    have hmv : (m : ZMod (2 * m)).val = m := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hm0, ZMod.val_zero] at hmv
    exact NeZero.ne m hmv.symm
  let F : Finset (ZMod (2 * m)) := {-r, (m : ZMod (2 * m)) - r}
  let S : Finset (ZMod (2 * m)) := Finset.univ \ F
  have hsum_F : ∑ g ∈ F, x g * x (g + (r + r)) = x r + x ((m : ZMod (2 * m)) - r) := by
    rw [Finset.sum_pair hne_fix]
    have h1 : (-r : ZMod (2 * m)) + (r + r) = r := by abel
    have h2 : ((m : ZMod (2 * m)) - r) + (r + r) = -((m : ZMod (2 * m)) - r) := by
      have hm2 : (m : ZMod (2 * m)) + (m : ZMod (2 * m)) = 0 :=
        (zmod_two_mul_eq_zero_iff (m : ZMod (2 * m))).mpr (Or.inr rfl)
      calc (m : ZMod (2 * m)) - r + (r + r) = (m : ZMod (2 * m)) + r := by abel
        _ = (m : ZMod (2 * m)) + r - ((m : ZMod (2 * m)) + (m : ZMod (2 * m))) := by rw [hm2, sub_zero]
        _ = -((m : ZMod (2 * m)) - r) := by abel
    rw [h1, h2, hxsym r, hxsym, hx01, hx01]
  have hdvd2_S : (2 : ℤ) ∣ ∑ g ∈ S, x g * x (g + (r + r)) := by
    -- Split S into `{g ∈ S | g.val < (inv g).val}` and `{g ∈ S | (inv g).val < g.val}`!
    let S1 := S.filter (fun g => g.val < (inv g).val)
    let S2 := S.filter (fun g => (inv g).val < g.val)
    have hne_inv : ∀ g ∈ S, inv g ≠ g := fun g hg => by
      intro hfix
      have hmem : g ∈ F := by
        rcases (hfix_iff g).mp hfix with rfl | rfl <;> simp [F]
      exact (Finset.mem_sdiff.mp hg).2 hmem
    have hinv_S : ∀ g ∈ S, inv g ∈ S := fun g hg => by
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => ?_⟩
      have hfix : inv (inv g) = inv g := (hfix_iff (inv g)).mpr (by simpa [F] using hmem)
      rw [hinv_inv] at hfix
      exact hne_inv g hg hfix.symm
    have hpart : S = S1 ∪ S2 := by
      ext g; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hg
        have hne : (inv g).val ≠ g.val := fun hv => hne_inv g hg (ZMod.val_injective (2 * m) hv)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hg, hlt⟩
        · exact Or.inl ⟨hg, hgt⟩
      · rintro (⟨hg, _⟩ | ⟨hg, _⟩) <;> exact hg
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      have h1 := (Finset.mem_filter.mp hg1).2
      have h2 := (Finset.mem_filter.mp hg2).2
      omega
    have hsum_eq : ∑ g ∈ S2, x g * x (g + (r + r)) = ∑ g ∈ S1, x g * x (g + (r + r)) := by
      refine Finset.sum_bij (fun g _ => inv g) ?_ ?_ ?_ ?_
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hgS, hlt⟩
        exact Finset.mem_filter.mpr ⟨hinv_S g hgS, by rw [hinv_inv]; exact hlt⟩
      · intro g1 _ g2 _ heq
        have := congrArg inv heq; rwa [hinv_inv, hinv_inv] at this
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hgS, hlt⟩
        exact ⟨inv g, Finset.mem_filter.mpr ⟨hinv_S g hgS, by rw [hinv_inv]; exact hlt⟩, hinv_inv g⟩
      · intro g _; exact (hinv_val g).symm
    rw [hpart, Finset.sum_union hdisj, hsum_eq, ← two_mul]
    exact dvd_mul_right 2 _
  have hsplit : ∑ g : ZMod (2 * m), x g * x (g + (r + r)) =
      (∑ g ∈ F, x g * x (g + (r + r))) + ∑ g ∈ S, x g * x (g + (r + r)) := by
    have hu := Finset.sum_sdiff (s₁ := F) (s₂ := Finset.univ)
      (f := fun g => x g * x (g + (r + r))) (Finset.subset_univ F)
    linarith
  rcases hdvd2_S with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [hpaf_eq, hsplit, hsum_F, ht]; ring

private lemma zmodAltChar_mul {m : ℕ} [NeZero m] (g h : ZMod (2 * m)) :
    zmodAltChar (g + h) = zmodAltChar g * zmodAltChar h := by
  have hpos : 0 < 2 * m := Nat.mul_pos (by decide) (NeZero.pos m)
  have : NeZero (2 * m) := ⟨Nat.ne_of_gt hpos⟩
  simp only [zmodAltChar, ZMod.val_add]
  have hmod : (g.val + h.val) % (2 * m) % 2 = (g.val + h.val) % 2 :=
    Nat.mod_mod_of_dvd (g.val + h.val) (dvd_mul_right 2 m)
  rw [hmod]
  by_cases hg : g.val % 2 = 0 <;> by_cases hh : h.val % 2 = 0 <;>
    simp [hg, hh] <;> omega

private lemma zmodAltChar_sq {m : ℕ} [NeZero m] (g : ZMod (2 * m)) :
    zmodAltChar g * zmodAltChar g = 1 := by
  simp only [zmodAltChar]; split_ifs <;> norm_num

private lemma sum_zmodAltChar_eq_zero {m : ℕ} [NeZero m] :
    ∑ g : ZMod (2 * m), zmodAltChar g = 0 := by
  have hpos : 0 < 2 * m := Nat.mul_pos (by decide) (NeZero.pos m)
  have : NeZero (2 * m) := ⟨Nat.ne_of_gt hpos⟩
  have hshift : ∑ g : ZMod (2 * m), zmodAltChar (g + 1) = ∑ g : ZMod (2 * m), zmodAltChar g :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod (2 * m))) zmodAltChar
  have h1 : zmodAltChar (1 : ZMod (2 * m)) = -1 := by
    simp only [zmodAltChar]
    have hv : (1 : ZMod (2 * m)).val = 1 := ZMod.val_one'' (by omega)
    simp [hv]
  have hneg : ∑ g : ZMod (2 * m), zmodAltChar (g + 1) = -∑ g : ZMod (2 * m), zmodAltChar g := by
    simp only [zmodAltChar_mul, h1, mul_neg_one, Finset.sum_neg_distrib]
  linarith

private lemma sum_zmodAltChar_mul_paf {m : ℕ} [NeZero m] (x : ZMod (2 * m) → ℤ) :
    ∑ s : ZMod (2 * m), zmodAltChar s * pafM x s =
      (∑ g : ZMod (2 * m), zmodAltChar g * x g) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  simp only [pafM, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hre : ∑ s : ZMod (2 * m), zmodAltChar s * (x g * x (g + s)) =
      ∑ s : ZMod (2 * m), (zmodAltChar g * x g) * (zmodAltChar (g + s) * x (g + s)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [zmodAltChar_mul g s]
    calc zmodAltChar s * (x g * x (g + s))
        = (zmodAltChar g * zmodAltChar g) * zmodAltChar s * (x g * x (g + s)) := by
            rw [zmodAltChar_sq, one_mul]
      _ = zmodAltChar g * x g * (zmodAltChar g * zmodAltChar s * x (g + s)) := by ring
  rw [hre]
  exact Equiv.sum_comp (Equiv.addLeft g) (fun h => (zmodAltChar g * x g) * (zmodAltChar h * x h))

/-- **Theorem 3 (Universal Mod-16 Alternating-Character Coupling Law on `ZMod (8 * k)`)**:
For EVERY `k ≥ 1` and EVERY 1-bordered Asymmetric Propus triple `(a, b, c)` on `ZMod (8 * k)`
(`a, b` symmetric with `∑ a = 0, ∑ b = -2`, `c` completely arbitrary,
`pafM a s + pafM b s + 2 * pafM c s = -4` for `s ≠ 0`):
1. `8 ∣ ∑ g, zmodAltChar g * a g`
2. `16 ∣ (∑ g, zmodAltChar g * a g) + (∑ g, zmodAltChar g * b g) + 2`
3. `(∑ g, zmodAltChar g * a g)^2 + (∑ g, zmodAltChar g * b g)^2 + 2 * (∑ g, zmodAltChar g * c g)^2 = 4 * (8 * k + 1)`. -/
theorem alt_char_sum_mod_sixteen_of_bordered_apropus {k : ℕ} [NeZero k]
    (a b c : ZMod (2 * (4 * k)) → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1)
    (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpmC : ∀ g, c g = 1 ∨ c g = -1)
    (hsymA : ∀ g, a (-g) = a g)
    (hsymB : ∀ g, b (-g) = b g)
    (hsumA : ∑ g : ZMod (2 * (4 * k)), a g = 0)
    (hsumB : ∑ g : ZMod (2 * (4 * k)), b g = -2)
    (hpaf : ∀ s : ZMod (2 * (4 * k)), s ≠ 0 → pafM a s + pafM b s + 2 * pafM c s = -4) :
    (8 : ℤ) ∣ (∑ g : ZMod (2 * (4 * k)), zmodAltChar g * a g) ∧
    (16 : ℤ) ∣ (∑ g : ZMod (2 * (4 * k)), zmodAltChar g * a g) +
               (∑ g : ZMod (2 * (4 * k)), zmodAltChar g * b g) + 2 ∧
    (∑ g : ZMod (2 * (4 * k)), zmodAltChar g * a g) ^ 2 +
    (∑ g : ZMod (2 * (4 * k)), zmodAltChar g * b g) ^ 2 +
    2 * (∑ g : ZMod (2 * (4 * k)), zmodAltChar g * c g) ^ 2 =
      4 * (8 * (k : ℤ) + 1) := by
  have hk_pos : 0 < k := NeZero.pos k
  have : NeZero (4 * k) := ⟨by omega⟩
  have : NeZero (2 * (4 * k)) := ⟨by omega⟩
  let xa : ZMod (2 * (4 * k)) → ℤ := fun g => (1 - a g) / 2
  let xb : ZMod (2 * (4 * k)) → ℤ := fun g => (1 - b g) / 2
  have hxa : ∀ g, a g = 1 - 2 * xa g := fun g => by dsimp [xa]; rcases hpmA g with h | h <;> simp [h]
  have hxb : ∀ g, b g = 1 - 2 * xb g := fun g => by dsimp [xb]; rcases hpmB g with h | h <;> simp [h]
  have hxasym : ∀ g, xa (-g) = xa g := fun g => by dsimp [xa]; rw [hsymA g]
  have hxbsym : ∀ g, xb (-g) = xb g := fun g => by dsimp [xb]; rw [hsymB g]
  have hwtA : ∑ g : ZMod (2 * (4 * k)), xa g = 4 * (k : ℤ) := by
    have h1 : ∑ g : ZMod (2 * (4 * k)), a g = 8 * (k : ℤ) - 2 * ∑ g : ZMod (2 * (4 * k)), xa g := by
      simp only [hxa, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum]; push_cast; ring
    linarith
  have hwtB : ∑ g : ZMod (2 * (4 * k)), xb g = 4 * (k : ℤ) + 1 := by
    have h1 : ∑ g : ZMod (2 * (4 * k)), b g = 8 * (k : ℤ) - 2 * ∑ g : ZMod (2 * (4 * k)), xb g := by
      simp only [hxb, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, mul_one, ← Finset.mul_sum]; push_cast; ring
    linarith
  -- Odd-index finset `O` (cardinality `4k`)
  let O : Finset (ZMod (2 * (4 * k))) := Finset.univ.filter (fun g => g.val % 2 = 1)
  have hO_card : (O.card : ℤ) = 4 * (k : ℤ) := by
    let E : Finset (ZMod (2 * (4 * k))) := Finset.univ.filter (fun g => g.val % 2 = 0)
    have hdisj : Disjoint E O := by
      rw [Finset.disjoint_left]; intro g hgE hgO
      have h1 := (Finset.mem_filter.mp hgE).2
      have h2 := (Finset.mem_filter.mp hgO).2
      omega
    have hunion : E ∪ O = Finset.univ := by
      ext g
      simp only [E, O, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hbij : E.card = O.card := by
      refine Finset.card_bij (fun g _ => g + 1) ?_ ?_ ?_
      · intro g hg
        have hg0 := (Finset.mem_filter.mp hg).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [ZMod.val_add]
        have h1 : (1 : ZMod (2 * (4 * k))).val = 1 := ZMod.val_one'' (by omega)
        have hm := Nat.mod_mod_of_dvd (g.val + 1) (dvd_mul_right 2 (4 * k))
        rw [h1, hm]; omega
      · intro g1 _ g2 _ heq; exact add_right_cancel heq
      · intro g hg
        have hg1 := (Finset.mem_filter.mp hg).2
        refine ⟨g - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, sub_add_cancel g 1⟩
        have h1 : (1 : ZMod (2 * (4 * k))).val = 1 := ZMod.val_one'' (by omega)
        have hsub : (g - 1).val + 1 = g.val := by
          have hgpos : 0 < g.val := by omega
          have hadd := congrArg ZMod.val (sub_add_cancel g (1 : ZMod (2 * (4 * k))))
          rw [ZMod.val_add, h1] at hadd
          have hlt := ZMod.val_lt (g - 1)
          have hltg := ZMod.val_lt g
          by_cases hwrap : (g - 1).val + 1 < 2 * (4 * k)
          · rw [Nat.mod_eq_of_lt hwrap] at hadd; exact hadd
          · have heq : (g - 1).val + 1 = 2 * (4 * k) := by omega
            rw [heq, Nat.mod_self] at hadd; omega
        omega
    have htot : E.card + O.card = 2 * (4 * k) := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, ZMod.card]
    have : O.card = 4 * k := by omega
    rw [this]; push_cast; ring
  have hchi_eq : ∀ (y : ZMod (2 * (4 * k)) → ℤ) (xy : ZMod (2 * (4 * k)) → ℤ),
      (∀ g, y g = 1 - 2 * xy g) →
      ∑ g : ZMod (2 * (4 * k)), zmodAltChar g * y g =
        (∑ g : ZMod (2 * (4 * k)), y g) - 8 * (k : ℤ) + 4 * ∑ g ∈ O, xy g := by
    intro y xy hxy
    have h1 : ∀ g : ZMod (2 * (4 * k)), zmodAltChar g * y g =
        y g - 2 * (if g.val % 2 = 1 then y g else 0) := fun g => by
      simp only [zmodAltChar]
      by_cases h0 : g.val % 2 = 0
      · simp [h0]
      · have h1' : g.val % 2 = 1 := by omega
        simp [h1']; ring
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
    have hO_sum : ∑ g ∈ O, y g = 4 * (k : ℤ) - 2 * ∑ g ∈ O, xy g := by
      simp only [hxy, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        ← Finset.mul_sum, hO_card]
    rw [hO_sum]; ring
  -- Part 1: `8 ∣ â(χ)`, i.e. `2 ∣ ∑ g ∈ O, xa g` (using `g ↦ -g` with no fixed points in `O`!)
  have hdvd2_O : ∀ (xy : ZMod (2 * (4 * k)) → ℤ), (∀ g, xy (-g) = xy g) →
      (2 : ℤ) ∣ ∑ g ∈ O, xy g := by
    intro xy hsym
    let O1 := O.filter (fun g => g.val < (-g).val)
    let O2 := O.filter (fun g => (-g).val < g.val)
    have hneg_O : ∀ g ∈ O, -g ∈ O := fun g hg => by
      have hg1 := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hne0 : g ≠ 0 := by intro h; subst h; simp at hg1
      rw [ZMod.neg_val, if_neg hne0]
      have hlt := ZMod.val_lt g; omega
    have hneg_ne : ∀ g ∈ O, -g ≠ g := fun g hg heq => by
      have hg1 := (Finset.mem_filter.mp hg).2
      have h2 : g + g = 0 := by calc g + g = g + (-g) := by rw [heq]
        _ = 0 := by abel
      rcases (zmod_two_mul_eq_zero_iff g).mp h2 with rfl | rfl
      · simp at hg1
      · have hv : ((4 * k : ℕ) : ZMod (2 * (4 * k))).val = 4 * k := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [hv] at hg1; omega
    have hpart : O = O1 ∪ O2 := by
      ext g; simp only [O1, O2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hg
        have hne : (-g).val ≠ g.val := fun hv => hneg_ne g hg (ZMod.val_injective _ hv)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨hg, hlt⟩
        · exact Or.inl ⟨hg, hgt⟩
      · rintro (⟨hg, _⟩ | ⟨hg, _⟩) <;> exact hg
    have hdisj : Disjoint O1 O2 := by
      rw [Finset.disjoint_left]; intro g hg1 hg2
      have h1 := (Finset.mem_filter.mp hg1).2
      have h2 := (Finset.mem_filter.mp hg2).2; omega
    have hsum_eq : ∑ g ∈ O2, xy g = ∑ g ∈ O1, xy g := by
      refine Finset.sum_bij (fun g _ => -g) ?_ ?_ ?_ ?_
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hgO, hlt⟩
        exact Finset.mem_filter.mpr ⟨hneg_O g hgO, by rw [neg_neg]; exact hlt⟩
      · intro g1 _ g2 _ heq; exact neg_injective heq
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hgO, hlt⟩
        exact ⟨-g, Finset.mem_filter.mpr ⟨hneg_O g hgO, by rw [neg_neg]; exact hlt⟩, neg_neg g⟩
      · intro g _; exact (hsym g).symm
    rw [hpart, Finset.sum_union hdisj, hsum_eq, ← two_mul]
    exact dvd_mul_right 2 _
  have hpart1 : (8 : ℤ) ∣ ∑ g : ZMod (2 * (4 * k)), zmodAltChar g * a g := by
    rw [hchi_eq a xa hxa, hsumA, zero_sub]
    rcases hdvd2_O xa hxasym with ⟨u, hu⟩
    refine ⟨u - (k : ℤ), ?_⟩
    rw [hu]; ring
  -- Part 2: Pointwise parity `2 ∣ xa r + xa (4k - r) + xb r + xb (4k - r)` for ALL `r ∈ O`!
  have hpair_even : ∀ r ∈ O,
      (2 : ℤ) ∣ (xa r + xa (((4 * k : ℕ) : ZMod (2 * (4 * k))) - r)) +
                (xb r + xb (((4 * k : ℕ) : ZMod (2 * (4 * k))) - r)) := by
    intro r hr
    have hr1 := (Finset.mem_filter.mp hr).2
    have h2r_ne0 : r + r ≠ 0 := by
      intro h0
      rcases (zmod_two_mul_eq_zero_iff r).mp h0 with rfl | rfl
      · simp at hr1
      · have hv : ((4 * k : ℕ) : ZMod (2 * (4 * k))).val = 4 * k := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        rw [hv] at hr1; omega
    have hA8 := sym_paf_two_mul_mod_eight a hpmA hsymA r
    have hB8 := sym_paf_two_mul_mod_eight b hpmB hsymB r
    have hC4 := paf_sub_card_mod_four c hpmC (r + r)
    have hC8 : (8 : ℤ) ∣ 2 * pafM c (r + r) := by
      rcases hC4 with ⟨t, ht⟩
      have hcard : (Fintype.card (ZMod (2 * (4 * k))) : ℤ) = 8 * (k : ℤ) := by
        rw [ZMod.card]; push_cast; ring
      refine ⟨t + 2 * (k : ℤ), ?_⟩
      linarith
    have hp := hpaf (r + r) h2r_ne0
    rcases hA8 with ⟨tA, htA⟩
    rcases hB8 with ⟨tB, htB⟩
    rcases hC8 with ⟨tC, htC⟩
    have hcast4k : ((4 * k : ℕ) : ℤ) = 4 * (k : ℤ) := by push_cast; ring
    have hsum_eq : (4 : ℤ) * ((xa r + xa (((4 * k : ℕ) : ZMod (2 * (4 * k))) - r)) +
        (xb r + xb (((4 * k : ℕ) : ZMod (2 * (4 * k))) - r))) =
        8 * (2 * (k : ℤ) - tA - tB - tC) := by
      change pafM a (r + r) - (2 * ((4 * k : ℕ) : ℤ) - 4 * ∑ g, xa g +
        4 * (xa r + xa (((4 * k : ℕ) : ZMod (2 * (4 * k))) - r))) = 8 * tA at htA
      change pafM b (r + r) - (2 * ((4 * k : ℕ) : ℤ) - 4 * ∑ g, xb g +
        4 * (xb r + xb (((4 * k : ℕ) : ZMod (2 * (4 * k))) - r))) = 8 * tB at htB
      linarith
    refine ⟨2 * (k : ℤ) - tA - tB - tC, ?_⟩
    linarith
  -- Sum over `O` via 4-fold grouping `{r, -r, 4k - r, 4k + r}`!
  have hpart2 : (16 : ℤ) ∣ (∑ g : ZMod (2 * (4 * k)), zmodAltChar g * a g) +
                           (∑ g : ZMod (2 * (4 * k)), zmodAltChar g * b g) + 2 := by
    rw [hchi_eq a xa hxa, hchi_eq b xb hxb, hsumA, hsumB]
    -- Need `4 ∣ ∑ g ∈ O, (xa g + xb g)`!
    -- Split `O` into `O_lo = {g ∈ O | g.val < 4k}` and `O_hi = {g ∈ O | 4k < g.val}` (since `4k` is even, `g.val ≠ 4k`!)
    let mZ : ZMod (2 * (4 * k)) := ((4 * k : ℕ) : ZMod (2 * (4 * k)))
    have hmZ_val : mZ.val = 4 * k := by
      dsimp [mZ]; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    let Olo := O.filter (fun g => g.val < 4 * k)
    let Ohi := O.filter (fun g => 4 * k < g.val)
    have hO_part : O = Olo ∪ Ohi := by
      ext g; simp only [Olo, Ohi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hg
        have hg1 := (Finset.mem_filter.mp hg).2
        have hne : g.val ≠ 4 * k := by omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hg, hlt⟩
        · exact Or.inr ⟨hg, hgt⟩
      · rintro (⟨hg, _⟩ | ⟨hg, _⟩) <;> exact hg
    have hO_disj : Disjoint Olo Ohi := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hlo_eq_hi : ∑ g ∈ Ohi, (xa g + xb g) = ∑ g ∈ Olo, (xa g + xb g) := by
      refine Finset.sum_bij (fun g _ => -g) ?_ ?_ ?_ ?_
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hgO, hgt⟩
        have hg1 := (Finset.mem_filter.mp hgO).2
        have hne0 : g ≠ 0 := by intro h; subst h; simp at hg1
        have hnv : (-g).val = 2 * (4 * k) - g.val := by rw [ZMod.neg_val, if_neg hne0]
        have hlt := ZMod.val_lt g
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩ <;> omega
      · intro g1 _ g2 _ heq; exact neg_injective heq
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hgO, hlt⟩
        have hg1 := (Finset.mem_filter.mp hgO).2
        have hne0 : g ≠ 0 := by intro h; subst h; simp at hg1
        have hnv : (-g).val = 2 * (4 * k) - g.val := by rw [ZMod.neg_val, if_neg hne0]
        refine ⟨-g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, neg_neg g⟩ <;> omega
      · intro g _; rw [hxasym, hxbsym]
    -- Now on `Olo`, pair `g` with `mZ - g` (disjoint since `2 * g.val ≠ 4k` as `g.val` is odd and `4k` is div by 4!)
    let Olo1 := Olo.filter (fun g => g.val < 2 * k)
    let Olo2 := Olo.filter (fun g => 2 * k < g.val)
    have hlo_part : Olo = Olo1 ∪ Olo2 := by
      ext g; simp only [Olo1, Olo2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hg
        have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
        have hne : g.val ≠ 2 * k := by omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hg, hlt⟩
        · exact Or.inr ⟨hg, hgt⟩
      · rintro (⟨hg, _⟩ | ⟨hg, _⟩) <;> exact hg
    have hlo_disj : Disjoint Olo1 Olo2 := by
      rw [Finset.disjoint_left]; intro g h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hmsub_val : ∀ g ∈ Olo, (mZ - g).val = 4 * k - g.val := fun g hg => by
      have hlt := (Finset.mem_filter.mp hg).2
      have hadd := congrArg ZMod.val (sub_add_cancel mZ g)
      rw [ZMod.val_add, hmZ_val] at hadd
      have hv1 := ZMod.val_lt (mZ - g)
      by_cases hwrap : (mZ - g).val + g.val < 2 * (4 * k)
      · rw [Nat.mod_eq_of_lt hwrap] at hadd; omega
      · have hmod : ((mZ - g).val + g.val) % (2 * (4 * k)) = (mZ - g).val + g.val - 2 * (4 * k) := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at hadd; omega
    have hsum_lo2 : ∑ g ∈ Olo2, (xa g + xb g) = ∑ g ∈ Olo1, (xa (mZ - g) + xb (mZ - g)) := by
      refine Finset.sum_bij (fun g _ => mZ - g) ?_ ?_ ?_ ?_
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hglo, hgt⟩
        have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hglo).1).2
        have hlt := (Finset.mem_filter.mp hglo).2
        have hv := hmsub_val g hglo
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩ <;> omega
      · intro g1 _ g2 _ heq
        have := congrArg (fun z => mZ - z) heq
        simpa [sub_sub_cancel] using this
      · intro g hg
        rcases Finset.mem_filter.mp hg with ⟨hglo, hlt⟩
        have hg1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hglo).1).2
        have hv := hmsub_val g hglo
        refine ⟨mZ - g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩, sub_sub_cancel mZ g⟩ <;> omega
      · intro g _; rw [sub_sub_cancel]
    have hdvd2_Olo : (2 : ℤ) ∣ ∑ g ∈ Olo, (xa g + xb g) := by
      rw [hlo_part, Finset.sum_union hlo_disj, hsum_lo2, ← Finset.sum_add_distrib]
      refine Finset.dvd_sum fun g hg => ?_
      have hgO : g ∈ O := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).1
      have hpe := hpair_even g hgO
      have hre : (xa g + xb g) + (xa (mZ - g) + xb (mZ - g)) =
          (xa g + xa (mZ - g)) + (xb g + xb (mZ - g)) := by ring
      rw [hre]; exact hpe
    have hsum_O : ∑ g ∈ O, xa g + ∑ g ∈ O, xb g = 2 * ∑ g ∈ Olo, (xa g + xb g) := by
      rw [← Finset.sum_add_distrib, hO_part, Finset.sum_union hO_disj, hlo_eq_hi]; ring
    rcases hdvd2_Olo with ⟨u, hu⟩
    refine ⟨u - (k : ℤ), ?_⟩
    linarith
  -- Part 3: Alternating-character Parseval 4-squares identity
  have hpart3 : (∑ g : ZMod (2 * (4 * k)), zmodAltChar g * a g) ^ 2 +
      (∑ g : ZMod (2 * (4 * k)), zmodAltChar g * b g) ^ 2 +
      2 * (∑ g : ZMod (2 * (4 * k)), zmodAltChar g * c g) ^ 2 =
      4 * (8 * (k : ℤ) + 1) := by
    rw [← sum_zmodAltChar_mul_paf, ← sum_zmodAltChar_mul_paf, ← sum_zmodAltChar_mul_paf,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hcomb : ∑ s : ZMod (2 * (4 * k)),
        (zmodAltChar s * pafM a s + zmodAltChar s * pafM b s + 2 * (zmodAltChar s * pafM c s)) =
        ∑ s : ZMod (2 * (4 * k)), zmodAltChar s * (pafM a s + pafM b s + 2 * pafM c s) :=
      Finset.sum_congr rfl fun s _ => by ring
    rw [hcomb, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod (2 * (4 * k))))]
    have hpaf0 : ∀ x : ZMod (2 * (4 * k)) → ℤ, (∀ g, x g = 1 ∨ x g = -1) →
        pafM x 0 = 8 * (k : ℤ) := fun x hx => by
      simp only [pafM, add_zero]
      have h1 : ∀ g, x g * x g = 1 := fun g => by rcases hx g with h | h <;> simp [h]
      simp only [h1, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      push_cast; ring
    have hc0 : zmodAltChar (0 : ZMod (2 * (4 * k))) = 1 := by simp [zmodAltChar]
    have h0 : zmodAltChar (0 : ZMod (2 * (4 * k))) * (pafM a 0 + pafM b 0 + 2 * pafM c 0) =
        32 * (k : ℤ) := by
      rw [hc0, hpaf0 a hpmA, hpaf0 b hpmB, hpaf0 c hpmC]; ring
    have hrest : ∑ s ∈ Finset.univ.erase (0 : ZMod (2 * (4 * k))),
        zmodAltChar s * (pafM a s + pafM b s + 2 * pafM c s) = 4 := by
      have hcongr : ∑ s ∈ Finset.univ.erase (0 : ZMod (2 * (4 * k))),
          zmodAltChar s * (pafM a s + pafM b s + 2 * pafM c s) =
          ∑ s ∈ Finset.univ.erase (0 : ZMod (2 * (4 * k))), zmodAltChar s * (-4) :=
        Finset.sum_congr rfl fun s hs => by rw [hpaf s (Finset.mem_erase.mp hs).1]
      rw [hcongr, ← Finset.sum_mul]
      have hsum_er : ∑ s ∈ Finset.univ.erase (0 : ZMod (2 * (4 * k))), zmodAltChar s = -1 := by
        have htot := Finset.add_sum_erase Finset.univ (zmodAltChar (m := 4 * k))
          (Finset.mem_univ (0 : ZMod (2 * (4 * k))))
        rw [sum_zmodAltChar_eq_zero, hc0] at htot
        linarith
      rw [hsum_er]; ring
    rw [h0, hrest]; ring
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Theorem 4 (Pure Conceptual Non-Existence of 1-Bordered Asymmetric Propus at `w = 17`, `ZMod 16`)**:
NO 1-bordered Asymmetric Propus triple `(a, b, c)` (`a, b` symmetric with `∑ a = 0, ∑ b = -2`,
`c` completely arbitrary) exists on `ZMod 16`! Zero search, pure Mod-16 arithmetic. -/
theorem no_bordered_apropus_zmod_16
    (a b c : ZMod 16 → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1)
    (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpmC : ∀ g, c g = 1 ∨ c g = -1)
    (hsymA : ∀ g, a (-g) = a g)
    (hsymB : ∀ g, b (-g) = b g)
    (hsumA : ∑ g : ZMod 16, a g = 0)
    (hsumB : ∑ g : ZMod 16, b g = -2)
    (hpaf : ∀ s : ZMod 16, s ≠ 0 → pafM a s + pafM b s + 2 * pafM c s = -4) :
    False := by
  have h := alt_char_sum_mod_sixteen_of_bordered_apropus (k := 2) a b c hpmA hpmB hpmC
    hsymA hsymB hsumA hsumB hpaf
  rcases h with ⟨⟨u, hu⟩, ⟨t, ht⟩, h4sq⟩
  set A : ℤ := ∑ g : ZMod 16, zmodAltChar (m := 4 * 2) g * a g
  set B : ℤ := ∑ g : ZMod 16, zmodAltChar (m := 4 * 2) g * b g
  set C : ℤ := ∑ g : ZMod 16, zmodAltChar (m := 4 * 2) g * c g
  have hB_eq : B = 16 * t - 8 * u - 2 := by linarith
  have h4sq' : (8 * u) ^ 2 + (16 * t - 8 * u - 2) ^ 2 + 2 * C ^ 2 = 68 := by
    rw [hu, hB_eq] at h4sq; norm_num at h4sq; exact h4sq
  have hu0 : u = 0 := by
    have hC0 : 0 ≤ C ^ 2 := sq_nonneg C
    have hAB : (8 * u) ^ 2 + (16 * t - 8 * u - 2) ^ 2 ≤ 68 := by linarith
    have hB0 : 0 ≤ (16 * t - 8 * u - 2) ^ 2 := sq_nonneg _
    have hu_sq : (8 * u) ^ 2 ≤ 68 := by linarith
    have hu_le : u ≤ 1 := by
      by_contra hgt
      have : 2 ≤ u := by omega
      nlinarith
    have hu_ge : -1 ≤ u := by
      by_contra hlt
      have : u ≤ -2 := by omega
      nlinarith
    have hcases : u = -1 ∨ u = 0 ∨ u = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · have h1 : (16 * t + 6) ^ 2 ≤ 4 := by linarith
      by_cases ht0 : 0 ≤ t
      · nlinarith
      · have : t ≤ -1 := by omega
        nlinarith
    · rfl
    · have h1 : (16 * t - 10) ^ 2 ≤ 4 := by linarith
      by_cases ht1 : 1 ≤ t
      · nlinarith
      · have : t ≤ 0 := by omega
        nlinarith
  subst hu0
  have ht0 : t = 0 := by
    have hC0 : 0 ≤ C ^ 2 := sq_nonneg C
    have h1 : (16 * t - 2) ^ 2 ≤ 68 := by linarith
    have ht_le : t ≤ 0 := by
      by_contra hgt
      have : 1 ≤ t := by omega
      nlinarith
    have ht_ge : 0 ≤ t := by
      by_contra hlt
      have : t ≤ -1 := by omega
      nlinarith
    omega
  subst ht0
  have hCsq : C ^ 2 = 32 := by linarith
  have hC_le : C ≤ 5 := by
    by_contra hgt
    have : 6 ≤ C := by omega
    nlinarith
  have hC_ge : -5 ≤ C := by
    by_contra hlt
    have : C ≤ -6 := by omega
    nlinarith
  have hC_cases : C = -5 ∨ C = -4 ∨ C = -3 ∨ C = -2 ∨ C = -1 ∨ C = 0 ∨
      C = 1 ∨ C = 2 ∨ C = 3 ∨ C = 4 ∨ C = 5 := by omega
  rcases hC_cases with h | h | h | h | h | h | h | h | h | h | h <;>
    (rw [h] at hCsq; norm_num at hCsq)

end Mod16Obstruction

end NeonHad
