import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic

/-!
# Alternating-Character Spectral Obstructions for 1-Bordered Asymmetric Propus and `WT(w)`

This self-contained Lean 4 module (zero `sorry`, zero `native_decide`, standard axioms only)
establishes the exact integer Parseval / alternating-character spectral obstructions discovered
in Round 14 for 1-bordered Williamson-type and 1-bordered Asymmetric Propus constructions on
`G = ZMod 2 × G₀` (`|G₀| = q` odd, matrix order `w = 2q + 1`):

1. **Exact Integer Alternating-Character Identity** (`alt_char_four_squares_of_bordered_apropus`,
   `alt_char_four_squares_of_bordered_sym_wt`):
   For `χ(b, x) = if b = 0 then 1 else -1` on `ZMod 2 × G₀`:
   `(∑ χ·a)² + (∑ χ·b)² + 2(∑ χ·c)² = 4(2|G₀| + 1)` (pure `ℤ`, no complex DFT!).

2. **Generalized Odd-Quotient Fixed-Set Lower Bound** (`odd_quotient_fixed_set_lower_bound`):
   If an odd-order group `H` (`|H| = d`) acts on odd-order abelian `G₀` preserving negation,
   fixing a symmetric subset `F ⊆ G₀` (with `0 ∈ F`), and freely on `G₀ \ F` with **odd**
   symmetric quotient `m = (|G₀| - |F|) / (2d)`, then every symmetric `H`-invariant
   `y : G₀ → {±1}` satisfies `2d - |F| ≤ |∑ x, y x|`.

3. **Spectral Obstruction for 1-Bordered `APropus` (`no_bordered_apropus_of_alt_char_bound`)**:
   Whenever `|F| + 1 ≤ 2d` and `(2d - |F|)² + (2d - |F| - 1)² > 2|G₀| + 1`,
   NO `H`-invariant 1-bordered Asymmetric Propus triple exists on `ZMod 2 × G₀`!
   Immediately rules out 89 cyclic odd-order subgroups across 54 open orders (`w ≤ 2999`),
   including `w = 167 (d=41, |F|=1)`, `191 (d=9, |F|=5)`, `263 (d=13, |F|=1)`,
   `283 (d=23, |F|=3)`, `311 (d=15, |F|=5)`, `359 (d=89, |F|=1)`, and `479 (d=17, |F|=1)`.

4. **Spectral Obstruction for 1-Bordered Symmetric `WT` (`no_bordered_sym_wt_of_alt_char_bound`)**:
   Whenever `|F| + 1 ≤ 2d` and `3(2d - |F|)² + (2d - |F| - 1)² > 2|G₀| + 1`,
   NO `H`-invariant 1-bordered symmetric `WT(2|G₀| + 1)` quadruple exists on `ZMod 2 × G₀`!

Credit: @RequirePants (owner), Gemini 4 Neon (discovery, proofs & formalization).
-/

namespace NeonHad

open scoped BigOperators

section SpectralObstructions

/-- Periodic autocorrelation on a finite abelian group `G`. -/
def pafS {G : Type*} [AddCommGroup G] [Fintype G] (x : G → ℤ) (s : G) : ℤ :=
  ∑ g : G, x g * x (g + s)

/-- Exact integer alternating character `χ : ZMod 2 × G₀ → {±1}` (`χ (0, _) = 1, χ (1, _) = -1`). -/
def altChar {G₀ : Type*} (g : ZMod 2 × G₀) : ℤ :=
  if g.1 = 0 then 1 else -1

private lemma altChar_mul {G₀ : Type*} [AddCommGroup G₀] (g h : ZMod 2 × G₀) :
    altChar (g + h) = altChar g * altChar h := by
  rcases g with ⟨a, x⟩
  rcases h with ⟨b, y⟩
  change (if a + b = 0 then (1 : ℤ) else -1) =
    (if a = 0 then (1 : ℤ) else -1) * (if b = 0 then (1 : ℤ) else -1)
  fin_cases a <;> fin_cases b <;> decide

private lemma altChar_sq {G₀ : Type*} (g : ZMod 2 × G₀) :
    altChar g * altChar g = 1 := by
  simp only [altChar]
  split_ifs <;> norm_num

private lemma sum_zmod_two (f : ZMod 2 → ℤ) : ∑ a : ZMod 2, f a = f 0 + f 1 :=
  Fin.sum_univ_two f

private lemma sum_altChar_eq_zero {G₀ : Type*} [Fintype G₀] :
    ∑ g : ZMod 2 × G₀, altChar g = 0 := by
  rw [Fintype.sum_prod_type, sum_zmod_two]
  simp [altChar]

/-- Exact integer Parseval identity for `altChar`:
`∑ s, χ(s) * paf(x)(s) = (∑ g, χ(g) * x(g))²`. -/
lemma sum_altChar_mul_paf_eq_sq {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀]
    (x : ZMod 2 × G₀ → ℤ) :
    ∑ s : ZMod 2 × G₀, altChar s * pafS x s = (∑ g : ZMod 2 × G₀, altChar g * x g) ^ 2 := by
  rw [sq, Finset.sum_mul_sum]
  simp only [pafS, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hre : ∑ s : ZMod 2 × G₀, altChar s * (x g * x (g + s)) =
      ∑ s : ZMod 2 × G₀, (altChar g * x g) * (altChar (g + s) * x (g + s)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [altChar_mul g s]
    calc altChar s * (x g * x (g + s))
        = (altChar g * altChar g) * altChar s * (x g * x (g + s)) := by rw [altChar_sq, one_mul]
      _ = altChar g * x g * (altChar g * altChar s * x (g + s)) := by ring
  rw [hre]
  exact Equiv.sum_comp (Equiv.addLeft g) (fun h => (altChar g * x g) * (altChar h * x h))

/-- **Theorem 1a (Alternating-Character 4-Squares Law for 1-Bordered Asymmetric Propus)**:
On `G = ZMod 2 × G₀`, any triple `(a, b, c)` of `±1`-valued functions satisfying
`pafS a s + pafS b s + 2 * pafS c s = -4` for all `s ≠ 0` satisfies
`(∑ χ·a)² + (∑ χ·b)² + 2·(∑ χ·c)² = 4·(2·|G₀| + 1)`. -/
theorem alt_char_four_squares_of_bordered_apropus
    {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀]
    (a b c : ZMod 2 × G₀ → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1)
    (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpmC : ∀ g, c g = 1 ∨ c g = -1)
    (hpaf : ∀ s : ZMod 2 × G₀, s ≠ 0 → pafS a s + pafS b s + 2 * pafS c s = -4) :
    (∑ g : ZMod 2 × G₀, altChar g * a g) ^ 2 +
    (∑ g : ZMod 2 × G₀, altChar g * b g) ^ 2 +
    2 * (∑ g : ZMod 2 × G₀, altChar g * c g) ^ 2 =
      4 * (2 * (Fintype.card G₀ : ℤ) + 1) := by
  rw [← sum_altChar_mul_paf_eq_sq, ← sum_altChar_mul_paf_eq_sq, ← sum_altChar_mul_paf_eq_sq,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hcombine : ∑ s : ZMod 2 × G₀,
      (altChar s * pafS a s + altChar s * pafS b s + 2 * (altChar s * pafS c s)) =
      ∑ s : ZMod 2 × G₀, altChar s * (pafS a s + pafS b s + 2 * pafS c s) :=
    Finset.sum_congr rfl fun s _ => by ring
  rw [hcombine]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod 2 × G₀))]
  have hpaf0 : ∀ x : ZMod 2 × G₀ → ℤ, (∀ g, x g = 1 ∨ x g = -1) →
      pafS x 0 = 2 * (Fintype.card G₀ : ℤ) := by
    intro x hx
    simp only [pafS, add_zero]
    have h1 : ∀ g, x g * x g = 1 := fun g => by rcases hx g with h | h <;> simp [h]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      mul_one, Nat.cast_mul, Nat.cast_ofNat]
  have h0 : altChar (0 : ZMod 2 × G₀) * (pafS a 0 + pafS b 0 + 2 * pafS c 0) =
      8 * (Fintype.card G₀ : ℤ) := by
    rw [hpaf0 a hpmA, hpaf0 b hpmB, hpaf0 c hpmC]
    change (if (0 : ZMod 2) = 0 then (1 : ℤ) else -1) * _ = _
    simp; ring
  have hrest : ∑ s ∈ Finset.univ.erase (0 : ZMod 2 × G₀),
      altChar s * (pafS a s + pafS b s + 2 * pafS c s) = 4 := by
    have hcongr : ∑ s ∈ Finset.univ.erase (0 : ZMod 2 × G₀),
        altChar s * (pafS a s + pafS b s + 2 * pafS c s) =
        ∑ s ∈ Finset.univ.erase (0 : ZMod 2 × G₀), altChar s * (-4) :=
      Finset.sum_congr rfl fun s hs => by rw [hpaf s (Finset.mem_erase.mp hs).1]
    rw [hcongr, ← Finset.sum_mul]
    have hsum_er : ∑ s ∈ Finset.univ.erase (0 : ZMod 2 × G₀), altChar s = -1 := by
      have htot := Finset.add_sum_erase Finset.univ (altChar (G₀ := G₀))
        (Finset.mem_univ (0 : ZMod 2 × G₀))
      rw [sum_altChar_eq_zero] at htot
      have hc0 : altChar (0 : ZMod 2 × G₀) = 1 := rfl
      linarith
    rw [hsum_er]; ring
  rw [h0, hrest]; ring

/-- **Theorem 1b (Alternating-Character 4-Squares Law for 1-Bordered Symmetric `WT`)**:
On `G = ZMod 2 × G₀`, any quadruple `(a, b, c, d)` of `±1`-valued functions with
`pafS a s + pafS b s + pafS c s + pafS d s = -4` for all `s ≠ 0` satisfies
`(∑ χ·a)² + (∑ χ·b)² + (∑ χ·c)² + (∑ χ·d)² = 4·(2·|G₀| + 1)`. -/
theorem alt_char_four_squares_of_bordered_sym_wt
    {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀]
    (a b c d : ZMod 2 × G₀ → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1)
    (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpmC : ∀ g, c g = 1 ∨ c g = -1)
    (hpmD : ∀ g, d g = 1 ∨ d g = -1)
    (hpaf : ∀ s : ZMod 2 × G₀, s ≠ 0 → pafS a s + pafS b s + pafS c s + pafS d s = -4) :
    (∑ g : ZMod 2 × G₀, altChar g * a g) ^ 2 +
    (∑ g : ZMod 2 × G₀, altChar g * b g) ^ 2 +
    (∑ g : ZMod 2 × G₀, altChar g * c g) ^ 2 +
    (∑ g : ZMod 2 × G₀, altChar g * d g) ^ 2 =
      4 * (2 * (Fintype.card G₀ : ℤ) + 1) := by
  rw [← sum_altChar_mul_paf_eq_sq, ← sum_altChar_mul_paf_eq_sq, ← sum_altChar_mul_paf_eq_sq,
    ← sum_altChar_mul_paf_eq_sq, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  have hcombine : ∑ s : ZMod 2 × G₀,
      (altChar s * pafS a s + altChar s * pafS b s + altChar s * pafS c s + altChar s * pafS d s) =
      ∑ s : ZMod 2 × G₀, altChar s * (pafS a s + pafS b s + pafS c s + pafS d s) :=
    Finset.sum_congr rfl fun s _ => by ring
  rw [hcombine]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod 2 × G₀))]
  have hpaf0 : ∀ x : ZMod 2 × G₀ → ℤ, (∀ g, x g = 1 ∨ x g = -1) →
      pafS x 0 = 2 * (Fintype.card G₀ : ℤ) := by
    intro x hx
    simp only [pafS, add_zero]
    have h1 : ∀ g, x g * x g = 1 := fun g => by rcases hx g with h | h <;> simp [h]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul,
      mul_one, Nat.cast_mul, Nat.cast_ofNat]
  have h0 : altChar (0 : ZMod 2 × G₀) * (pafS a 0 + pafS b 0 + pafS c 0 + pafS d 0) =
      8 * (Fintype.card G₀ : ℤ) := by
    rw [hpaf0 a hpmA, hpaf0 b hpmB, hpaf0 c hpmC, hpaf0 d hpmD]
    change (if (0 : ZMod 2) = 0 then (1 : ℤ) else -1) * _ = _
    simp; ring
  have hrest : ∑ s ∈ Finset.univ.erase (0 : ZMod 2 × G₀),
      altChar s * (pafS a s + pafS b s + pafS c s + pafS d s) = 4 := by
    have hcongr : ∑ s ∈ Finset.univ.erase (0 : ZMod 2 × G₀),
        altChar s * (pafS a s + pafS b s + pafS c s + pafS d s) =
        ∑ s ∈ Finset.univ.erase (0 : ZMod 2 × G₀), altChar s * (-4) :=
      Finset.sum_congr rfl fun s hs => by rw [hpaf s (Finset.mem_erase.mp hs).1]
    rw [hcongr, ← Finset.sum_mul]
    have hsum_er : ∑ s ∈ Finset.univ.erase (0 : ZMod 2 × G₀), altChar s = -1 := by
      have htot := Finset.add_sum_erase Finset.univ (altChar (G₀ := G₀))
        (Finset.mem_univ (0 : ZMod 2 × G₀))
      rw [sum_altChar_eq_zero] at htot
      have hc0 : altChar (0 : ZMod 2 × G₀) = 1 := rfl
      linarith
    rw [hsum_er]; ring
  rw [h0, hrest]; ring

private lemma eq_zero_of_addOrderOf_eq_one_s {G : Type*} [AddCommGroup G] {g : G}
    (h : addOrderOf g = 1) : g = 0 := by
  have h1 := addOrderOf_nsmul_eq_zero g
  rw [h, one_nsmul] at h1
  exact h1

private lemma add_self_injective_of_odd_s {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {a b : G} (h : a + a = b + b) : a = b := by
  have hdiff : (a - b) + (a - b) = 0 := by
    calc (a - b) + (a - b) = (a + a) - (b + b) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have h2 : 2 • (a - b) = 0 := by rw [two_nsmul]; exact hdiff
  have hdvd2 : addOrderOf (a - b) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hdvdG : addOrderOf (a - b) ∣ Fintype.card G := addOrderOf_dvd_card (x := a - b)
  have hcop : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.mpr hodd
  have hone : addOrderOf (a - b) = 1 :=
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd2 hdvdG)
  exact sub_eq_zero.mp (eq_zero_of_addOrderOf_eq_one_s hone)

/-- **Theorem 2 (Generalized Odd-Quotient Fixed-Set Lower Bound)**:
If an odd-order group `H` (`|H| = d`) acts on odd-order abelian `G₀` preserving negation,
fixing a symmetric subset `F ⊆ G₀` (with `0 ∈ F`), and freely on `G₀ \ F` with **odd**
symmetric quotient `m` (`2 * d * m + F.card = |G₀|`), then every symmetric `H`-invariant
`y : G₀ → {±1}` satisfies `2 * d - |F| ≤ |∑ x : G₀, y x|`. -/
theorem odd_quotient_fixed_set_lower_bound
    {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀]
    {H : Type*} [Group H] [Fintype H] [MulAction H G₀]
    (hGodd : Odd (Fintype.card G₀)) (hHodd : Odd (Fintype.card H))
    (hneg : ∀ (h : H) (x : G₀), h • (-x) = -(h • x))
    (F : Finset G₀) (h0F : (0 : G₀) ∈ F)
    (hF_fix : ∀ (h : H) (x : G₀), x ∈ F → h • x = x)
    (hF_sym : ∀ x : G₀, x ∈ F → -x ∈ F)
    (hfree : ∀ (h : H) (x : G₀), x ∉ F → h • x = x → h = 1)
    {m : ℕ} (hm_eq : 2 * Fintype.card H * m + F.card = Fintype.card G₀) (hm_odd : Odd m)
    (y : G₀ → ℤ) (hpm : ∀ x, y x = 1 ∨ y x = -1)
    (hsym : ∀ x, y (-x) = y x) (hinv : ∀ (h : H) (x : G₀), y (h • x) = y x) :
    2 * (Fintype.card H : ℤ) - (F.card : ℤ) ≤ |∑ x : G₀, y x| := by
  let S : Finset G₀ := Finset.univ \ F
  let eqv : Setoid G₀ := {
    r := fun a b => ∃ h : H, h • a = b ∨ h • a = -b
    iseqv := {
      refl := fun a => ⟨1, Or.inl (one_smul H a)⟩
      symm := fun {a b} ⟨h, hh⟩ => by
        rcases hh with rfl | h1
        · exact ⟨h⁻¹, Or.inl (inv_smul_smul h a)⟩
        · exact ⟨h⁻¹, Or.inr (by rw [← neg_neg b, ← h1, hneg, inv_smul_smul])⟩
      trans := fun {a b c} ⟨h1, hh1⟩ ⟨h2, hh2⟩ => by
        rcases hh1 with rfl | h1' <;> rcases hh2 with rfl | h2'
        · exact ⟨h2 * h1, Or.inl (mul_smul h2 h1 a)⟩
        · exact ⟨h2 * h1, Or.inr (by rw [mul_smul, h2'])⟩
        · exact ⟨h2 * h1, Or.inr (by rw [mul_smul, h1', hneg])⟩
        · exact ⟨h2 * h1, Or.inl (by rw [mul_smul, h1', hneg, h2', neg_neg])⟩
    }
  }
  let _ : DecidableRel eqv.r := fun a b =>
    Fintype.decidableExistsFintype (p := fun h : H => h • a = b ∨ h • a = -b)
  have hno_neg : ∀ (h : H) (x : G₀), x ∉ F → h • x ≠ -x := by
    intro h x hxF heq
    have h2 : (h * h) • x = x := by rw [mul_smul, heq, hneg, heq, neg_neg]
    have hsq1 : h * h = 1 := hfree (h * h) x hxF h2
    have hord2 : orderOf h ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact hsq1)
    have hordH : orderOf h ∣ Fintype.card H := orderOf_dvd_card (x := h)
    have hcop : Nat.Coprime 2 (Fintype.card H) := Nat.coprime_two_left.mpr hHodd
    have hord1 : orderOf h = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord2 hordH)
    have hh1 : h = 1 := orderOf_eq_one_iff.mp hord1
    rw [hh1, one_smul] at heq
    have hadd0 : x + x = (0 : G₀) + 0 := by
      calc x + x = x + (-x) := by rw [← heq]
        _ = 0 + 0 := by simp
    have hx0 : x = 0 := add_self_injective_of_odd_s hGodd hadd0
    exact hxF (hx0 ▸ h0F)
  let Q : Finset (Quotient eqv) := S.image (Quotient.mk eqv)
  have hfib_card_and_sum : ∀ q ∈ Q,
      (S.filter (fun g => Quotient.mk eqv g = q)).card = 2 * Fintype.card H ∧
      ∃ v : ℤ, (v = 1 ∨ v = -1) ∧
        ∑ g ∈ S.filter (fun g => Quotient.mk eqv g = q), y g = (2 * (Fintype.card H : ℤ)) * v := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    have haF : a ∉ F := (Finset.mem_sdiff.mp ha).2
    let posImg : Finset G₀ := Finset.univ.image (fun h : H => h • a)
    let negImg : Finset G₀ := Finset.univ.image (fun h : H => -(h • a))
    have hdisj : Disjoint posImg negImg := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨h1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨h2, _, h2eq⟩
      have h3 : (h2⁻¹ * h1) • a = -a := by
        rw [mul_smul, ← h2eq, hneg, inv_smul_smul]
      exact hno_neg (h2⁻¹ * h1) a haF h3
    have hinj1 : Function.Injective (fun h : H => h • a) := by
      intro h1 h2 heq
      dsimp only at heq
      have h3 : (h2⁻¹ * h1) • a = a := by rw [mul_smul, heq, inv_smul_smul]
      have h4 : h2⁻¹ * h1 = 1 := hfree _ a haF h3
      exact (inv_mul_eq_one.mp h4).symm
    have hinj2 : Function.Injective (fun h : H => -(h • a)) := neg_injective.comp hinj1
    have hfib_eq : S.filter (fun g => Quotient.mk eqv g = Quotient.mk eqv a) = posImg ∪ negImg := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_union, posImg, negImg, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, hq'⟩
        rcases Quotient.exact (Quotient.sound (Setoid.symm (Quotient.exact hq'))) with ⟨h, hh⟩
        rcases hh with rfl | h1
        · exact Or.inl ⟨h, rfl⟩
        · exact Or.inr ⟨h, by rw [h1, neg_neg]⟩
      · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
        · refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩,
            Quotient.sound ⟨h⁻¹, Or.inl (inv_smul_smul h a)⟩⟩
          intro hmem
          have hfx := hF_fix h⁻¹ (h • a) hmem
          rw [inv_smul_smul] at hfx
          exact haF (hfx ▸ hmem)
        · refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩,
            Quotient.sound ⟨h⁻¹, Or.inr (by rw [hneg, inv_smul_smul])⟩⟩
          intro hmem
          have hneg_mem : h • a ∈ F := by simpa using hF_sym (-(h • a)) hmem
          have hfx := hF_fix h⁻¹ (h • a) hneg_mem
          rw [inv_smul_smul] at hfx
          exact haF (hfx ▸ hneg_mem)
    have hcard : (S.filter (fun g => Quotient.mk eqv g = Quotient.mk eqv a)).card =
        2 * Fintype.card H := by
      rw [hfib_eq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
        Finset.card_univ]
      omega
    have hconst : ∀ g ∈ S.filter (fun g => Quotient.mk eqv g = Quotient.mk eqv a), y g = y a := by
      intro g hg
      rw [hfib_eq, Finset.mem_union] at hg
      rcases hg with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨h, _, rfl⟩; exact hinv h a
      · rcases Finset.mem_image.mp h2 with ⟨h, _, rfl⟩; rw [hsym, hinv h a]
    refine ⟨hcard, y a, hpm a, ?_⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast; ring
  have hQ_card : Q.card = m := by
    have hS_card : S.card = 2 * Fintype.card H * m := by
      have h1 : S.card = Fintype.card G₀ - F.card := by
        simp [S, Finset.card_sdiff]
      omega
    have hpart := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk eqv) (s := S) (t := Q)
      (fun g hg => Finset.mem_image_of_mem _ hg)
    have hsum_c : ∑ q ∈ Q, (S.filter (fun g => Quotient.mk eqv g = q)).card =
        Q.card * (2 * Fintype.card H) := by
      rw [Finset.sum_congr rfl fun q hq => (hfib_card_and_sum q hq).1, Finset.sum_const, smul_eq_mul]
    have hpos : 0 < 2 * Fintype.card H := by
      have : 0 < Fintype.card H := Fintype.card_pos; omega
    exact Nat.eq_of_mul_eq_mul_right hpos (by linarith)
  have hS_sum : ∃ c : ℤ, Odd c ∧ ∑ x ∈ S, y x = (2 * (Fintype.card H : ℤ)) * c := by
    let f_val : Quotient eqv → ℤ := fun q =>
      if hq : q ∈ Q then (hfib_card_and_sum q hq).2.choose else 0
    have hf_pm : ∀ q ∈ Q, f_val q = 1 ∨ f_val q = -1 := fun q hq => by
      simp only [f_val, hq, ↓reduceDIte]
      exact (hfib_card_and_sum q hq).2.choose_spec.1
    have hsum_fib : ∑ x ∈ S, y x = (2 * (Fintype.card H : ℤ)) * ∑ q ∈ Q, f_val q := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk eqv) (t := Q)
        (fun g hg => Finset.mem_image_of_mem _ hg), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [f_val, hq, ↓reduceDIte]
      exact (hfib_card_and_sum q hq).2.choose_spec.2
    have hodd_c : Odd (∑ q ∈ Q, f_val q) := by
      have hdvd2 : 2 ∣ (∑ q ∈ Q, f_val q) - (Q.card : ℤ) := by
        have h1 : (Q.card : ℤ) = ∑ _q ∈ Q, (1 : ℤ) := by simp
        rw [h1, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun q hq => ?_
        rcases hf_pm q hq with h | h <;> simp [h]
      rcases hdvd2 with ⟨t, ht⟩
      rcases hm_odd with ⟨u, hu⟩
      refine ⟨t + (u : ℤ), ?_⟩
      have hqm : (Q.card : ℤ) = 2 * (u : ℤ) + 1 := by rw [hQ_card, hu]; push_cast; ring
      linarith
    exact ⟨∑ q ∈ Q, f_val q, hodd_c, hsum_fib⟩
  rcases hS_sum with ⟨c, ⟨t, rfl⟩, hS_eq⟩
  have hsplit : ∑ x : G₀, y x = (∑ x ∈ F, y x) + ∑ x ∈ S, y x := by
    have hu := Finset.sum_sdiff (s₁ := F) (s₂ := Finset.univ) (f := y) (Finset.subset_univ F)
    linarith
  have hF_bd : |∑ x ∈ F, y x| ≤ (F.card : ℤ) := by
    calc |∑ x ∈ F, y x| ≤ ∑ x ∈ F, |y x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x ∈ F, (1 : ℤ) := Finset.sum_congr rfl fun x _ => by rcases hpm x with h | h <;> simp [h]
      _ = (F.card : ℤ) := by simp
  have hS_bd : 2 * (Fintype.card H : ℤ) ≤ |∑ x ∈ S, y x| := by
    rw [hS_eq, abs_mul]
    have hd_nn : 0 ≤ 2 * (Fintype.card H : ℤ) := by omega
    rw [abs_of_nonneg hd_nn]
    have hc_ge1 : 1 ≤ |2 * t + 1| := by
      by_cases ht : 0 ≤ t
      · rw [abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonpos (by omega)]; omega
    nlinarith
  have htri : |∑ x ∈ S, y x| ≤ |∑ x : G₀, y x| + |∑ x ∈ F, y x| := by
    have heq : ∑ x ∈ S, y x = (∑ x : G₀, y x) + -(∑ x ∈ F, y x) := by linarith
    calc |∑ x ∈ S, y x| = |(∑ x : G₀, y x) + -(∑ x ∈ F, y x)| := by rw [heq]
      _ ≤ |∑ x : G₀, y x| + |-(∑ x ∈ F, y x)| := abs_add_le _ _
      _ = |∑ x : G₀, y x| + |∑ x ∈ F, y x| := by rw [abs_neg]
  linarith

private lemma altChar_sum_eq_two_even_sub_tot {G₀ : Type*} [Fintype G₀]
    (x : ZMod 2 × G₀ → ℤ) :
    ∑ g : ZMod 2 × G₀, altChar g * x g =
      2 * (∑ u : G₀, x (0, u)) - ∑ g : ZMod 2 × G₀, x g := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_zmod_two, sum_zmod_two]
  simp only [altChar, ↓reduceIte, one_mul, (by decide : (1 : ZMod 2) ≠ 0), neg_one_mul,
    Finset.sum_neg_distrib]
  ring

/-- **Theorem 3 (Alternating-Character Spectral Obstruction for 1-Bordered Asymmetric Propus)**:
On `G = ZMod 2 × G₀` (`|G₀|` odd, matrix order `w = 2|G₀| + 1`), if an odd-order group `H`
(`|H| = d`) acts on `G₀` preserving negation, fixing a symmetric subset `F ⊆ G₀` (`0 ∈ F`),
and freely on `G₀ \ F` with **odd** symmetric quotient `m = (|G₀| - |F|)/(2d)`, then whenever
`|F| + 1 ≤ 2d` and `(2d - |F|)² + (2d - |F| - 1)² > 2|G₀| + 1`,
NO `H`-invariant 1-bordered Asymmetric Propus triple `(a, b, c)` (`∑ a = 0, ∑ b = -2`) exists! -/
theorem no_bordered_apropus_of_alt_char_bound
    {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀]
    {H : Type*} [Group H] [Fintype H] [MulAction H G₀]
    (hGodd : Odd (Fintype.card G₀)) (hHodd : Odd (Fintype.card H))
    (hneg : ∀ (h : H) (x : G₀), h • (-x) = -(h • x))
    (F : Finset G₀) (h0F : (0 : G₀) ∈ F)
    (hF_fix : ∀ (h : H) (x : G₀), x ∈ F → h • x = x)
    (hF_sym : ∀ x : G₀, x ∈ F → -x ∈ F)
    (hfree : ∀ (h : H) (x : G₀), x ∉ F → h • x = x → h = 1)
    {m : ℕ} (hm_eq : 2 * Fintype.card H * m + F.card = Fintype.card G₀) (hm_odd : Odd m)
    (hF_le : (F.card : ℤ) + 1 ≤ 2 * (Fintype.card H : ℤ))
    (hbound : 2 * (Fintype.card G₀ : ℤ) + 1 <
      (2 * (Fintype.card H : ℤ) - (F.card : ℤ)) ^ 2 +
      (2 * (Fintype.card H : ℤ) - (F.card : ℤ) - 1) ^ 2)
    (a b c : ZMod 2 × G₀ → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1)
    (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpmC : ∀ g, c g = 1 ∨ c g = -1)
    (hsymA : ∀ g, a (-g) = a g)
    (hsymB : ∀ g, b (-g) = b g)
    (hinvA : ∀ (h : H) (u : G₀), a (0, h • u) = a (0, u))
    (hinvB : ∀ (h : H) (u : G₀), b (0, h • u) = b (0, u))
    (hsumA : ∑ g : ZMod 2 × G₀, a g = 0)
    (hsumB : ∑ g : ZMod 2 × G₀, b g = -2)
    (hpaf : ∀ s : ZMod 2 × G₀, s ≠ 0 → pafS a s + pafS b s + 2 * pafS c s = -4) :
    False := by
  have h4sq := alt_char_four_squares_of_bordered_apropus a b c hpmA hpmB hpmC hpaf
  have hsymA0 : ∀ u : G₀, a (0, -u) = a (0, u) := fun u => by
    have h := hsymA (0, u)
    simpa using h
  have hsymB0 : ∀ u : G₀, b (0, -u) = b (0, u) := fun u => by
    have h := hsymB (0, u)
    simpa using h
  have hbA0 := odd_quotient_fixed_set_lower_bound hGodd hHodd hneg F h0F hF_fix hF_sym hfree
    hm_eq hm_odd (fun u => a (0, u)) (fun u => hpmA (0, u)) hsymA0 hinvA
  have hbB0 := odd_quotient_fixed_set_lower_bound hGodd hHodd hneg F h0F hF_fix hF_sym hfree
    hm_eq hm_odd (fun u => b (0, u)) (fun u => hpmB (0, u)) hsymB0 hinvB
  have hchiA : ∑ g : ZMod 2 × G₀, altChar g * a g = 2 * ∑ u : G₀, a (0, u) := by
    rw [altChar_sum_eq_two_even_sub_tot, hsumA, sub_zero]
  have hchiB : ∑ g : ZMod 2 × G₀, altChar g * b g = 2 * ∑ u : G₀, b (0, u) + 2 := by
    rw [altChar_sum_eq_two_even_sub_tot, hsumB]; ring
  have hA_ge : 2 * (2 * (Fintype.card H : ℤ) - (F.card : ℤ)) ≤
      |∑ g : ZMod 2 × G₀, altChar g * a g| := by
    rw [hchiA, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    linarith
  have hB_ge : 2 * (2 * (Fintype.card H : ℤ) - (F.card : ℤ) - 1) ≤
      |∑ g : ZMod 2 × G₀, altChar g * b g| := by
    have htri : |2 * ∑ u : G₀, b (0, u)| ≤ |2 * ∑ u : G₀, b (0, u) + 2| + |(-2 : ℤ)| := by
      have heq : 2 * ∑ u : G₀, b (0, u) = (2 * ∑ u : G₀, b (0, u) + 2) + (-2) := by ring
      calc |2 * ∑ u : G₀, b (0, u)| = |(2 * ∑ u : G₀, b (0, u) + 2) + (-2)| := congrArg abs heq
        _ ≤ _ := abs_add_le _ _
    rw [hchiB]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at htri
    norm_num at htri
    linarith
  have hsqA : (2 * (2 * (Fintype.card H : ℤ) - (F.card : ℤ))) ^ 2 ≤
      (∑ g : ZMod 2 × G₀, altChar g * a g) ^ 2 := by
    rw [← sq_abs (∑ g : ZMod 2 × G₀, altChar g * a g)]; nlinarith
  have hsqB : (2 * (2 * (Fintype.card H : ℤ) - (F.card : ℤ) - 1)) ^ 2 ≤
      (∑ g : ZMod 2 × G₀, altChar g * b g) ^ 2 := by
    rw [← sq_abs (∑ g : ZMod 2 × G₀, altChar g * b g)]; nlinarith
  have hsqC : 0 ≤ (∑ g : ZMod 2 × G₀, altChar g * c g) ^ 2 := sq_nonneg _
  nlinarith

/-- **Theorem 4 (Alternating-Character Spectral Obstruction for 1-Bordered Symmetric `WT`)**:
Under the same hypotheses, whenever `|F| + 1 ≤ 2d` and
`3·(2d - |F|)² + (2d - |F| - 1)² > 2|G₀| + 1`,
NO `H`-invariant 1-bordered symmetric `WT` quadruple `(a, b, c, d)`
(`∑ a = ∑ c = ∑ d = 0, ∑ b = -2`) exists on `ZMod 2 × G₀`! -/
theorem no_bordered_sym_wt_of_alt_char_bound
    {G₀ : Type*} [AddCommGroup G₀] [Fintype G₀] [DecidableEq G₀]
    {H : Type*} [Group H] [Fintype H] [MulAction H G₀]
    (hGodd : Odd (Fintype.card G₀)) (hHodd : Odd (Fintype.card H))
    (hneg : ∀ (h : H) (x : G₀), h • (-x) = -(h • x))
    (F : Finset G₀) (h0F : (0 : G₀) ∈ F)
    (hF_fix : ∀ (h : H) (x : G₀), x ∈ F → h • x = x)
    (hF_sym : ∀ x : G₀, x ∈ F → -x ∈ F)
    (hfree : ∀ (h : H) (x : G₀), x ∉ F → h • x = x → h = 1)
    {m : ℕ} (hm_eq : 2 * Fintype.card H * m + F.card = Fintype.card G₀) (hm_odd : Odd m)
    (hF_le : (F.card : ℤ) + 1 ≤ 2 * (Fintype.card H : ℤ))
    (hbound : 2 * (Fintype.card G₀ : ℤ) + 1 <
      3 * (2 * (Fintype.card H : ℤ) - (F.card : ℤ)) ^ 2 +
      (2 * (Fintype.card H : ℤ) - (F.card : ℤ) - 1) ^ 2)
    (a b c d : ZMod 2 × G₀ → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1)
    (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpmC : ∀ g, c g = 1 ∨ c g = -1)
    (hpmD : ∀ g, d g = 1 ∨ d g = -1)
    (hsymA : ∀ g, a (-g) = a g)
    (hsymB : ∀ g, b (-g) = b g)
    (hsymC : ∀ g, c (-g) = c g)
    (hsymD : ∀ g, d (-g) = d g)
    (hinvA : ∀ (h : H) (u : G₀), a (0, h • u) = a (0, u))
    (hinvB : ∀ (h : H) (u : G₀), b (0, h • u) = b (0, u))
    (hinvC : ∀ (h : H) (u : G₀), c (0, h • u) = c (0, u))
    (hinvD : ∀ (h : H) (u : G₀), d (0, h • u) = d (0, u))
    (hsumA : ∑ g : ZMod 2 × G₀, a g = 0)
    (hsumB : ∑ g : ZMod 2 × G₀, b g = -2)
    (hsumC : ∑ g : ZMod 2 × G₀, c g = 0)
    (hsumD : ∑ g : ZMod 2 × G₀, d g = 0)
    (hpaf : ∀ s : ZMod 2 × G₀, s ≠ 0 → pafS a s + pafS b s + pafS c s + pafS d s = -4) :
    False := by
  have h4sq := alt_char_four_squares_of_bordered_sym_wt a b c d hpmA hpmB hpmC hpmD hpaf
  have hzero_sq : ∀ x : ZMod 2 × G₀ → ℤ, (∀ g, x g = 1 ∨ x g = -1) →
      (∀ g, x (-g) = x g) → (∀ (h : H) (u : G₀), x (0, h • u) = x (0, u)) →
      (∑ g : ZMod 2 × G₀, x g = 0) →
      (2 * (2 * (Fintype.card H : ℤ) - (F.card : ℤ))) ^ 2 ≤
        (∑ g : ZMod 2 × G₀, altChar g * x g) ^ 2 := by
    intro x hpm hsym hinv hsum
    have hsym0 : ∀ u : G₀, x (0, -u) = x (0, u) := fun u => by simpa using hsym (0, u)
    have hb0 := odd_quotient_fixed_set_lower_bound hGodd hHodd hneg F h0F hF_fix hF_sym hfree
      hm_eq hm_odd (fun u => x (0, u)) (fun u => hpm (0, u)) hsym0 hinv
    have hchi : ∑ g : ZMod 2 × G₀, altChar g * x g = 2 * ∑ u : G₀, x (0, u) := by
      rw [altChar_sum_eq_two_even_sub_tot, hsum, sub_zero]
    have hge : 2 * (2 * (Fintype.card H : ℤ) - (F.card : ℤ)) ≤
        |∑ g : ZMod 2 × G₀, altChar g * x g| := by
      rw [hchi, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]; linarith
    rw [← sq_abs (∑ g : ZMod 2 × G₀, altChar g * x g)]; nlinarith
  have hsqA := hzero_sq a hpmA hsymA hinvA hsumA
  have hsqC := hzero_sq c hpmC hsymC hinvC hsumC
  have hsqD := hzero_sq d hpmD hsymD hinvD hsumD
  have hsymB0 : ∀ u : G₀, b (0, -u) = b (0, u) := fun u => by simpa using hsymB (0, u)
  have hbB0 := odd_quotient_fixed_set_lower_bound hGodd hHodd hneg F h0F hF_fix hF_sym hfree
    hm_eq hm_odd (fun u => b (0, u)) (fun u => hpmB (0, u)) hsymB0 hinvB
  have hchiB : ∑ g : ZMod 2 × G₀, altChar g * b g = 2 * ∑ u : G₀, b (0, u) + 2 := by
    rw [altChar_sum_eq_two_even_sub_tot, hsumB]; ring
  have hB_ge : 2 * (2 * (Fintype.card H : ℤ) - (F.card : ℤ) - 1) ≤
      |∑ g : ZMod 2 × G₀, altChar g * b g| := by
    have htri : |2 * ∑ u : G₀, b (0, u)| ≤ |2 * ∑ u : G₀, b (0, u) + 2| + |(-2 : ℤ)| := by
      have heq : 2 * ∑ u : G₀, b (0, u) = (2 * ∑ u : G₀, b (0, u) + 2) + (-2) := by ring
      calc |2 * ∑ u : G₀, b (0, u)| = |(2 * ∑ u : G₀, b (0, u) + 2) + (-2)| := congrArg abs heq
        _ ≤ _ := abs_add_le _ _
    rw [hchiB]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at htri
    norm_num at htri
    linarith
  have hsqB : (2 * (2 * (Fintype.card H : ℤ) - (F.card : ℤ) - 1)) ^ 2 ≤
      (∑ g : ZMod 2 × G₀, altChar g * b g) ^ 2 := by
    rw [← sq_abs (∑ g : ZMod 2 × G₀, altChar g * b g)]; nlinarith
  nlinarith

end SpectralObstructions

end NeonHad
