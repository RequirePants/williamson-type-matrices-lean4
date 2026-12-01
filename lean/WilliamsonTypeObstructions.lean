import FormalConjectures.Wikipedia.Hadamard

/-!
# Universal Obstruction & Compression Theorems for Abelian Williamson-Type Matrices `WT(w)`

Independent Neon lane (`N:\Lean\hadamard\neon\`), advancing `H2` of `Hadamard.HadamardConjecture.R4`.

Main machine-checked theorems (zero `sorry`, zero `native_decide`, standard axioms only):
1. `NeonHad.exists_sq_add_three_mul_sq_of_bordered_3twist`:
   **Universal Quadratic-Character Obstruction Theorem**: If a finite abelian group `G` with an
   automorphism `τ : G ≃+ G` admits ANY nontrivial `τ`-invariant quadratic character `χ : G → {±1}`,
   then ANY 1-bordered 3-twist `WT(|G| + 1)` implies `∃ s₀ s₁ : ℤ, s₀^2 + 3 * s₁^2 = |G| + 1`.
2. `NeonHad.exists_sq_add_three_mul_sq_of_cyclic_bordered_3twist`:
   **Universal Cyclic 3-Twist Obstruction**: On ANY cyclic group `ZMod (2 * k)` (`k ≥ 1`) and
   ANY additive automorphism `τ : ZMod (2 * k) ≃+ ZMod (2 * k)`, the unique quadratic character
   is automatically `τ`-invariant, forcing `2 * k + 1 = s₀^2 + 3 * s₁^2`.
3. `NeonHad.no_cyclic_bordered_3twist_of_mod_three_eq_two` &
   `NeonHad.no_cyclic_bordered_3twist_of_mod_nine_eq_six`:
   Exact nonexistence of cyclic 1-bordered 3-twists whenever `w ≡ 2 (mod 3)` or `w ≡ 6 (mod 9)` —
   immediately ruling out cyclic 1-bordered 3-twists for `WT(71)`, `WT(77)` (explaining why our
   non-cyclic `ZMod 2 × ZMod 2 × ZMod 19` breakthrough was strictly necessary!), `WT(105)`,
   `WT(131)`, `WT(155)`, etc.
4. `NeonHad.z2_compression_paf_equiv`:
   **Exact `ℤ₂`-Compression Reduction Theorem** on `G = ZMod 2 × H`: decomposes the `2|H| - 1`
   1-bordered `WT(2|H| + 1)` PAF equations on `ZMod 2 × H` into decoupled Stage-1 (`q_k`) and
   Stage-2 (`y_k`) systems on `H`.
-/

set_option linter.style.moduleDocstring false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Finset

namespace NeonHad

section Obstruction

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Periodic autocorrelation of `x : G → ℤ` at shift `s : G`. -/
def pafObs (x : G → ℤ) (s : G) : ℤ := ∑ g : G, x g * x (g + s)

lemma pafObs_zero_of_pm1 {x : G → ℤ} (hx : ∀ g, x g = 1 ∨ x g = -1) :
    pafObs x 0 = (Fintype.card G : ℤ) := by
  simp only [pafObs, add_zero]
  have hsq : ∀ g : G, x g * x g = 1 := fun g => by rcases hx g with h | h <;> simp [h]
  simp [hsq]

lemma pafObs_comp_addEquiv (b : G → ℤ) (τ : G ≃+ G) (s : G) :
    pafObs (fun g => b (τ g)) s = pafObs b (τ s) := by
  simp only [pafObs, map_add]
  exact Equiv.sum_comp τ.toEquiv (fun g => b g * b (g + τ s))

/-- A nontrivial multiplicative character `χ : G → {±1}` sums to zero over `G`. -/
lemma sum_quadChar_eq_zero {χ : G → ℤ}
    (hadd : ∀ g h, χ (g + h) = χ g * χ h)
    (hnontriv : ∃ g₀ : G, χ g₀ = -1) :
    ∑ g : G, χ g = 0 := by
  rcases hnontriv with ⟨g₀, hg₀⟩
  have h1 : ∑ g : G, χ g = ∑ g : G, χ (g₀ + g) := (Equiv.sum_comp (Equiv.addLeft g₀) χ).symm
  have h2 : ∑ g : G, χ (g₀ + g) = χ g₀ * ∑ g : G, χ g := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => hadd g₀ g
  rw [h2, hg₀] at h1
  linarith

/-- Any quadratic character `χ : G → {±1}` satisfies `χ 0 = 1`. -/
lemma quadChar_zero {χ : G → ℤ}
    (hpm : ∀ g, χ g = 1 ∨ χ g = -1)
    (hadd : ∀ g h, χ (g + h) = χ g * χ h) :
    χ 0 = 1 := by
  have h0 := hadd 0 0
  rw [add_zero] at h0
  rcases hpm 0 with h | h
  · exact h
  · rw [h] at h0; omega

/-- Purely integer Fourier-PAF identity: `(∑ g, χ g * x g)^2 = ∑ s, χ s * pafObs x s`. -/
lemma sq_sum_quadChar_mul {χ : G → ℤ} (x : G → ℤ)
    (hpm : ∀ g, χ g = 1 ∨ χ g = -1)
    (hadd : ∀ g h, χ (g + h) = χ g * χ h) :
    (∑ g : G, χ g * x g) ^ 2 = ∑ s : G, χ s * pafObs x s := by
  have hsq : ∀ g : G, χ g * χ g = 1 := fun g => by rcases hpm g with h | h <;> simp [h]
  rw [sq, Finset.sum_mul_sum]
  have step1 : (∑ g : G, ∑ h : G, (χ g * x g) * (χ h * x h)) =
      ∑ g : G, ∑ s : G, χ s * (x g * x (g + s)) := by
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Equiv.sum_comp (Equiv.addLeft g)]
    refine Finset.sum_congr rfl fun s _ => ?_
    change (χ g * x g) * (χ (g + s) * x (g + s)) = χ s * (x g * x (g + s))
    rw [hadd g s]
    calc (χ g * x g) * (χ g * χ s * x (g + s))
        = (χ g * χ g) * χ s * (x g * x (g + s)) := by ring
      _ = χ s * (x g * x (g + s)) := by rw [hsq g, one_mul]
  rw [step1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [pafObs, Finset.mul_sum]

/-- For any nontrivial quadratic character `χ : G → {±1}` and any `x : G → {±1}`,
`∑ g, χ g * x g` is ALWAYS even! -/
lemma even_sum_quadChar_mul {χ x : G → ℤ}
    (hχ_pm : ∀ g, χ g = 1 ∨ χ g = -1)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h)
    (hχ_nt : ∃ g₀ : G, χ g₀ = -1)
    (hx_pm : ∀ g, x g = 1 ∨ x g = -1) :
    2 ∣ ∑ g : G, χ g * x g := by
  have hsub : ∑ g : G, (χ g * x g - χ g) = ∑ g : G, χ g * x g := by
    rw [Finset.sum_sub_distrib, sum_quadChar_eq_zero hχ_add hχ_nt, sub_zero]
  rw [← hsub]
  refine Finset.dvd_sum fun g _ => ?_
  rcases hχ_pm g with h1 | h1 <;> rcases hx_pm g with h2 | h2 <;> simp [h1, h2]

/-- **Universal Quadratic-Character Obstruction Theorem for 1-Bordered 3-Twist `WT(|G| + 1)`**:
If `(G, τ)` admits a nontrivial `τ`-invariant quadratic character `χ : G → {±1}`, then ANY pair
of `±1` sequences `a, b : G → ℤ` satisfying the 1-bordered 3-twist PAF identity forces
`∃ s₀ s₁ : ℤ, s₀ ^ 2 + 3 * s₁ ^ 2 = (Fintype.card G : ℤ) + 1`. -/
theorem exists_sq_add_three_mul_sq_of_bordered_3twist
    (τ : G ≃+ G) (χ a b : G → ℤ)
    (hχ_pm : ∀ g, χ g = 1 ∨ χ g = -1)
    (hχ_add : ∀ g h, χ (g + h) = χ g * χ h)
    (hχ_nt : ∃ g₀ : G, χ g₀ = -1)
    (hχ_tau : ∀ g, χ (τ g) = χ g)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1)
    (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpaf : ∀ s : G, s ≠ 0 → pafObs a s + pafObs b s + pafObs b (τ s) + pafObs b (τ (τ s)) = -4) :
    ∃ s₀ s₁ : ℤ, s₀ ^ 2 + 3 * s₁ ^ 2 = (Fintype.card G : ℤ) + 1 := by
  have hχ0 : χ 0 = 1 := quadChar_zero hχ_pm hχ_add
  have hχsum : ∑ g : G, χ g = 0 := sum_quadChar_eq_zero hχ_add hχ_nt
  have hb1 : ∑ g : G, χ g * b (τ g) = ∑ g : G, χ g * b g := by
    have hEq : (fun g => χ g * b (τ g)) = (fun g => χ (τ g) * b (τ g)) := by
      funext g; rw [hχ_tau g]
    rw [hEq]
    exact Equiv.sum_comp τ.toEquiv (fun g => χ g * b g)
  have hb2 : ∑ g : G, χ g * b (τ (τ g)) = ∑ g : G, χ g * b g := by
    have hEq : (fun g => χ g * b (τ (τ g))) = (fun g => χ (τ (τ g)) * b (τ (τ g))) := by
      funext g; rw [hχ_tau (τ g), hχ_tau g]
    rw [hEq]
    exact Equiv.sum_comp (τ.trans τ).toEquiv (fun g => χ g * b g)
  have hF0 := sq_sum_quadChar_mul a hχ_pm hχ_add
  have hF1 := sq_sum_quadChar_mul b hχ_pm hχ_add
  have hF2 := sq_sum_quadChar_mul (fun g => b (τ g)) hχ_pm hχ_add
  have hF3 := sq_sum_quadChar_mul (fun g => b (τ (τ g))) hχ_pm hχ_add
  rw [hb1] at hF2
  rw [hb2] at hF3
  have hsum_sq :
      (∑ g : G, χ g * a g) ^ 2 + 3 * (∑ g : G, χ g * b g) ^ 2 =
      ∑ s : G, χ s * (pafObs a s + pafObs b s + pafObs b (τ s) + pafObs b (τ (τ s))) := by
    have hL : (∑ g : G, χ g * a g) ^ 2 + 3 * (∑ g : G, χ g * b g) ^ 2 =
        (∑ s : G, χ s * pafObs a s) + (∑ s : G, χ s * pafObs b s) +
        (∑ s : G, χ s * pafObs (fun g => b (τ g)) s) +
        (∑ s : G, χ s * pafObs (fun g => b (τ (τ g))) s) := by
      linarith
    rw [hL, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pafObs_comp_addEquiv b τ s]
    have h2 : pafObs (fun g => b (τ (τ g))) s = pafObs b (τ (τ s)) := by
      simpa [AddEquiv.trans_apply] using pafObs_comp_addEquiv b (τ.trans τ) s
    rw [h2]
    ring
  have hRHS :
      (∑ s : G, χ s * (pafObs a s + pafObs b s + pafObs b (τ s) + pafObs b (τ (τ s)))) =
      4 * ((Fintype.card G : ℤ) + 1) := by
    have hterm : ∀ s : G,
        χ s * (pafObs a s + pafObs b s + pafObs b (τ s) + pafObs b (τ (τ s))) =
        (if s = 0 then 4 * ((Fintype.card G : ℤ) + 1) else 0) + (-4) * χ s := by
      intro s
      by_cases hs : s = 0
      · subst hs
        simp only [↓reduceIte, map_zero, hχ0, pafObs_zero_of_pm1 hpmA, pafObs_zero_of_pm1 hpmB]
        ring
      · simp only [hs, ↓reduceIte, zero_add, hpaf s hs]
        ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (0 : G),
      if_pos (Finset.mem_univ 0), ← Finset.mul_sum, hχsum, mul_zero, add_zero]
  rw [hRHS] at hsum_sq
  rcases even_sum_quadChar_mul hχ_pm hχ_add hχ_nt hpmA with ⟨s₀, hs₀⟩
  rcases even_sum_quadChar_mul hχ_pm hχ_add hχ_nt hpmB with ⟨s₁, hs₁⟩
  refine ⟨s₀, s₁, ?_⟩
  rw [hs₀, hs₁] at hsum_sq
  linarith

end Obstruction

section CyclicObstruction

/-- The canonical quadratic character `χ(x) = (-1)^(x.val)` on `ZMod (2 * k)`. -/
def cyclicQuadChar (k : ℕ) (x : ZMod (2 * k)) : ℤ :=
  if x.val % 2 = 0 then 1 else -1

lemma cyclicQuadChar_pm (k : ℕ) (x : ZMod (2 * k)) :
    cyclicQuadChar k x = 1 ∨ cyclicQuadChar k x = -1 := by
  unfold cyclicQuadChar; split_ifs <;> simp

lemma cyclicQuadChar_add (k : ℕ) [NeZero k] (x y : ZMod (2 * k)) :
    cyclicQuadChar k (x + y) = cyclicQuadChar k x * cyclicQuadChar k y := by
  have h2k : 2 ∣ 2 * k := dvd_mul_right 2 k
  have hval : (x + y).val % 2 = (x.val + y.val) % 2 := by
    rw [ZMod.val_add]
    exact Nat.mod_mod_of_dvd (x.val + y.val) h2k
  unfold cyclicQuadChar
  rw [hval]
  split_ifs <;> omega

/-- Every additive automorphism of `ZMod (2 * k)` (`k ≥ 1`) preserves parity! -/
lemma addEquiv_zmod_even_parity (k : ℕ) [NeZero k] (τ : ZMod (2 * k) ≃+ ZMod (2 * k)) :
    ∀ x : ZMod (2 * k), (τ x).val % 2 = x.val % 2 := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have : NeZero (2 * k) := ⟨by omega⟩
  have hmul : ∀ n : ℕ, τ (n : ZMod (2 * k)) = (n : ZMod (2 * k)) * τ 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [map_add, ih]
      ring
  have h1_odd : (τ 1).val % 2 = 1 := by
    by_contra hne
    have heven : (τ 1).val % 2 = 0 := by omega
    have hdiv : 2 ∣ (τ 1).val := Nat.dvd_of_mod_eq_zero heven
    rcases hdiv with ⟨m, hm⟩
    have htau_k : τ (k : ZMod (2 * k)) = 0 := by
      rw [hmul k]
      have hcast : τ 1 = ((2 * m : ℕ) : ZMod (2 * k)) := by
        rw [← hm, ZMod.natCast_zmod_val]
      rw [hcast, ← Nat.cast_mul]
      have hmul2 : k * (2 * m) = (2 * k) * m := by ring
      rw [hmul2, Nat.cast_mul, ZMod.natCast_self, zero_mul]
    have htau_0 : τ 0 = 0 := map_zero τ
    have hk0 : (k : ZMod (2 * k)) = 0 := τ.injective (htau_k.trans htau_0.symm)
    have hval0 := congrArg ZMod.val hk0
    rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : k < 2 * k)] at hval0
    omega
  intro x
  have hx : τ x = (x.val : ZMod (2 * k)) * τ 1 := by
    conv_lhs => rw [← ZMod.natCast_zmod_val x]
    exact hmul x.val
  rw [hx, ZMod.val_mul, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k),
    Nat.mul_mod, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 k), h1_odd, mul_one,
    Nat.mod_mod]

/-- **Universal Cyclic 1-Bordered 3-Twist Obstruction**:
For ANY `k ≥ 1` and ANY automorphism `τ : ZMod (2 * k) ≃+ ZMod (2 * k)`, NO 1-bordered
3-twist `WT(2 * k + 1)` can exist on cyclic `ZMod (2 * k)` unless `2 * k + 1 = s₀^2 + 3 * s₁^2`! -/
theorem exists_sq_add_three_mul_sq_of_cyclic_bordered_3twist
    (k : ℕ) [NeZero k] (τ : ZMod (2 * k) ≃+ ZMod (2 * k)) (a b : ZMod (2 * k) → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1)
    (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpaf : ∀ s : ZMod (2 * k), s ≠ 0 →
      pafObs a s + pafObs b s + pafObs b (τ s) + pafObs b (τ (τ s)) = -4) :
    ∃ s₀ s₁ : ℤ, s₀ ^ 2 + 3 * s₁ ^ 2 = (2 * k : ℤ) + 1 := by
  have hkpos : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have : NeZero (2 * k) := ⟨by omega⟩
  have hnt : ∃ g₀ : ZMod (2 * k), cyclicQuadChar k g₀ = -1 := by
    refine ⟨(1 : ZMod (2 * k)), ?_⟩
    unfold cyclicQuadChar
    have : Fact (1 < 2 * k) := ⟨by omega⟩
    rw [ZMod.val_one]
    rfl
  have htau : ∀ g : ZMod (2 * k), cyclicQuadChar k (τ g) = cyclicQuadChar k g := by
    intro g; unfold cyclicQuadChar; rw [addEquiv_zmod_even_parity k τ g]
  have hres := exists_sq_add_three_mul_sq_of_bordered_3twist τ (cyclicQuadChar k) a b
    (cyclicQuadChar_pm k) (cyclicQuadChar_add k) hnt htau hpmA hpmB hpaf
  simpa [ZMod.card, Nat.cast_mul, Nat.cast_ofNat] using hres

/-- No integer solution to `s₀^2 + 3 * s₁^2 = w` when `w % 3 = 2`. -/
lemma not_sq_add_three_sq_of_mod_three_eq_two {w : ℤ} (hw : w % 3 = 2) :
    ¬ ∃ s₀ s₁ : ℤ, s₀ ^ 2 + 3 * s₁ ^ 2 = w := by
  rintro ⟨s₀, s₁, h⟩
  have hmod : (s₀ ^ 2 + 3 * s₁ ^ 2) % 3 = w % 3 := congrArg (· % 3) h
  have hsq : (s₀ ^ 2) % 3 = (s₀ % 3) ^ 2 % 3 := by
    rw [sq, sq, Int.mul_emod]
  have hr : (s₀ ^ 2 + 3 * s₁ ^ 2) % 3 = (s₀ % 3) ^ 2 % 3 := by
    rw [Int.add_emod, Int.mul_emod_right, add_zero, Int.emod_emod, hsq]
  have hrange : 0 ≤ s₀ % 3 ∧ s₀ % 3 < 3 := ⟨Int.emod_nonneg s₀ (by omega), Int.emod_lt_of_pos s₀ (by omega)⟩
  have h01 : (s₀ % 3) ^ 2 % 3 = 0 ∨ (s₀ % 3) ^ 2 % 3 = 1 := by
    have hc : s₀ % 3 = 0 ∨ s₀ % 3 = 1 ∨ s₀ % 3 = 2 := by omega
    rcases hc with h0 | h1 | h2
    · left; rw [h0]; decide
    · right; rw [h1]; decide
    · right; rw [h2]; decide
  omega

/-- No integer solution to `s₀^2 + 3 * s₁^2 = w` when `w % 9 = 6`. -/
lemma not_sq_add_three_sq_of_mod_nine_eq_six {w : ℤ} (hw : w % 9 = 6) :
    ¬ ∃ s₀ s₁ : ℤ, s₀ ^ 2 + 3 * s₁ ^ 2 = w := by
  rintro ⟨s₀, s₁, h⟩
  have h3w : 3 ∣ w := by omega
  have h3s0 : 3 ∣ s₀ ^ 2 := by
    have : s₀ ^ 2 = w - 3 * s₁ ^ 2 := by linarith
    rw [this]; exact dvd_sub h3w (dvd_mul_right 3 _)
  have h3 : s₀ % 3 = 0 := by
    have hsq : (s₀ ^ 2) % 3 = (s₀ % 3) ^ 2 % 3 := by rw [sq, sq, Int.mul_emod]
    have hz : (s₀ ^ 2) % 3 = 0 := Int.emod_eq_zero_of_dvd h3s0
    have hrange : 0 ≤ s₀ % 3 ∧ s₀ % 3 < 3 := ⟨Int.emod_nonneg s₀ (by omega), Int.emod_lt_of_pos s₀ (by omega)⟩
    have hc : s₀ % 3 = 0 ∨ s₀ % 3 = 1 ∨ s₀ % 3 = 2 := by omega
    rcases hc with h0 | h1 | h2
    · exact h0
    · rw [h1] at hsq; omega
    · rw [h2] at hsq; omega
  rcases Int.dvd_of_emod_eq_zero h3 with ⟨q, hq⟩
  have h3mul : 3 * (s₁ ^ 2 + 3 * q ^ 2) = w := by
    rw [hq] at h; linarith
  have hqeq : s₁ ^ 2 + 3 * q ^ 2 = w / 3 := by omega
  have hw3 : (w / 3) % 3 = 2 := by omega
  exact not_sq_add_three_sq_of_mod_three_eq_two hw3 ⟨s₁, q, hqeq⟩

/-- **Corollary**: NO cyclic 1-bordered 3-twist `WT(2 * k + 1)` exists whenever `(2 * k + 1) % 3 = 2`
(e.g. `WT(71)`, `WT(77)`, `WT(131)`, `WT(155)`). -/
theorem no_cyclic_bordered_3twist_of_mod_three_eq_two
    (k : ℕ) [NeZero k] (hk : (2 * k + 1) % 3 = 2)
    (τ : ZMod (2 * k) ≃+ ZMod (2 * k)) (a b : ZMod (2 * k) → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1) (hpmB : ∀ g, b g = 1 ∨ b g = -1) :
    ¬ ∀ s : ZMod (2 * k), s ≠ 0 →
        pafObs a s + pafObs b s + pafObs b (τ s) + pafObs b (τ (τ s)) = -4 := by
  intro hpaf
  have hex := exists_sq_add_three_mul_sq_of_cyclic_bordered_3twist k τ a b hpmA hpmB hpaf
  exact not_sq_add_three_sq_of_mod_three_eq_two (by omega) hex

/-- **Corollary**: NO cyclic 1-bordered 3-twist `WT(2 * k + 1)` exists whenever `(2 * k + 1) % 9 = 6`
(e.g. `WT(105)` on `ZMod 104`). -/
theorem no_cyclic_bordered_3twist_of_mod_nine_eq_six
    (k : ℕ) [NeZero k] (hk : (2 * k + 1) % 9 = 6)
    (τ : ZMod (2 * k) ≃+ ZMod (2 * k)) (a b : ZMod (2 * k) → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1) (hpmB : ∀ g, b g = 1 ∨ b g = -1) :
    ¬ ∀ s : ZMod (2 * k), s ≠ 0 →
        pafObs a s + pafObs b s + pafObs b (τ s) + pafObs b (τ (τ s)) = -4 := by
  intro hpaf
  have hex := exists_sq_add_three_mul_sq_of_cyclic_bordered_3twist k τ a b hpmA hpmB hpaf
  exact not_sq_add_three_sq_of_mod_nine_eq_six (by omega) hex

/-- Concrete nonexistence of cyclic 1-bordered 3-twist `WT(71)` on `ZMod 70` for ANY `τ`. -/
theorem no_cyclic_bordered_3twist_wt71 (τ : ZMod 70 ≃+ ZMod 70) (a b : ZMod 70 → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1) (hpmB : ∀ g, b g = 1 ∨ b g = -1) :
    ¬ ∀ s : ZMod 70, s ≠ 0 →
        pafObs a s + pafObs b s + pafObs b (τ s) + pafObs b (τ (τ s)) = -4 :=
  no_cyclic_bordered_3twist_of_mod_three_eq_two 35 (by decide) τ a b hpmA hpmB

/-- Concrete nonexistence of cyclic 1-bordered 3-twist `WT(77)` on `ZMod 76` for ANY `τ`
(explaining why our non-cyclic `ZMod 2 × ZMod 2 × ZMod 19` construction was strictly necessary!). -/
theorem no_cyclic_bordered_3twist_wt77 (τ : ZMod 76 ≃+ ZMod 76) (a b : ZMod 76 → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1) (hpmB : ∀ g, b g = 1 ∨ b g = -1) :
    ¬ ∀ s : ZMod 76, s ≠ 0 →
        pafObs a s + pafObs b s + pafObs b (τ s) + pafObs b (τ (τ s)) = -4 :=
  no_cyclic_bordered_3twist_of_mod_three_eq_two 38 (by decide) τ a b hpmA hpmB

/-- Concrete nonexistence of cyclic 1-bordered 3-twist `WT(105)` on `ZMod 104` for ANY `τ`. -/
theorem no_cyclic_bordered_3twist_wt105 (τ : ZMod 104 ≃+ ZMod 104) (a b : ZMod 104 → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1) (hpmB : ∀ g, b g = 1 ∨ b g = -1) :
    ¬ ∀ s : ZMod 104, s ≠ 0 →
        pafObs a s + pafObs b s + pafObs b (τ s) + pafObs b (τ (τ s)) = -4 :=
  no_cyclic_bordered_3twist_of_mod_nine_eq_six 52 (by decide) τ a b hpmA hpmB

end CyclicObstruction

section Z2Compression

variable {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]

/-- Reconstruct a sequence `x : ZMod 2 × H → ℤ` from its `ℤ₂`-compression `(q, y)`. -/
def z2Lift (q y : H → ℤ) : ZMod 2 × H → ℤ :=
  fun ⟨a, u⟩ => if a = 0 then q u + y u else q u - y u

private lemma zmod2_univ : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide

private lemma sum_zmod2 (f : ZMod 2 → ℤ) : ∑ a : ZMod 2, f a = f 0 + f 1 := by
  rw [zmod2_univ, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert

lemma pafObs_z2Lift_zero (q y : H → ℤ) (s : H) :
    pafObs (z2Lift q y) (0, s) = 2 * pafObs q s + 2 * pafObs y s := by
  unfold pafObs
  rw [Fintype.sum_prod_type, sum_zmod2]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [z2Lift, Prod.mk_add_mk, zero_add, add_zero, ↓reduceIte, h10,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

lemma pafObs_z2Lift_one (q y : H → ℤ) (s : H) :
    pafObs (z2Lift q y) (1, s) = 2 * pafObs q s - 2 * pafObs y s := by
  unfold pafObs
  rw [Fintype.sum_prod_type, sum_zmod2]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  simp only [z2Lift, Prod.mk_add_mk, zero_add, add_zero, ↓reduceIte, h10, h11]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  ring

/-- **Exact `ℤ₂`-Compression Equivalence Theorem**:
On `G = ZMod 2 × H`, four `±1` lifts `x_k = z2Lift q_k y_k` satisfy the full `2|H| - 1`
1-bordered `WT(2|H| + 1)` PAF equations iff `(q_k)` and `(y_k)` satisfy the decoupled
Stage-1 (`∑ paf(q_k)(0) = 2|H| - 1`, `∑ paf(q_k)(s) = -2`) and Stage-2 (`∑ paf(y_k)(s) = 0`)
systems on `H`! -/
theorem z2_compression_paf_equiv (q₀ q₁ q₂ q₃ y₀ y₁ y₂ y₃ : H → ℤ)
    (hpm0 : ∀ u, (q₀ u + y₀ u = 1 ∨ q₀ u + y₀ u = -1) ∧ (q₀ u - y₀ u = 1 ∨ q₀ u - y₀ u = -1))
    (hpm1 : ∀ u, (q₁ u + y₁ u = 1 ∨ q₁ u + y₁ u = -1) ∧ (q₁ u - y₁ u = 1 ∨ q₁ u - y₁ u = -1))
    (hpm2 : ∀ u, (q₂ u + y₂ u = 1 ∨ q₂ u + y₂ u = -1) ∧ (q₂ u - y₂ u = 1 ∨ q₂ u - y₂ u = -1))
    (hpm3 : ∀ u, (q₃ u + y₃ u = 1 ∨ q₃ u + y₃ u = -1) ∧ (q₃ u - y₃ u = 1 ∨ q₃ u - y₃ u = -1)) :
    (∀ s : ZMod 2 × H, s ≠ 0 →
      pafObs (z2Lift q₀ y₀) s + pafObs (z2Lift q₁ y₁) s +
      pafObs (z2Lift q₂ y₂) s + pafObs (z2Lift q₃ y₃) s = -4) ↔
    (pafObs q₀ 0 + pafObs q₁ 0 + pafObs q₂ 0 + pafObs q₃ 0 = 2 * (Fintype.card H : ℤ) - 1 ∧
     (∀ s : H, s ≠ 0 → pafObs q₀ s + pafObs q₁ s + pafObs q₂ s + pafObs q₃ s = -2) ∧
     (∀ s : H, s ≠ 0 → pafObs y₀ s + pafObs y₁ s + pafObs y₂ s + pafObs y₃ s = 0)) := by
  have hnorm : ∀ (q y : H → ℤ),
      (∀ u, (q u + y u = 1 ∨ q u + y u = -1) ∧ (q u - y u = 1 ∨ q u - y u = -1)) →
      pafObs q 0 + pafObs y 0 = (Fintype.card H : ℤ) := by
    intro q y hpm
    simp only [pafObs, add_zero, ← Finset.sum_add_distrib]
    have h1 : ∀ u : H, q u * q u + y u * y u = 1 := fun u => by
      rcases hpm u with ⟨ha | ha, hb | hb⟩ <;> nlinarith
    simp [h1]
  have hn0 := hnorm q₀ y₀ hpm0
  have hn1 := hnorm q₁ y₁ hpm1
  have hn2 := hnorm q₂ y₂ hpm2
  have hn3 := hnorm q₃ y₃ hpm3
  constructor
  · intro hall
    have h10 : ((1 : ZMod 2), (0 : H)) ≠ 0 := by
      intro h
      have hfst : (1 : ZMod 2) = 0 := congrArg Prod.fst h
      exact absurd hfst (by decide)
    have h1 := hall (1, 0) h10
    rw [pafObs_z2Lift_one, pafObs_z2Lift_one, pafObs_z2Lift_one, pafObs_z2Lift_one] at h1
    refine ⟨by linarith, ?_, ?_⟩
    · intro s hs
      have h0s : ((0 : ZMod 2), s) ≠ 0 := fun h => hs (congrArg Prod.snd h)
      have h1s : ((1 : ZMod 2), s) ≠ 0 := fun h => hs (congrArg Prod.snd h)
      have e0 := hall (0, s) h0s
      have e1 := hall (1, s) h1s
      rw [pafObs_z2Lift_zero, pafObs_z2Lift_zero, pafObs_z2Lift_zero, pafObs_z2Lift_zero] at e0
      rw [pafObs_z2Lift_one, pafObs_z2Lift_one, pafObs_z2Lift_one, pafObs_z2Lift_one] at e1
      linarith
    · intro s hs
      have h0s : ((0 : ZMod 2), s) ≠ 0 := fun h => hs (congrArg Prod.snd h)
      have h1s : ((1 : ZMod 2), s) ≠ 0 := fun h => hs (congrArg Prod.snd h)
      have e0 := hall (0, s) h0s
      have e1 := hall (1, s) h1s
      rw [pafObs_z2Lift_zero, pafObs_z2Lift_zero, pafObs_z2Lift_zero, pafObs_z2Lift_zero] at e0
      rw [pafObs_z2Lift_one, pafObs_z2Lift_one, pafObs_z2Lift_one, pafObs_z2Lift_one] at e1
      linarith
  · rintro ⟨hq0, hqs, hys⟩ ⟨a, s⟩ has
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · have hs : s ≠ 0 := fun h => has (by simp [h])
      rw [pafObs_z2Lift_zero, pafObs_z2Lift_zero, pafObs_z2Lift_zero, pafObs_z2Lift_zero]
      have eq1 := hqs s hs; have eq2 := hys s hs
      linarith
    · by_cases hs : s = 0
      · subst hs
        rw [pafObs_z2Lift_one, pafObs_z2Lift_one, pafObs_z2Lift_one, pafObs_z2Lift_one]
        linarith
      · rw [pafObs_z2Lift_one, pafObs_z2Lift_one, pafObs_z2Lift_one, pafObs_z2Lift_one]
        have eq1 := hqs s hs; have eq2 := hys s hs
        linarith

end Z2Compression

section PrimeSubgroupObstruction

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Purely integer row-sum squares identity for ANY abelian Near-Williamson quadruple:
if `∑_{k=0}^3 paf(x_k)(s) = 0` for all `s ≠ 0`, then `∑_{k=0}^3 (∑ x_k)^2 = 4 |G|`. -/
theorem sum_sq_row_sums_of_nw
    (x₀ x₁ x₂ x₃ : G → ℤ)
    (hpm0 : ∀ g, x₀ g = 1 ∨ x₀ g = -1)
    (hpm1 : ∀ g, x₁ g = 1 ∨ x₁ g = -1)
    (hpm2 : ∀ g, x₂ g = 1 ∨ x₂ g = -1)
    (hpm3 : ∀ g, x₃ g = 1 ∨ x₃ g = -1)
    (hpaf : ∀ s : G, s ≠ 0 → pafObs x₀ s + pafObs x₁ s + pafObs x₂ s + pafObs x₃ s = 0) :
    (∑ g : G, x₀ g) ^ 2 + (∑ g : G, x₁ g) ^ 2 + (∑ g : G, x₂ g) ^ 2 + (∑ g : G, x₃ g) ^ 2 =
      4 * (Fintype.card G : ℤ) := by
  have h1_pm : ∀ g : G, (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := fun _ => Or.inl rfl
  have h1_add : ∀ g h : G, (1 : ℤ) = (1 : ℤ) * 1 := fun _ _ => by norm_num
  have hF0 := sq_sum_quadChar_mul (χ := fun _ : G => (1 : ℤ)) x₀ h1_pm h1_add
  have hF1 := sq_sum_quadChar_mul (χ := fun _ : G => (1 : ℤ)) x₁ h1_pm h1_add
  have hF2 := sq_sum_quadChar_mul (χ := fun _ : G => (1 : ℤ)) x₂ h1_pm h1_add
  have hF3 := sq_sum_quadChar_mul (χ := fun _ : G => (1 : ℤ)) x₃ h1_pm h1_add
  simp only [one_mul] at hF0 hF1 hF2 hF3
  rw [hF0, hF1, hF2, hF3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hterm : ∀ s : G,
      pafObs x₀ s + pafObs x₁ s + pafObs x₂ s + pafObs x₃ s =
      if s = 0 then 4 * (Fintype.card G : ℤ) else 0 := by
    intro s
    by_cases hs : s = 0
    · subst hs
      simp only [↓reduceIte, pafObs_zero_of_pm1 hpm0, pafObs_zero_of_pm1 hpm1,
        pafObs_zero_of_pm1 hpm2, pafObs_zero_of_pm1 hpm3]
      ring
    · simp only [hs, ↓reduceIte, hpaf s hs]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (0 : G), if_pos (Finset.mem_univ 0)]

/-- **Orbit-Sum Congruence Lemma**: If a finite group `H` of odd order acts on a finite abelian
group `G` of odd order, fixing `0` and acting freely on `G \ {0}`, then EVERY `H`-invariant
`±1` sequence `x : G → ℤ` satisfies `∃ k : ℤ, ∑ g : G, x g = x 0 + 2 * |H| * k`. -/
theorem row_sum_cong_of_free_odd_action
    {H : Type*} [Group H] [Fintype H]
    (act : H → G → G)
    (hact_one : ∀ g, act 1 g = g)
    (hact_mul : ∀ h₁ h₂ g, act (h₁ * h₂) g = act h₁ (act h₂ g))
    (hact_zero : ∀ h, act h 0 = 0)
    (hact_free : ∀ g, g ≠ 0 → ∀ h₁ h₂, act h₁ g = act h₂ g → h₁ = h₂)
    (hG_odd : Odd (Fintype.card G))
    (hH_odd : Odd (Fintype.card H))
    (x : G → ℤ)
    (hpm : ∀ g, x g = 1 ∨ x g = -1)
    (hinv : ∀ h g, x (act h g) = x g) :
    ∃ k : ℤ, ∑ g : G, x g = x 0 + 2 * (Fintype.card H : ℤ) * k := by
  classical
  let s : Setoid G :=
    { r := fun g₁ g₂ => ∃ h : H, act h g₁ = g₂
      iseqv :=
        { refl := fun g => ⟨1, hact_one g⟩
          symm := fun {g₁ g₂} ⟨h, hh⟩ => ⟨h⁻¹, by rw [← hh, ← hact_mul, inv_mul_cancel, hact_one]⟩
          trans := fun {g₁ g₂ g₃} ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ =>
            ⟨h₂ * h₁, by rw [hact_mul, hh₁, hh₂]⟩ } }
  let S : Finset G := Finset.univ.erase (0 : G)
  let Q : Finset (Quotient s) := S.image (Quotient.mk s)
  have hsplit : ∑ g : G, x g = x 0 + ∑ g ∈ S, x g := by
    rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ 0)]
  have hfiber_eq : ∀ g₀ ∈ S,
      S.filter (fun g => Quotient.mk s g = Quotient.mk s g₀) =
      Finset.univ.image (fun h : H => act h g₀) := by
    intro g₀ hg₀
    have hg₀_ne : g₀ ≠ 0 := (Finset.mem_erase.mp hg₀).1
    ext g
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, S, Finset.mem_erase]
    constructor
    · rintro ⟨_, hq⟩
      have hr : s.r g g₀ := Quotient.exact hq
      rcases hr with ⟨h, hh⟩
      exact ⟨h⁻¹, by rw [← hh, ← hact_mul, inv_mul_cancel, hact_one]⟩
    · rintro ⟨h, rfl⟩
      refine ⟨⟨?_, trivial⟩, Quotient.sound ⟨h⁻¹, by rw [← hact_mul, inv_mul_cancel, hact_one]⟩⟩
      intro h0
      have h0' : act h g₀ = act h 0 := by rw [h0, hact_zero]
      have h1 : g₀ = 0 := by
        have := congrArg (act h⁻¹) h0'
        rwa [← hact_mul, ← hact_mul, inv_mul_cancel, hact_one, hact_one] at this
      exact hg₀_ne h1
  have hfiber_card : ∀ q ∈ Q,
      (S.filter (fun g => Quotient.mk s g = q)).card = Fintype.card H := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨g₀, hg₀, rfl⟩
    rw [hfiber_eq g₀ hg₀, Finset.card_image_of_injective _ (hact_free g₀ (Finset.mem_erase.mp hg₀).1),
      Finset.card_univ]
  have hS_card : S.card = Q.card * Fintype.card H := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk s) (s := S) (t := Q)
      (fun g hg => Finset.mem_image_of_mem _ hg)
    rw [h1, Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
  have hS_even : Even S.card := by
    have hcard : S.card = Fintype.card G - 1 := by
      simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : G))]
    rw [hcard]
    rcases hG_odd with ⟨m, hm⟩
    exact ⟨m, by omega⟩
  have hQ_even : Even Q.card := by
    rw [hS_card] at hS_even
    rcases hS_even with ⟨a, ha⟩
    rcases hH_odd with ⟨b, hb⟩
    by_contra hodd
    have hQo : Odd Q.card := Nat.not_even_iff_odd.mp hodd
    rcases hQo with ⟨c, hc⟩
    have hmul : (2 * c + 1) * (2 * b + 1) = 2 * (2 * c * b + c + b) + 1 := by ring
    rw [hc, hb, hmul] at ha
    omega
  -- Choose a representative function `rep : Quotient s → G` on `Q`
  have hrep_ex : ∀ q ∈ Q, ∃ g₀ ∈ S, Quotient.mk s g₀ = q := by
    intro q hq; exact Finset.mem_image.mp hq
  let rep : Quotient s → G := fun q =>
    if hq : q ∈ Q then (hrep_ex q hq).choose else 0
  have hrep_mem : ∀ q ∈ Q, rep q ∈ S := fun q hq => by
    simp only [rep, dif_pos hq]; exact (hrep_ex q hq).choose_spec.1
  have hrep_mk : ∀ q ∈ Q, Quotient.mk s (rep q) = q := fun q hq => by
    simp only [rep, dif_pos hq]; exact (hrep_ex q hq).choose_spec.2
  have hsum_S : ∑ g ∈ S, x g = (Fintype.card H : ℤ) * ∑ q ∈ Q, x (rep q) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk s) (t := Q)
      (fun g hg => Finset.mem_image_of_mem _ hg)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hg₀ := hrep_mem q hq
    have hmk := hrep_mk q hq
    conv_lhs => rw [← hmk]
    rw [hfiber_eq (rep q) hg₀,
      Finset.sum_image (fun a _ b _ hab => hact_free (rep q) (Finset.mem_erase.mp hg₀).1 a b hab)]
    have hconst : ∀ h : H, x (act h (rep q)) = x (rep q) := fun h => hinv h (rep q)
    simp [hconst]
  have hsum_Q_even : 2 ∣ ∑ q ∈ Q, x (rep q) := by
    have hsub : 2 ∣ ∑ q ∈ Q, (x (rep q) - 1) := by
      refine Finset.dvd_sum fun q _ => ?_
      rcases hpm (rep q) with h | h <;> simp [h]
    have hQ2 : (2 : ℤ) ∣ (Q.card : ℤ) := by
      rcases hQ_even with ⟨c, hc⟩
      exact ⟨(c : ℤ), by omega⟩
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsub
    have hadd := dvd_add hsub hQ2
    simpa using hadd
  rcases hsum_Q_even with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  rw [hsplit, hsum_S, hk]
  ring

/-- **Prime-Subgroup / Free-Action 4-Squares Obstruction Theorem for `NW(G)`**:
If an odd-order group `H` of order `d` acts on an odd-order finite abelian group `G` of order
`w > 1` fixing `0` and acting freely on `G \ {0}`, and `(2 * d - 1)^2 + 3 > 4 * w`, then
NO `H`-invariant Near-Williamson quadruple `(x₀, x₁, x₂, x₃)` can exist on `G`! -/
theorem no_invariant_nw_of_free_odd_action_bound
    {H : Type*} [Group H] [Fintype H]
    (act : H → G → G)
    (hact_one : ∀ g, act 1 g = g)
    (hact_mul : ∀ h₁ h₂ g, act (h₁ * h₂) g = act h₁ (act h₂ g))
    (hact_zero : ∀ h, act h 0 = 0)
    (hact_free : ∀ g, g ≠ 0 → ∀ h₁ h₂, act h₁ g = act h₂ g → h₁ = h₂)
    (hG_odd : Odd (Fintype.card G))
    (hG_gt1 : 1 < Fintype.card G)
    (hH_odd : Odd (Fintype.card H))
    (hbound : (2 * (Fintype.card H : ℤ) - 1) ^ 2 + 3 > 4 * (Fintype.card G : ℤ))
    (x₀ x₁ x₂ x₃ : G → ℤ)
    (hpm0 : ∀ g, x₀ g = 1 ∨ x₀ g = -1)
    (hpm1 : ∀ g, x₁ g = 1 ∨ x₁ g = -1)
    (hpm2 : ∀ g, x₂ g = 1 ∨ x₂ g = -1)
    (hpm3 : ∀ g, x₃ g = 1 ∨ x₃ g = -1)
    (hinv0 : ∀ h g, x₀ (act h g) = x₀ g)
    (hinv1 : ∀ h g, x₁ (act h g) = x₁ g)
    (hinv2 : ∀ h g, x₂ (act h g) = x₂ g)
    (hinv3 : ∀ h g, x₃ (act h g) = x₃ g) :
    ¬ ∀ s : G, s ≠ 0 → pafObs x₀ s + pafObs x₁ s + pafObs x₂ s + pafObs x₃ s = 0 := by
  intro hpaf
  have hsum4 := sum_sq_row_sums_of_nw x₀ x₁ x₂ x₃ hpm0 hpm1 hpm2 hpm3 hpaf
  rcases row_sum_cong_of_free_odd_action act hact_one hact_mul hact_zero hact_free
      hG_odd hH_odd x₀ hpm0 hinv0 with ⟨k₀, hk₀⟩
  rcases row_sum_cong_of_free_odd_action act hact_one hact_mul hact_zero hact_free
      hG_odd hH_odd x₁ hpm1 hinv1 with ⟨k₁, hk₁⟩
  rcases row_sum_cong_of_free_odd_action act hact_one hact_mul hact_zero hact_free
      hG_odd hH_odd x₂ hpm2 hinv2 with ⟨k₂, hk₂⟩
  rcases row_sum_cong_of_free_odd_action act hact_one hact_mul hact_zero hact_free
      hG_odd hH_odd x₃ hpm3 hinv3 with ⟨k₃, hk₃⟩
  set d : ℤ := (Fintype.card H : ℤ)
  have hd_pos : 1 ≤ d := by
    have : 0 < Fintype.card H := Fintype.card_pos_iff.mpr ⟨1⟩
    omega
  have hsq_ge1 : ∀ (e k : ℤ), (e = 1 ∨ e = -1) → 1 ≤ (e + 2 * d * k) ^ 2 := by
    intro e k he
    have hne : e + 2 * d * k ≠ 0 := by
      intro hz
      have h2 : (2 : ℤ) ∣ e := ⟨-(d * k), by linarith⟩
      rcases he with rfl | rfl <;> omega
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have hsq_big : ∀ (e k : ℤ), (e = 1 ∨ e = -1) → k ≠ 0 → (2 * d - 1) ^ 2 ≤ (e + 2 * d * k) ^ 2 := by
    intro e k he hk
    have habs : 2 * d - 1 ≤ |e + 2 * d * k| := by
      rcases he with rfl | rfl
      · rcases lt_or_gt_of_ne hk with hneg | hpos
        · have : 1 + 2 * d * k ≤ -(2 * d - 1) := by nlinarith
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : 2 * d - 1 ≤ 1 + 2 * d * k := by nlinarith
          rw [abs_of_nonneg (by linarith)]; linarith
      · rcases lt_or_gt_of_ne hk with hneg | hpos
        · have : -1 + 2 * d * k ≤ -(2 * d - 1) := by nlinarith
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : 2 * d - 1 ≤ -1 + 2 * d * k := by nlinarith
          rw [abs_of_nonneg (by linarith)]; linarith
    have hnn : 0 ≤ 2 * d - 1 := by omega
    have hsq := mul_self_le_mul_self hnn habs
    simpa [sq, abs_mul_abs_self] using hsq
  rw [hk₀, hk₁, hk₂, hk₃] at hsum4
  have h0 := hsq_ge1 (x₀ 0) k₀ (hpm0 0)
  have h1 := hsq_ge1 (x₁ 0) k₁ (hpm1 0)
  have h2 := hsq_ge1 (x₂ 0) k₂ (hpm2 0)
  have h3 := hsq_ge1 (x₃ 0) k₃ (hpm3 0)
  by_cases hkz : k₀ = 0 ∧ k₁ = 0 ∧ k₂ = 0 ∧ k₃ = 0
  · rcases hkz with ⟨rfl, rfl, rfl, rfl⟩
    have e0 : (x₀ 0) ^ 2 = 1 := by rcases hpm0 0 with h | h <;> simp [h]
    have e1 : (x₁ 0) ^ 2 = 1 := by rcases hpm1 0 with h | h <;> simp [h]
    have e2 : (x₂ 0) ^ 2 = 1 := by rcases hpm2 0 with h | h <;> simp [h]
    have e3 : (x₃ 0) ^ 2 = 1 := by rcases hpm3 0 with h | h <;> simp [h]
    simp only [mul_zero, add_zero, e0, e1, e2, e3] at hsum4
    omega
  · push Not at hkz
    by_cases hk0 : k₀ ≠ 0
    · have hb := hsq_big (x₀ 0) k₀ (hpm0 0) hk0; linarith
    · push Not at hk0
      by_cases hk1 : k₁ ≠ 0
      · have hb := hsq_big (x₁ 0) k₁ (hpm1 0) hk1; linarith
      · push Not at hk1
        by_cases hk2 : k₂ ≠ 0
        · have hb := hsq_big (x₂ 0) k₂ (hpm2 0) hk2; linarith
        · push Not at hk2
          have hk3 : k₃ ≠ 0 := hkz hk0 hk1 hk2
          have hb := hsq_big (x₃ 0) k₃ (hpm3 0) hk3; linarith

/-- **Concrete Prime-Subgroup Corollary (`ZMod p`)**:
For ANY odd prime `p` and ANY odd-order multiplicative subgroup `H ≤ (ZMod p)ˣ` with
`(2 * |H| - 1)^2 + 3 > 4 * p`, NO `H`-invariant Near-Williamson quadruple `NW(p)` exists!
(In particular, rules out EVERY nontrivial odd subgroup of EVERY safe prime `p = 2q + 1 ≥ 11`,
as well as `d = 13` on `p = 131`, `d = 19` on `p = 191`, `d = 37` on `p = 223`, `d = 31` on `p = 311`!) -/
theorem no_subgroup_nw_zmod_prime
    (p : ℕ) [Fact p.Prime] (hp_odd : Odd p)
    (H : Subgroup (ZMod p)ˣ) [Fintype H] (hH_odd : Odd (Fintype.card H))
    (hbound : (2 * (Fintype.card H : ℤ) - 1) ^ 2 + 3 > 4 * (p : ℤ))
    (x₀ x₁ x₂ x₃ : ZMod p → ℤ)
    (hpm0 : ∀ g, x₀ g = 1 ∨ x₀ g = -1)
    (hpm1 : ∀ g, x₁ g = 1 ∨ x₁ g = -1)
    (hpm2 : ∀ g, x₂ g = 1 ∨ x₂ g = -1)
    (hpm3 : ∀ g, x₃ g = 1 ∨ x₃ g = -1)
    (hinv0 : ∀ h : H, ∀ g, x₀ ((h.1 : ZMod p) * g) = x₀ g)
    (hinv1 : ∀ h : H, ∀ g, x₁ ((h.1 : ZMod p) * g) = x₁ g)
    (hinv2 : ∀ h : H, ∀ g, x₂ ((h.1 : ZMod p) * g) = x₂ g)
    (hinv3 : ∀ h : H, ∀ g, x₃ ((h.1 : ZMod p) * g) = x₃ g) :
    ¬ ∀ s : ZMod p, s ≠ 0 → pafObs x₀ s + pafObs x₁ s + pafObs x₂ s + pafObs x₃ s = 0 := by
  have hp_gt1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hact_one : ∀ g : ZMod p, ((1 : H).1 : ZMod p) * g = g := fun g => by simp
  have hact_mul : ∀ h₁ h₂ : H, ∀ g : ZMod p,
      (((h₁ * h₂ : H).1 : ZMod p)) * g = (h₁.1 : ZMod p) * ((h₂.1 : ZMod p) * g) := by
    intro h₁ h₂ g; simp [mul_assoc]
  have hact_zero : ∀ h : H, (h.1 : ZMod p) * 0 = 0 := fun h => mul_zero _
  have hact_free : ∀ g : ZMod p, g ≠ 0 → ∀ h₁ h₂ : H,
      (h₁.1 : ZMod p) * g = (h₂.1 : ZMod p) * g → h₁ = h₂ := by
    intro g hg h₁ h₂ heq
    have hval : (h₁.1 : ZMod p) = (h₂.1 : ZMod p) := mul_right_cancel₀ hg heq
    exact Subtype.ext (Units.ext hval)
  exact no_invariant_nw_of_free_odd_action_bound
    (fun (h : H) (g : ZMod p) => (h.1 : ZMod p) * g)
    hact_one hact_mul hact_zero hact_free
    (by simpa [ZMod.card] using hp_odd)
    (by simpa [ZMod.card] using hp_gt1)
    hH_odd
    (by simpa [ZMod.card] using hbound)
    x₀ x₁ x₂ x₃ hpm0 hpm1 hpm2 hpm3 hinv0 hinv1 hinv2 hinv3

end PrimeSubgroupObstruction

end NeonHad
