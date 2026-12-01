import FormalConjectures.Wikipedia.Hadamard

/-!
# Machine-Checked Near-Williamson `NW(151)` → Symmetric `WT(151)` and `H(604)`

Independent Neon lane (`N:\Lean\hadamard\neon\`), advancing `H2` of `Hadamard.HadamardConjecture.R4`.

Main machine-checked theorems (zero `sorry`, zero `native_decide`, standard axioms only):
- `NeonHad.wt151_exists`: Existence of a symmetric Williamson-type quadruple `WT(151)` on `Fin 151`,
  built from an order-5 subgroup (`H = ⟨8⟩ ≤ (ZMod 151)ˣ`) Near-Williamson quadruple on `ZMod 151`
  (`x₀` asymmetric `antiCirc`, `x₁, x₂, x₃` symmetric `grpCirc`, row sums `[-19, 9, 9, -9]`,
  `(-19)² + 9² + 9² + (-9)² = 604 = 4 · 151`).
- `NeonHad.hadamard_604_exists`: Existence of a real Hadamard matrix of order `604 = 4 · 151`.
-/

set_option linter.style.moduleDocstring false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace NeonHad

/-- Williamson-type quadruple `WT(w)` matching `H2` of `Hadamard.HadamardConjecture.R4`. -/
def IsWilliamsonType151 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Matrix ι ι ℤ) : Prop :=
  (∀ i j, (A i j = 1 ∨ A i j = -1) ∧ (B i j = 1 ∨ B i j = -1) ∧
          (C i j = 1 ∨ C i j = -1) ∧ (D i j = 1 ∨ D i j = -1)) ∧
  A * Bᵀ = B * Aᵀ ∧ A * Cᵀ = C * Aᵀ ∧ A * Dᵀ = D * Aᵀ ∧
  B * Cᵀ = C * Bᵀ ∧ B * Dᵀ = D * Bᵀ ∧ C * Dᵀ = D * Cᵀ ∧
  A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * (Fintype.card ι : ℤ)) • (1 : Matrix ι ι ℤ)

private theorem IsWilliamsonType151.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A B C D : Matrix ι ι ℤ}
    (h : IsWilliamsonType151 A B C D) (e : κ ≃ ι) :
    IsWilliamsonType151 (A.submatrix e e) (B.submatrix e e) (C.submatrix e e) (D.submatrix e e) := by
  rcases h with ⟨hpm, hAB, hAC, hAD, hBC, hBD, hCD, hsum⟩
  have hcard : Fintype.card κ = Fintype.card ι := Fintype.card_congr e
  have comm : ∀ {X Y : Matrix ι ι ℤ}, X * Yᵀ = Y * Xᵀ →
      X.submatrix e e * (Y.submatrix e e)ᵀ = Y.submatrix e e * (X.submatrix e e)ᵀ := by
    intro X Y hXY
    rw [Matrix.transpose_submatrix, Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hXY]
  refine ⟨fun i j => hpm (e i) (e j), comm hAB, comm hAC, comm hAD, comm hBC, comm hBD, comm hCD, ?_⟩
  ext i j
  have hS := congr_fun (congr_fun hsum (e i)) (e j)
  simp only [Matrix.add_apply, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    e.injective.eq_iff, hcard] at hS ⊢
  exact hS

section NWCore

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private def antiCirc151 (x : G → ℤ) : Matrix G G ℤ := Matrix.of fun u v => x (u + v)
private def grpCirc151 (x : G → ℤ) : Matrix G G ℤ := Matrix.of fun u v => x (v - u)
private def paf151 (x : G → ℤ) (s : G) : ℤ := ∑ g : G, x g * x (g + s)

private lemma antiCirc151_T (x : G → ℤ) : (antiCirc151 x)ᵀ = antiCirc151 x := by
  ext u v; simp [antiCirc151, add_comm]

private lemma grpCirc151_T {x : G → ℤ} (hx : ∀ g, x (-g) = x g) : (grpCirc151 x)ᵀ = grpCirc151 x := by
  ext u v; simp only [Matrix.transpose_apply, grpCirc151, Matrix.of_apply]
  rw [← hx (v - u), neg_sub]

private lemma anti_grp_comm (a b : G → ℤ) (hb : ∀ g, b (-g) = b g) :
    antiCirc151 a * grpCirc151 b = grpCirc151 b * antiCirc151 a := by
  ext u v
  simp only [Matrix.mul_apply, antiCirc151, grpCirc151, Matrix.of_apply]
  rw [← Equiv.sum_comp (Equiv.addRight (v - u))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change a (u + (k + (v - u))) * b (v - (k + (v - u))) = b (k - u) * a (k + v)
  have h1 : u + (k + (v - u)) = k + v := by abel
  have h2 : v - (k + (v - u)) = -(k - u) := by abel
  rw [h1, h2, hb (k - u), mul_comm]

private lemma grp_grp_comm (a b : G → ℤ) :
    grpCirc151 a * grpCirc151 b = grpCirc151 b * grpCirc151 a := by
  ext u v
  simp only [Matrix.mul_apply, grpCirc151, Matrix.of_apply]
  rw [← Equiv.sum_comp (Equiv.subLeft (u + v))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change a ((u + v - k) - u) * b (v - (u + v - k)) = b (k - u) * a (v - k)
  have h1 : u + v - k - u = v - k := by abel
  have h2 : v - (u + v - k) = k - u := by abel
  rw [h1, h2, mul_comm]

private lemma anti_sq (a : G → ℤ) (u v : G) :
    (antiCirc151 a * (antiCirc151 a)ᵀ) u v = paf151 a (v - u) := by
  rw [antiCirc151_T]
  simp only [Matrix.mul_apply, antiCirc151, Matrix.of_apply, paf151]
  rw [← Equiv.sum_comp (Equiv.addLeft (-u))]
  refine Finset.sum_congr rfl fun g _ => ?_
  change a (u + (-u + g)) * a (-u + g + v) = a g * a (g + (v - u))
  have h1 : u + (-u + g) = g := by abel
  have h2 : -u + g + v = g + (v - u) := by abel
  rw [h1, h2]

private lemma grp_sq {b : G → ℤ} (hb : ∀ g, b (-g) = b g) (u v : G) :
    (grpCirc151 b * (grpCirc151 b)ᵀ) u v = paf151 b (v - u) := by
  rw [grpCirc151_T hb]
  simp only [Matrix.mul_apply, grpCirc151, Matrix.of_apply, paf151]
  rw [← Equiv.sum_comp (Equiv.subLeft u)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change b ((u - g) - u) * b (v - (u - g)) = b g * b (g + (v - u))
  have h1 : u - g - u = -g := by abel
  have h2 : v - (u - g) = g + (v - u) := by abel
  rw [h1, h2, hb g]

private lemma paf151_zero {x : G → ℤ} (hx : ∀ g, x g = 1 ∨ x g = -1) :
    paf151 x 0 = (Fintype.card G : ℤ) := by
  simp only [paf151, add_zero]
  have hsq : ∀ g : G, x g * x g = 1 := fun g => by rcases hx g with h | h <;> simp [h]
  simp [hsq]

private lemma paf151_neg (x : G → ℤ) (s : G) : paf151 x (-s) = paf151 x s := by
  simp only [paf151]
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change x (g + s) * x (g + s + -s) = x g * x (g + s)
  have h : g + s + -s = g := by abel
  rw [h, mul_comm]

private lemma paf151_comp_addEquiv (x : G → ℤ) (τ : G ≃+ G) (s : G) :
    paf151 (fun g => x (τ g)) s = paf151 x (τ s) := by
  simp only [paf151, map_add]
  exact Equiv.sum_comp τ.toEquiv (fun g => x g * x (g + τ s))

private theorem wt_of_nw (x₀ x₁ x₂ x₃ : G → ℤ)
    (hpm0 : ∀ g, x₀ g = 1 ∨ x₀ g = -1) (hpm1 : ∀ g, x₁ g = 1 ∨ x₁ g = -1)
    (hpm2 : ∀ g, x₂ g = 1 ∨ x₂ g = -1) (hpm3 : ∀ g, x₃ g = 1 ∨ x₃ g = -1)
    (hsym1 : ∀ g, x₁ (-g) = x₁ g) (hsym2 : ∀ g, x₂ (-g) = x₂ g) (hsym3 : ∀ g, x₃ (-g) = x₃ g)
    (hpaf : ∀ s : G, s ≠ 0 → paf151 x₀ s + paf151 x₁ s + paf151 x₂ s + paf151 x₃ s = 0) :
    IsWilliamsonType151 (antiCirc151 x₀) (grpCirc151 x₁) (grpCirc151 x₂) (grpCirc151 x₃) := by
  refine ⟨fun i j => ⟨hpm0 _, hpm1 _, hpm2 _, hpm3 _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [grpCirc151_T hsym1, antiCirc151_T]; exact anti_grp_comm x₀ x₁ hsym1
  · rw [grpCirc151_T hsym2, antiCirc151_T]; exact anti_grp_comm x₀ x₂ hsym2
  · rw [grpCirc151_T hsym3, antiCirc151_T]; exact anti_grp_comm x₀ x₃ hsym3
  · rw [grpCirc151_T hsym2, grpCirc151_T hsym1]; exact grp_grp_comm x₁ x₂
  · rw [grpCirc151_T hsym3, grpCirc151_T hsym1]; exact grp_grp_comm x₁ x₃
  · rw [grpCirc151_T hsym3, grpCirc151_T hsym2]; exact grp_grp_comm x₂ x₃
  · ext u v
    simp only [Matrix.add_apply, anti_sq, grp_sq hsym1, grp_sq hsym2, grp_sq hsym3,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      simp only [sub_self, ↓reduceIte, mul_one, paf151_zero hpm0, paf151_zero hpm1,
        paf151_zero hpm2, paf151_zero hpm3]
      ring
    · have hne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
      simp only [huv, ↓reduceIte, mul_zero]
      exact hpaf (v - u) hne

end NWCore

/-! ### Williamson Array Theorem (`WT(w) → Hadamard(4w)`) -/

private lemma abs_eq_rpow_half_151 {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

private def williamsonArr151 {ι : Type*} (A B C D : Matrix ι ι ℤ) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) ℤ :=
  Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ =>
    match r, c with
    | 0, 0 => A i j | 0, 1 => B i j | 0, 2 => C i j | 0, 3 => D i j
    | 1, 0 => -B i j | 1, 1 => A i j | 1, 2 => -D i j | 1, 3 => C i j
    | 2, 0 => -C i j | 2, 1 => D i j | 2, 2 => A i j | 2, 3 => -B i j
    | 3, 0 => -D i j | 3, 1 => -C i j | 3, 2 => B i j | 3, 3 => A i j

private theorem hadamard_of_wt151 {w : ℕ} {A B C D : Matrix (Fin w) (Fin w) ℤ}
    (hWT : IsWilliamsonType151 A B C D) :
    ∃ H : Matrix (Fin (4 * w)) (Fin (4 * w)) ℝ, Hadamard.IsHadamard H := by
  rcases hWT with ⟨hpm, hAB, hAC, hAD, hBC, hBD, hCD, hsum⟩
  let M := williamsonArr151 A B C D
  have hM_pm : ∀ p q, M p q = 1 ∨ M p q = -1 := by
    have neg_pm : ∀ {x : ℤ}, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
      intro x hx; rcases hx with h | h <;> simp [h]
    rintro ⟨r, i⟩ ⟨c, j⟩
    rcases hpm i j with ⟨hA, hB, hC, hD⟩
    fin_cases r <;> fin_cases c <;> simp only [M, williamsonArr151, Matrix.of_apply] <;>
      first | exact hA | exact hB | exact hC | exact hD
            | exact neg_pm hA | exact neg_pm hB | exact neg_pm hC | exact neg_pm hD
  have hM_gram : M * Mᵀ = ((4 * w : ℕ) : ℤ) • (1 : Matrix (Fin 4 × Fin w) (Fin 4 × Fin w) ℤ) := by
    ext ⟨r₁, i⟩ ⟨r₂, j⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_four,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, Nat.cast_mul, Nat.cast_ofNat]
    have eAB := congr_fun (congr_fun hAB i) j
    have eAC := congr_fun (congr_fun hAC i) j
    have eAD := congr_fun (congr_fun hAD i) j
    have eBC := congr_fun (congr_fun hBC i) j
    have eBD := congr_fun (congr_fun hBD i) j
    have eCD := congr_fun (congr_fun hCD i) j
    have esum := congr_fun (congr_fun hsum i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fintype.card_fin] at eAB eAC eAD eBC eBD eCD esum
    fin_cases r₁ <;> fin_cases r₂ <;>
      simp [M, williamsonArr151, Finset.sum_neg_distrib] <;>
      (try split_ifs at esum ⊢) <;> linarith
  let e : Fin (4 * w) ≃ Fin 4 × Fin w := finProdFinEquiv.symm
  let Z : Matrix (Fin (4 * w)) (Fin (4 * w)) ℤ := M.submatrix e e
  have hZ_pm : ∀ i j, Z i j = 1 ∨ Z i j = -1 := fun i j => hM_pm (e i) (e j)
  have hZ_gram : Z * Zᵀ = ((4 * w : ℕ) : ℤ) • (1 : Matrix (Fin (4 * w)) (Fin (4 * w)) ℤ) := by
    dsimp only [Z]
    rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hM_gram]
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.injective.eq_iff]
  let H : Matrix (Fin (4 * w)) (Fin (4 * w)) ℝ := (Int.castRingHom ℝ).mapMatrix Zᵀ
  refine ⟨H, ?_, ?_⟩
  · intro i j
    rcases hZ_pm j i with h | h <;> simp [H, h]
  · apply abs_eq_rpow_half_151
    have hd := congrArg Matrix.det hZ_gram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    have hHdet : H.det = (Z.det : ℝ) := by
      dsimp only [H]
      rw [← RingHom.map_det, Matrix.det_transpose]
      rfl
    rw [hHdet, sq]
    exact_mod_cast hd

/-! ### Explicit `NW(151)` Witness on `ZMod 151` (`H = ⟨8⟩`, order 5) -/

/-- Order-5 additive automorphism `x ↦ 8 * x` on `ZMod 151` (inverse `x ↦ 19 * x`). -/
private def mul8_151 : ZMod 151 ≃+ ZMod 151 where
  toFun x := 8 * x
  invFun x := 19 * x
  left_inv x := by
    dsimp only
    have h : (19 : ZMod 151) * 8 = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  right_inv x := by
    dsimp only
    have h : (8 : ZMod 151) * 19 = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  map_add' x y := mul_add 8 x y

private def isPos151_0 : ℕ → Bool
  | 0 | 3 | 7 | 10 | 11 | 14 | 22 | 24 | 25 | 26 | 27 | 28 | 30 | 35 | 36
  | 37 | 39 | 41 | 45 | 46 | 49 | 51 | 56 | 57 | 58 | 60 | 61 | 63 | 65 | 66
  | 67 | 69 | 71 | 73 | 75 | 79 | 80 | 83 | 88 | 89 | 90 | 93 | 99 | 100 | 102
  | 103 | 106 | 108 | 109 | 111 | 112 | 115 | 116 | 117 | 119 | 126 | 129 | 131 | 133 | 137
  | 140 | 141 | 142 | 145 | 146 | 147 => true
  | _ => false

private def isPos151_1 : ℕ → Bool
  | 1 | 3 | 5 | 6 | 7 | 8 | 10 | 12 | 13 | 14 | 18 | 19 | 24 | 26 | 27
  | 30 | 34 | 36 | 37 | 39 | 40 | 41 | 42 | 43 | 47 | 48 | 52 | 55 | 56 | 57
  | 59 | 60 | 62 | 64 | 65 | 67 | 68 | 69 | 71 | 74 | 77 | 80 | 82 | 83 | 84
  | 86 | 87 | 89 | 91 | 92 | 94 | 95 | 96 | 99 | 103 | 104 | 108 | 109 | 110 | 111
  | 112 | 114 | 115 | 117 | 121 | 124 | 125 | 127 | 132 | 133 | 137 | 138 | 139 | 141 | 143
  | 144 | 145 | 146 | 148 | 150 => true
  | _ => false

private def isPos151_2 : ℕ → Bool
  | 2 | 3 | 6 | 9 | 10 | 11 | 14 | 16 | 20 | 22 | 23 | 24 | 25 | 26 | 28
  | 30 | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 41 | 42 | 43 | 45 | 48 | 49 | 51
  | 52 | 57 | 58 | 61 | 62 | 63 | 69 | 71 | 72 | 73 | 78 | 79 | 80 | 82 | 88
  | 89 | 90 | 93 | 94 | 99 | 100 | 102 | 103 | 106 | 108 | 109 | 110 | 112 | 113 | 114
  | 115 | 116 | 117 | 118 | 121 | 123 | 125 | 126 | 127 | 128 | 129 | 131 | 135 | 137 | 140
  | 141 | 142 | 145 | 148 | 149 => true
  | _ => false

private def isPos151_3 : ℕ → Bool
  | 0 | 1 | 3 | 6 | 8 | 11 | 19 | 24 | 26 | 27 | 29 | 30 | 34 | 37 | 41
  | 42 | 43 | 44 | 45 | 48 | 50 | 51 | 52 | 53 | 57 | 58 | 59 | 60 | 62 | 63
  | 64 | 65 | 67 | 68 | 69 | 70 | 81 | 82 | 83 | 84 | 86 | 87 | 88 | 89 | 91
  | 92 | 93 | 94 | 98 | 99 | 100 | 101 | 103 | 106 | 107 | 108 | 109 | 110 | 114 | 117
  | 121 | 122 | 124 | 125 | 127 | 132 | 140 | 143 | 145 | 148 | 150 => true
  | _ => false

private def nw151_bit (f : ℕ → Bool) (k : ℕ) : ℤ := if f k then 1 else -1
private def nw151_0 (g : ZMod 151) : ℤ := nw151_bit isPos151_0 g.val
private def nw151_1 (g : ZMod 151) : ℤ := nw151_bit isPos151_1 g.val
private def nw151_2 (g : ZMod 151) : ℤ := nw151_bit isPos151_2 g.val
private def nw151_3 (g : ZMod 151) : ℤ := nw151_bit isPos151_3 g.val

private lemma nw151_pm (f : ℕ → Bool) (g : ZMod 151) :
    nw151_bit f g.val = 1 ∨ nw151_bit f g.val = -1 := by
  unfold nw151_bit; split_ifs <;> simp

set_option maxRecDepth 4096 in
private lemma nw151_1_sym (g : ZMod 151) : nw151_1 (-g) = nw151_1 g := by decide +revert
set_option maxRecDepth 4096 in
private lemma nw151_2_sym (g : ZMod 151) : nw151_2 (-g) = nw151_2 g := by decide +revert
set_option maxRecDepth 4096 in
private lemma nw151_3_sym (g : ZMod 151) : nw151_3 (-g) = nw151_3 g := by decide +revert

set_option maxRecDepth 4096 in
private lemma nw151_0_mul8 (g : ZMod 151) : nw151_0 (mul8_151 g) = nw151_0 g := by decide +revert
set_option maxRecDepth 4096 in
private lemma nw151_1_mul8 (g : ZMod 151) : nw151_1 (mul8_151 g) = nw151_1 g := by decide +revert
set_option maxRecDepth 4096 in
private lemma nw151_2_mul8 (g : ZMod 151) : nw151_2 (mul8_151 g) = nw151_2 g := by decide +revert
set_option maxRecDepth 4096 in
private lemma nw151_3_mul8 (g : ZMod 151) : nw151_3 (mul8_151 g) = nw151_3 g := by decide +revert

private def countEqLoop (f : ℕ → Bool) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countEqLoop f s n + if f n == f ((n + s) % 151) then 1 else 0

private lemma sum_fin_eq_countEq (f : ℕ → Bool) (s : ℕ) :
    ∀ n : ℕ, (∑ k : Fin n, nw151_bit f k.val * nw151_bit f ((k.val + s) % 151)) =
      2 * (countEqLoop f s n : ℤ) - (n : ℤ)
  | 0 => by simp [countEqLoop]
  | n + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, countEqLoop]
      rw [sum_fin_eq_countEq f s n]
      unfold nw151_bit
      cases f n <;> cases f ((n + s) % 151) <;> simp <;> ring

private lemma paf151_eq_count (f : ℕ → Bool) (s : ZMod 151) :
    paf151 (fun g : ZMod 151 => nw151_bit f g.val) s =
      2 * (countEqLoop f s.val 151 : ℤ) - 151 := by
  have heq : paf151 (fun g : ZMod 151 => nw151_bit f g.val) s =
      ∑ k : Fin 151, nw151_bit f k.val * nw151_bit f ((k.val + s.val) % 151) := by
    unfold paf151
    rw [← Equiv.sum_comp (Equiv.refl (Fin 151))]
    refine Finset.sum_congr rfl fun g _ => ?_
    change nw151_bit f g.val * nw151_bit f ((g : ZMod 151) + s).val = _
    rw [ZMod.val_add]
    rfl
  rw [heq, sum_fin_eq_countEq]
  norm_num

private def jointPaf151 (s : ZMod 151) : ℤ :=
  paf151 nw151_0 s + paf151 nw151_1 s + paf151 nw151_2 s + paf151 nw151_3 s

private lemma jointPaf151_neg (s : ZMod 151) : jointPaf151 (-s) = jointPaf151 s := by
  simp only [jointPaf151, paf151_neg]

private lemma jointPaf151_mul8 (s : ZMod 151) : jointPaf151 (mul8_151 s) = jointPaf151 s := by
  unfold jointPaf151
  have h0 : paf151 nw151_0 (mul8_151 s) = paf151 nw151_0 s := by
    rw [← paf151_comp_addEquiv nw151_0 mul8_151 s]; simp only [paf151, nw151_0_mul8]
  have h1 : paf151 nw151_1 (mul8_151 s) = paf151 nw151_1 s := by
    rw [← paf151_comp_addEquiv nw151_1 mul8_151 s]; simp only [paf151, nw151_1_mul8]
  have h2 : paf151 nw151_2 (mul8_151 s) = paf151 nw151_2 s := by
    rw [← paf151_comp_addEquiv nw151_2 mul8_151 s]; simp only [paf151, nw151_2_mul8]
  have h3 : paf151 nw151_3 (mul8_151 s) = paf151 nw151_3 s := by
    rw [← paf151_comp_addEquiv nw151_3 mul8_151 s]; simp only [paf151, nw151_3_mul8]
  rw [h0, h1, h2, h3]

private def checkShift151 (s : ℕ) : Bool :=
  countEqLoop isPos151_0 s 151 + countEqLoop isPos151_1 s 151 +
  countEqLoop isPos151_2 s 151 + countEqLoop isPos151_3 s 151 == 302

/-- The 15 canonical orbit representatives of `(ZMod 151) \ {0}` under `⟨-1, 8⟩`. -/
private def reps151 : List ℕ := [1, 2, 3, 4, 5, 6, 9, 10, 11, 12, 15, 22, 27, 29, 30]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private lemma wt151_reps_ok : reps151.all checkShift151 = true := by decide

private def m8 (x : ℕ) : ℕ := (8 * x) % 151
private def neg151 (x : ℕ) : ℕ := (151 - x) % 151

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private lemma reps151_cover :
    (List.range 151).all (fun s =>
      s == 0 || reps151.any (fun r =>
        let r1 := m8 r; let r2 := m8 r1; let r3 := m8 r2; let r4 := m8 r3
        s == r || s == r1 || s == r2 || s == r3 || s == r4 ||
        s == neg151 r || s == neg151 r1 || s == neg151 r2 || s == neg151 r3 || s == neg151 r4)) = true := by
  decide

private lemma val_mul8 (x : ZMod 151) : (mul8_151 x).val = m8 x.val := by
  change (8 * x).val = (8 * x.val) % 151
  rw [ZMod.val_mul]
  rfl

private lemma val_neg151 (x : ZMod 151) : (-x).val = neg151 x.val := by
  unfold neg151
  have hsum : (x.val + (-x).val) % 151 = 0 := by
    rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  have h1 := x.val_lt
  have h2 := (-x).val_lt
  omega

private lemma wt151_paf (s : ZMod 151) (hs : s ≠ 0) : jointPaf151 s = 0 := by
  have hlt : s.val < 151 := s.val_lt
  have hne : s.val ≠ 0 := fun h0 => hs ((ZMod.val_eq_zero s).mp h0)
  have hmem : s.val ∈ List.range 151 := List.mem_range.mpr hlt
  have hcov := List.all_eq_true.mp reps151_cover s.val hmem
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, List.any_eq_true] at hcov
  rcases hcov with ⟨r, hr, hcase⟩
  have hrlt : r < 151 := by
    have hall : reps151.all (fun x => decide (x < 151)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  let gr : ZMod 151 := (r : ZMod 151)
  have hgr_val : gr.val = r := by
    simp only [gr, ZMod.val_natCast, Nat.mod_eq_of_lt hrlt]
  have hgr_zero : jointPaf151 gr = 0 := by
    unfold jointPaf151 nw151_0 nw151_1 nw151_2 nw151_3
    rw [paf151_eq_count, paf151_eq_count, paf151_eq_count, paf151_eq_count, hgr_val]
    have hsum : countEqLoop isPos151_0 r 151 + countEqLoop isPos151_1 r 151 +
        countEqLoop isPos151_2 r 151 + countEqLoop isPos151_3 r 151 = 302 :=
      beq_iff_eq.mp (List.all_eq_true.mp wt151_reps_ok r hr)
    omega
  have inj : ∀ {a b : ZMod 151}, a.val = b.val → a = b := by
    intro a b h
    rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, h]
  rcases hcase with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h
  · rw [inj (by rw [h, hgr_val] : s.val = gr.val)]; exact hgr_zero
  · rw [inj (by rw [h, val_mul8, hgr_val] : s.val = (mul8_151 gr).val), jointPaf151_mul8]; exact hgr_zero
  · rw [inj (by rw [h, val_mul8, val_mul8, hgr_val] : s.val = (mul8_151 (mul8_151 gr)).val),
      jointPaf151_mul8, jointPaf151_mul8]; exact hgr_zero
  · rw [inj (by rw [h, val_mul8, val_mul8, val_mul8, hgr_val] : s.val = (mul8_151 (mul8_151 (mul8_151 gr))).val),
      jointPaf151_mul8, jointPaf151_mul8, jointPaf151_mul8]; exact hgr_zero
  · rw [inj (by rw [h, val_mul8, val_mul8, val_mul8, val_mul8, hgr_val] : s.val = (mul8_151 (mul8_151 (mul8_151 (mul8_151 gr)))).val),
      jointPaf151_mul8, jointPaf151_mul8, jointPaf151_mul8, jointPaf151_mul8]; exact hgr_zero
  · rw [inj (by rw [h, val_neg151, hgr_val] : s.val = (-gr).val), jointPaf151_neg]; exact hgr_zero
  · rw [inj (by rw [h, val_neg151, val_mul8, hgr_val] : s.val = (-(mul8_151 gr)).val),
      jointPaf151_neg, jointPaf151_mul8]; exact hgr_zero
  · rw [inj (by rw [h, val_neg151, val_mul8, val_mul8, hgr_val] : s.val = (-(mul8_151 (mul8_151 gr))).val),
      jointPaf151_neg, jointPaf151_mul8, jointPaf151_mul8]; exact hgr_zero
  · rw [inj (by rw [h, val_neg151, val_mul8, val_mul8, val_mul8, hgr_val] : s.val = (-(mul8_151 (mul8_151 (mul8_151 gr)))).val),
      jointPaf151_neg, jointPaf151_mul8, jointPaf151_mul8, jointPaf151_mul8]; exact hgr_zero
  · rw [inj (by rw [h, val_neg151, val_mul8, val_mul8, val_mul8, val_mul8, hgr_val] : s.val = (-(mul8_151 (mul8_151 (mul8_151 (mul8_151 gr))))).val),
      jointPaf151_neg, jointPaf151_mul8, jointPaf151_mul8, jointPaf151_mul8, jointPaf151_mul8]; exact hgr_zero

/-- **Main Witness Theorem (`WT(151)`)**: Machine-checked existence of a symmetric
Williamson-type quadruple of order `151` (settling open `WT(151)` via `NW(151)` on `ZMod 151`, `H = ⟨8⟩`). -/
theorem wt151_exists :
    ∃ A B C D : Matrix (Fin 151) (Fin 151) ℤ, IsWilliamsonType151 A B C D := by
  have hG : IsWilliamsonType151 (antiCirc151 nw151_0) (grpCirc151 nw151_1)
      (grpCirc151 nw151_2) (grpCirc151 nw151_3) :=
    wt_of_nw nw151_0 nw151_1 nw151_2 nw151_3
      (nw151_pm isPos151_0) (nw151_pm isPos151_1) (nw151_pm isPos151_2) (nw151_pm isPos151_3)
      nw151_1_sym nw151_2_sym nw151_3_sym wt151_paf
  have hcard : Fintype.card (ZMod 151) = 151 := ZMod.card 151
  let e : Fin 151 ≃ ZMod 151 := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨_, _, _, _, hG.reindex e⟩

/-- **Corollary (`H(604)`)**: Real Hadamard matrix of order `604 = 4 · 151` from `WT(151)`. -/
theorem hadamard_604_exists :
    ∃ H : Matrix (Fin 604) (Fin 604) ℝ, Hadamard.IsHadamard H := by
  rcases wt151_exists with ⟨A, B, C, D, hWT⟩
  exact hadamard_of_wt151 hWT

end NeonHad
