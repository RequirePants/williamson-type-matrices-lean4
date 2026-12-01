import FormalConjectures.Wikipedia.Hadamard

/-!
# Machine-Checked Near-Williamson `NW(247)` → Symmetric `WT(247)` and `H(988)`

Independent Neon lane (`N:\Lean\hadamard\neon\`), advancing `H2` of `Hadamard.HadamardConjecture.R4`.

Main machine-checked theorems (zero `sorry`, zero `native_decide`, standard axioms only):
- `NeonHad.wt247_exists`: Existence of a symmetric Williamson-type quadruple `WT(247)` on `Fin 247`,
  built from an order-9 subgroup (`H = ⟨68, 87⟩ ≅ ℤ₃ × ℤ₃ ≤ (ZMod 247)ˣ`) Near-Williamson quadruple on `ZMod 247`
  (`x₀` asymmetric `antiCirc`, `x₁, x₂, x₃` symmetric `grpCirc`, row sums `[-17, 7, -19, 17]`,
  `(-19)² + 9² + 9² + (-9)² = 988 = 4 · 247`).
- `NeonHad.hadamard_988_exists`: Existence of a real Hadamard matrix of order `988 = 4 · 247`.
-/

set_option linter.style.moduleDocstring false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace NeonHad

/-- Williamson-type quadruple `WT(w)` matching `H2` of `Hadamard.HadamardConjecture.R4`. -/
def IsWilliamsonType247 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Matrix ι ι ℤ) : Prop :=
  (∀ i j, (A i j = 1 ∨ A i j = -1) ∧ (B i j = 1 ∨ B i j = -1) ∧
          (C i j = 1 ∨ C i j = -1) ∧ (D i j = 1 ∨ D i j = -1)) ∧
  A * Bᵀ = B * Aᵀ ∧ A * Cᵀ = C * Aᵀ ∧ A * Dᵀ = D * Aᵀ ∧
  B * Cᵀ = C * Bᵀ ∧ B * Dᵀ = D * Bᵀ ∧ C * Dᵀ = D * Cᵀ ∧
  A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * (Fintype.card ι : ℤ)) • (1 : Matrix ι ι ℤ)

private theorem IsWilliamsonType247.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A B C D : Matrix ι ι ℤ}
    (h : IsWilliamsonType247 A B C D) (e : κ ≃ ι) :
    IsWilliamsonType247 (A.submatrix e e) (B.submatrix e e) (C.submatrix e e) (D.submatrix e e) := by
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

private def antiCirc247 (x : G → ℤ) : Matrix G G ℤ := Matrix.of fun u v => x (u + v)
private def grpCirc247 (x : G → ℤ) : Matrix G G ℤ := Matrix.of fun u v => x (v - u)
private def paf247 (x : G → ℤ) (s : G) : ℤ := ∑ g : G, x g * x (g + s)

private lemma antiCirc247_T (x : G → ℤ) : (antiCirc247 x)ᵀ = antiCirc247 x := by
  ext u v; simp [antiCirc247, add_comm]

private lemma grpCirc247_T {x : G → ℤ} (hx : ∀ g, x (-g) = x g) : (grpCirc247 x)ᵀ = grpCirc247 x := by
  ext u v; simp only [Matrix.transpose_apply, grpCirc247, Matrix.of_apply]
  rw [← hx (v - u), neg_sub]

private lemma anti_grp_comm (a b : G → ℤ) (hb : ∀ g, b (-g) = b g) :
    antiCirc247 a * grpCirc247 b = grpCirc247 b * antiCirc247 a := by
  ext u v
  simp only [Matrix.mul_apply, antiCirc247, grpCirc247, Matrix.of_apply]
  rw [← Equiv.sum_comp (Equiv.addRight (v - u))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change a (u + (k + (v - u))) * b (v - (k + (v - u))) = b (k - u) * a (k + v)
  have h1 : u + (k + (v - u)) = k + v := by abel
  have h2 : v - (k + (v - u)) = -(k - u) := by abel
  rw [h1, h2, hb (k - u), mul_comm]

private lemma grp_grp_comm (a b : G → ℤ) :
    grpCirc247 a * grpCirc247 b = grpCirc247 b * grpCirc247 a := by
  ext u v
  simp only [Matrix.mul_apply, grpCirc247, Matrix.of_apply]
  rw [← Equiv.sum_comp (Equiv.subLeft (u + v))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change a ((u + v - k) - u) * b (v - (u + v - k)) = b (k - u) * a (v - k)
  have h1 : u + v - k - u = v - k := by abel
  have h2 : v - (u + v - k) = k - u := by abel
  rw [h1, h2, mul_comm]

private lemma anti_sq (a : G → ℤ) (u v : G) :
    (antiCirc247 a * (antiCirc247 a)ᵀ) u v = paf247 a (v - u) := by
  rw [antiCirc247_T]
  simp only [Matrix.mul_apply, antiCirc247, Matrix.of_apply, paf247]
  rw [← Equiv.sum_comp (Equiv.addLeft (-u))]
  refine Finset.sum_congr rfl fun g _ => ?_
  change a (u + (-u + g)) * a (-u + g + v) = a g * a (g + (v - u))
  have h1 : u + (-u + g) = g := by abel
  have h2 : -u + g + v = g + (v - u) := by abel
  rw [h1, h2]

private lemma grp_sq {b : G → ℤ} (hb : ∀ g, b (-g) = b g) (u v : G) :
    (grpCirc247 b * (grpCirc247 b)ᵀ) u v = paf247 b (v - u) := by
  rw [grpCirc247_T hb]
  simp only [Matrix.mul_apply, grpCirc247, Matrix.of_apply, paf247]
  rw [← Equiv.sum_comp (Equiv.subLeft u)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change b ((u - g) - u) * b (v - (u - g)) = b g * b (g + (v - u))
  have h1 : u - g - u = -g := by abel
  have h2 : v - (u - g) = g + (v - u) := by abel
  rw [h1, h2, hb g]

private lemma paf247_zero {x : G → ℤ} (hx : ∀ g, x g = 1 ∨ x g = -1) :
    paf247 x 0 = (Fintype.card G : ℤ) := by
  simp only [paf247, add_zero]
  have hsq : ∀ g : G, x g * x g = 1 := fun g => by rcases hx g with h | h <;> simp [h]
  simp [hsq]

private lemma paf247_neg (x : G → ℤ) (s : G) : paf247 x (-s) = paf247 x s := by
  simp only [paf247]
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change x (g + s) * x (g + s + -s) = x g * x (g + s)
  have h : g + s + -s = g := by abel
  rw [h, mul_comm]

private lemma paf247_comp_addEquiv (x : G → ℤ) (τ : G ≃+ G) (s : G) :
    paf247 (fun g => x (τ g)) s = paf247 x (τ s) := by
  simp only [paf247, map_add]
  exact Equiv.sum_comp τ.toEquiv (fun g => x g * x (g + τ s))

private theorem wt_of_nw (x₀ x₁ x₂ x₃ : G → ℤ)
    (hpm0 : ∀ g, x₀ g = 1 ∨ x₀ g = -1) (hpm1 : ∀ g, x₁ g = 1 ∨ x₁ g = -1)
    (hpm2 : ∀ g, x₂ g = 1 ∨ x₂ g = -1) (hpm3 : ∀ g, x₃ g = 1 ∨ x₃ g = -1)
    (hsym1 : ∀ g, x₁ (-g) = x₁ g) (hsym2 : ∀ g, x₂ (-g) = x₂ g) (hsym3 : ∀ g, x₃ (-g) = x₃ g)
    (hpaf : ∀ s : G, s ≠ 0 → paf247 x₀ s + paf247 x₁ s + paf247 x₂ s + paf247 x₃ s = 0) :
    IsWilliamsonType247 (antiCirc247 x₀) (grpCirc247 x₁) (grpCirc247 x₂) (grpCirc247 x₃) := by
  refine ⟨fun i j => ⟨hpm0 _, hpm1 _, hpm2 _, hpm3 _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [grpCirc247_T hsym1, antiCirc247_T]; exact anti_grp_comm x₀ x₁ hsym1
  · rw [grpCirc247_T hsym2, antiCirc247_T]; exact anti_grp_comm x₀ x₂ hsym2
  · rw [grpCirc247_T hsym3, antiCirc247_T]; exact anti_grp_comm x₀ x₃ hsym3
  · rw [grpCirc247_T hsym2, grpCirc247_T hsym1]; exact grp_grp_comm x₁ x₂
  · rw [grpCirc247_T hsym3, grpCirc247_T hsym1]; exact grp_grp_comm x₁ x₃
  · rw [grpCirc247_T hsym3, grpCirc247_T hsym2]; exact grp_grp_comm x₂ x₃
  · ext u v
    simp only [Matrix.add_apply, anti_sq, grp_sq hsym1, grp_sq hsym2, grp_sq hsym3,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      simp only [sub_self, ↓reduceIte, mul_one, paf247_zero hpm0, paf247_zero hpm1,
        paf247_zero hpm2, paf247_zero hpm3]
      ring
    · have hne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
      simp only [huv, ↓reduceIte, mul_zero]
      exact hpaf (v - u) hne

end NWCore

/-! ### Williamson Array Theorem (`WT(w) → Hadamard(4w)`) -/

private lemma abs_eq_rpow_half_247 {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

private def williamsonArr247 {ι : Type*} (A B C D : Matrix ι ι ℤ) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) ℤ :=
  Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ =>
    match r, c with
    | 0, 0 => A i j | 0, 1 => B i j | 0, 2 => C i j | 0, 3 => D i j
    | 1, 0 => -B i j | 1, 1 => A i j | 1, 2 => -D i j | 1, 3 => C i j
    | 2, 0 => -C i j | 2, 1 => D i j | 2, 2 => A i j | 2, 3 => -B i j
    | 3, 0 => -D i j | 3, 1 => -C i j | 3, 2 => B i j | 3, 3 => A i j

private theorem hadamard_of_wt247 {w : ℕ} {A B C D : Matrix (Fin w) (Fin w) ℤ}
    (hWT : IsWilliamsonType247 A B C D) :
    ∃ H : Matrix (Fin (4 * w)) (Fin (4 * w)) ℝ, Hadamard.IsHadamard H := by
  rcases hWT with ⟨hpm, hAB, hAC, hAD, hBC, hBD, hCD, hsum⟩
  let M := williamsonArr247 A B C D
  have hM_pm : ∀ p q, M p q = 1 ∨ M p q = -1 := by
    have neg_pm : ∀ {x : ℤ}, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
      intro x hx; rcases hx with h | h <;> simp [h]
    rintro ⟨r, i⟩ ⟨c, j⟩
    rcases hpm i j with ⟨hA, hB, hC, hD⟩
    fin_cases r <;> fin_cases c <;> simp only [M, williamsonArr247, Matrix.of_apply] <;>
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
      simp [M, williamsonArr247, Finset.sum_neg_distrib] <;>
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
  · apply abs_eq_rpow_half_247
    have hd := congrArg Matrix.det hZ_gram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    have hHdet : H.det = (Z.det : ℝ) := by
      dsimp only [H]
      rw [← RingHom.map_det, Matrix.det_transpose]
      rfl
    rw [hHdet, sq]
    exact_mod_cast hd

/-! ### Explicit NW(247) Witness on ZMod 247 (H = ⟨68, 87⟩ ≅ ℤ₃ × ℤ₃, order 9) -/

private def mul68_247 : ZMod 247 ≃+ ZMod 247 where
  toFun x := 68 * x
  invFun x := 178 * x
  left_inv x := by
    dsimp only
    have h : (178 : ZMod 247) * 68 = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  right_inv x := by
    dsimp only
    have h : (68 : ZMod 247) * 178 = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  map_add' x y := mul_add 68 x y

private def mul87_247 : ZMod 247 ≃+ ZMod 247 where
  toFun x := 87 * x
  invFun x := 159 * x
  left_inv x := by
    dsimp only
    have h : (159 : ZMod 247) * 87 = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  right_inv x := by
    dsimp only
    have h : (87 : ZMod 247) * 159 = 1 := by decide
    rw [← mul_assoc, h, one_mul]
  map_add' x y := mul_add 87 x y

private def isPos247_0 : ℕ → Bool
  | 0 | 3 | 6 | 12 | 13 | 14 | 15 | 16 | 18 | 22 | 24 | 26 | 27 | 28 | 31
  | 32 | 34 | 35 | 38 | 39 | 40 | 44 | 45 | 47 | 55 | 56 | 58 | 63 | 65 | 67
  | 69 | 70 | 72 | 73 | 74 | 75 | 79 | 80 | 81 | 83 | 84 | 85 | 86 | 88 | 89
  | 91 | 92 | 94 | 95 | 96 | 99 | 100 | 103 | 106 | 107 | 110 | 111 | 112 | 113 | 114
  | 122 | 123 | 124 | 126 | 131 | 132 | 133 | 137 | 138 | 143 | 145 | 148 | 150 | 152 | 157
  | 158 | 160 | 161 | 162 | 167 | 170 | 175 | 176 | 177 | 179 | 180 | 182 | 183 | 184 | 185
  | 197 | 198 | 200 | 201 | 203 | 204 | 206 | 208 | 209 | 210 | 211 | 213 | 215 | 217 | 219
  | 221 | 227 | 230 | 232 | 236 | 239 | 240 | 241 | 245 | 246 => true
  | _ => false

private def isPos247_1 : ℕ → Bool
  | 0 | 2 | 4 | 6 | 8 | 9 | 10 | 16 | 23 | 24 | 25 | 26 | 28 | 29 | 34
  | 35 | 37 | 38 | 39 | 41 | 42 | 44 | 45 | 46 | 48 | 50 | 51 | 52 | 53 | 55
  | 58 | 61 | 65 | 66 | 71 | 72 | 73 | 74 | 78 | 80 | 81 | 82 | 83 | 86 | 89
  | 90 | 92 | 95 | 96 | 97 | 100 | 101 | 105 | 106 | 108 | 109 | 111 | 112 | 114 | 116
  | 117 | 118 | 120 | 123 | 124 | 127 | 129 | 130 | 131 | 133 | 135 | 136 | 138 | 139 | 141
  | 142 | 146 | 147 | 150 | 151 | 152 | 155 | 157 | 158 | 161 | 164 | 165 | 166 | 167 | 169
  | 173 | 174 | 175 | 176 | 181 | 182 | 186 | 189 | 192 | 194 | 195 | 196 | 197 | 199 | 201
  | 202 | 203 | 205 | 206 | 208 | 209 | 210 | 212 | 213 | 218 | 219 | 221 | 222 | 223 | 224
  | 231 | 237 | 238 | 239 | 241 | 243 | 245 => true
  | _ => false

private def isPos247_2 : ℕ → Bool
  | 1 | 2 | 8 | 9 | 10 | 12 | 13 | 16 | 19 | 24 | 35 | 37 | 38 | 41 | 42
  | 45 | 46 | 50 | 51 | 52 | 55 | 56 | 57 | 58 | 61 | 66 | 68 | 69 | 71 | 73
  | 74 | 75 | 76 | 78 | 81 | 83 | 87 | 88 | 90 | 91 | 92 | 95 | 96 | 97 | 100
  | 103 | 104 | 106 | 108 | 109 | 111 | 112 | 114 | 116 | 117 | 118 | 120 | 127 | 129 | 130
  | 131 | 133 | 135 | 136 | 138 | 139 | 141 | 143 | 144 | 147 | 150 | 151 | 152 | 155 | 156
  | 157 | 159 | 160 | 164 | 166 | 169 | 171 | 172 | 173 | 174 | 176 | 178 | 179 | 181 | 186
  | 189 | 190 | 191 | 192 | 195 | 196 | 197 | 201 | 202 | 205 | 206 | 209 | 210 | 212 | 223
  | 228 | 231 | 234 | 235 | 237 | 238 | 239 | 245 | 246 => true
  | _ => false

private def isPos247_3 : ℕ → Bool
  | 1 | 4 | 5 | 6 | 8 | 12 | 13 | 16 | 19 | 21 | 23 | 25 | 26 | 28 | 29
  | 33 | 34 | 35 | 37 | 39 | 44 | 45 | 46 | 48 | 50 | 52 | 53 | 54 | 55 | 56
  | 57 | 58 | 59 | 60 | 65 | 68 | 69 | 72 | 74 | 75 | 76 | 78 | 80 | 81 | 82
  | 83 | 86 | 87 | 88 | 89 | 90 | 91 | 92 | 93 | 96 | 98 | 100 | 101 | 103 | 104
  | 105 | 106 | 116 | 117 | 119 | 123 | 124 | 128 | 130 | 131 | 141 | 142 | 143 | 144 | 146
  | 147 | 149 | 151 | 154 | 155 | 156 | 157 | 158 | 159 | 160 | 161 | 164 | 165 | 166 | 167
  | 169 | 171 | 172 | 173 | 175 | 178 | 179 | 182 | 187 | 188 | 189 | 190 | 191 | 192 | 193
  | 194 | 195 | 197 | 199 | 201 | 202 | 203 | 208 | 210 | 212 | 213 | 214 | 218 | 219 | 221
  | 222 | 224 | 226 | 228 | 231 | 234 | 235 | 239 | 241 | 242 | 243 | 246 => true
  | _ => false

private def nw247_bit (f : ℕ → Bool) (k : ℕ) : ℤ := if f k then 1 else -1
private def nw247_0 (g : ZMod 247) : ℤ := nw247_bit isPos247_0 g.val
private def nw247_1 (g : ZMod 247) : ℤ := nw247_bit isPos247_1 g.val
private def nw247_2 (g : ZMod 247) : ℤ := nw247_bit isPos247_2 g.val
private def nw247_3 (g : ZMod 247) : ℤ := nw247_bit isPos247_3 g.val

private lemma nw247_pm (f : ℕ → Bool) (g : ZMod 247) :
    nw247_bit f g.val = 1 ∨ nw247_bit f g.val = -1 := by
  unfold nw247_bit; split_ifs <;> simp

set_option maxRecDepth 8192 in
private lemma nw247_1_sym (g : ZMod 247) : nw247_1 (-g) = nw247_1 g := by decide +revert
set_option maxRecDepth 8192 in
private lemma nw247_2_sym (g : ZMod 247) : nw247_2 (-g) = nw247_2 g := by decide +revert
set_option maxRecDepth 8192 in
private lemma nw247_3_sym (g : ZMod 247) : nw247_3 (-g) = nw247_3 g := by decide +revert

set_option maxRecDepth 8192 in
private lemma nw247_0_mul68 (g : ZMod 247) : nw247_0 (mul68_247 g) = nw247_0 g := by decide +revert
set_option maxRecDepth 8192 in
private lemma nw247_1_mul68 (g : ZMod 247) : nw247_1 (mul68_247 g) = nw247_1 g := by decide +revert
set_option maxRecDepth 8192 in
private lemma nw247_2_mul68 (g : ZMod 247) : nw247_2 (mul68_247 g) = nw247_2 g := by decide +revert
set_option maxRecDepth 8192 in
private lemma nw247_3_mul68 (g : ZMod 247) : nw247_3 (mul68_247 g) = nw247_3 g := by decide +revert

set_option maxRecDepth 8192 in
private lemma nw247_0_mul87 (g : ZMod 247) : nw247_0 (mul87_247 g) = nw247_0 g := by decide +revert
set_option maxRecDepth 8192 in
private lemma nw247_1_mul87 (g : ZMod 247) : nw247_1 (mul87_247 g) = nw247_1 g := by decide +revert
set_option maxRecDepth 8192 in
private lemma nw247_2_mul87 (g : ZMod 247) : nw247_2 (mul87_247 g) = nw247_2 g := by decide +revert
set_option maxRecDepth 8192 in
private lemma nw247_3_mul87 (g : ZMod 247) : nw247_3 (mul87_247 g) = nw247_3 g := by decide +revert

private def countEqLoop247 (f : ℕ → Bool) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countEqLoop247 f s n + if f n == f ((n + s) % 247) then 1 else 0

private lemma sum_fin_eq_countEq247 (f : ℕ → Bool) (s : ℕ) :
    ∀ n : ℕ, (∑ k : Fin n, nw247_bit f k.val * nw247_bit f ((k.val + s) % 247)) =
      2 * (countEqLoop247 f s n : ℤ) - (n : ℤ)
  | 0 => by simp [countEqLoop247]
  | n + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, countEqLoop247]
      rw [sum_fin_eq_countEq247 f s n]
      unfold nw247_bit
      cases f n <;> cases f ((n + s) % 247) <;> simp <;> ring

private lemma paf247_eq_count (f : ℕ → Bool) (s : ZMod 247) :
    paf247 (fun g : ZMod 247 => nw247_bit f g.val) s =
      2 * (countEqLoop247 f s.val 247 : ℤ) - 247 := by
  have heq : paf247 (fun g : ZMod 247 => nw247_bit f g.val) s =
      ∑ k : Fin 247, nw247_bit f k.val * nw247_bit f ((k.val + s.val) % 247) := by
    unfold paf247
    rw [← Equiv.sum_comp (Equiv.refl (Fin 247))]
    refine Finset.sum_congr rfl fun g _ => ?_
    change nw247_bit f g.val * nw247_bit f ((g : ZMod 247) + s).val = _
    rw [ZMod.val_add]
    rfl
  rw [heq, sum_fin_eq_countEq247]
  norm_num

private def jointPaf247 (s : ZMod 247) : ℤ :=
  paf247 nw247_0 s + paf247 nw247_1 s + paf247 nw247_2 s + paf247 nw247_3 s

private lemma jointPaf247_neg (s : ZMod 247) : jointPaf247 (-s) = jointPaf247 s := by
  simp only [jointPaf247, paf247_neg]

private lemma jointPaf247_mul68 (s : ZMod 247) : jointPaf247 (mul68_247 s) = jointPaf247 s := by
  unfold jointPaf247
  have h0 : paf247 nw247_0 (mul68_247 s) = paf247 nw247_0 s := by
    rw [← paf247_comp_addEquiv nw247_0 mul68_247 s]; simp only [paf247, nw247_0_mul68]
  have h1 : paf247 nw247_1 (mul68_247 s) = paf247 nw247_1 s := by
    rw [← paf247_comp_addEquiv nw247_1 mul68_247 s]; simp only [paf247, nw247_1_mul68]
  have h2 : paf247 nw247_2 (mul68_247 s) = paf247 nw247_2 s := by
    rw [← paf247_comp_addEquiv nw247_2 mul68_247 s]; simp only [paf247, nw247_2_mul68]
  have h3 : paf247 nw247_3 (mul68_247 s) = paf247 nw247_3 s := by
    rw [← paf247_comp_addEquiv nw247_3 mul68_247 s]; simp only [paf247, nw247_3_mul68]
  rw [h0, h1, h2, h3]

private lemma jointPaf247_mul87 (s : ZMod 247) : jointPaf247 (mul87_247 s) = jointPaf247 s := by
  unfold jointPaf247
  have h0 : paf247 nw247_0 (mul87_247 s) = paf247 nw247_0 s := by
    rw [← paf247_comp_addEquiv nw247_0 mul87_247 s]; simp only [paf247, nw247_0_mul87]
  have h1 : paf247 nw247_1 (mul87_247 s) = paf247 nw247_1 s := by
    rw [← paf247_comp_addEquiv nw247_1 mul87_247 s]; simp only [paf247, nw247_1_mul87]
  have h2 : paf247 nw247_2 (mul87_247 s) = paf247 nw247_2 s := by
    rw [← paf247_comp_addEquiv nw247_2 mul87_247 s]; simp only [paf247, nw247_2_mul87]
  have h3 : paf247 nw247_3 (mul87_247 s) = paf247 nw247_3 s := by
    rw [← paf247_comp_addEquiv nw247_3 mul87_247 s]; simp only [paf247, nw247_3_mul87]
  rw [h0, h1, h2, h3]

private def checkShift247 (s : ℕ) : Bool :=
  countEqLoop247 isPos247_0 s 247 + countEqLoop247 isPos247_1 s 247 +
  countEqLoop247 isPos247_2 s 247 + countEqLoop247 isPos247_3 s 247 == 494

/-- The 17 canonical orbit representatives of (ZMod 247) \ {0} under ⟨-1, 68, 87⟩. -/
private def reps247 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 13, 15, 16, 19, 26, 27, 38, 52]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private lemma wt247_reps_ok : reps247.all checkShift247 = true := by decide

private def m68 (x : ℕ) : ℕ := (68 * x) % 247
private def m87 (x : ℕ) : ℕ := (87 * x) % 247
private def neg247 (x : ℕ) : ℕ := (247 - x) % 247

/-- Apply 68^a * 87^b to x in ZMod 247. -/
private def actH (a b : Fin 3) (x : ZMod 247) : ZMod 247 :=
  let y := match a.val with | 0 => x | 1 => mul68_247 x | _ => mul68_247 (mul68_247 x)
  match b.val with | 0 => y | 1 => mul87_247 y | _ => mul87_247 (mul87_247 y)

private def actHNat (a b x : ℕ) : ℕ :=
  let y := match a with | 0 => x | 1 => m68 x | _ => m68 (m68 x)
  match b with | 0 => y | 1 => m87 y | _ => m87 (m87 y)

private lemma val_mul68 (x : ZMod 247) : (mul68_247 x).val = m68 x.val := by
  change (68 * x).val = (68 * x.val) % 247; rw [ZMod.val_mul]; rfl

private lemma val_mul87 (x : ZMod 247) : (mul87_247 x).val = m87 x.val := by
  change (87 * x).val = (87 * x.val) % 247; rw [ZMod.val_mul]; rfl

private lemma val_neg247 (x : ZMod 247) : (-x).val = neg247 x.val := by
  unfold neg247
  have hsum : (x.val + (-x).val) % 247 = 0 := by rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
  have h1 := x.val_lt; have h2 := (-x).val_lt; omega

private lemma val_actH (a b : Fin 3) (x : ZMod 247) :
    (actH a b x).val = actHNat a.val b.val x.val := by
  fin_cases a <;> fin_cases b <;> simp [actH, actHNat, val_mul68, val_mul87]

private lemma jointPaf247_actH (a b : Fin 3) (x : ZMod 247) :
    jointPaf247 (actH a b x) = jointPaf247 x := by
  fin_cases a <;> fin_cases b <;> simp [actH, jointPaf247_mul68, jointPaf247_mul87]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma reps247_cover :
    (List.range 247).all (fun s =>
      s == 0 || reps247.any (fun r =>
        ([0, 1, 2] : List ℕ).any (fun a =>
          ([0, 1, 2] : List ℕ).any (fun b =>
            s == actHNat a b r || s == neg247 (actHNat a b r))))) = true := by
  decide

private lemma wt247_paf (s : ZMod 247) (hs : s ≠ 0) : jointPaf247 s = 0 := by
  have hlt : s.val < 247 := s.val_lt
  have hne : s.val ≠ 0 := fun h0 => hs ((ZMod.val_eq_zero s).mp h0)
  have hmem : s.val ∈ List.range 247 := List.mem_range.mpr hlt
  have hcov := List.all_eq_true.mp reps247_cover s.val hmem
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, List.any_eq_true] at hcov
  rcases hcov with ⟨r, hr, a, ha, b, hb, hcase⟩
  have hrlt : r < 247 := by
    have hall : reps247.all (fun x => decide (x < 247)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  have halt : a < 3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at ha; omega
  have hblt : b < 3 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; omega
  let gr : ZMod 247 := (r : ZMod 247)
  have hgr_val : gr.val = r := by simp only [gr, ZMod.val_natCast, Nat.mod_eq_of_lt hrlt]
  have hgr_zero : jointPaf247 gr = 0 := by
    unfold jointPaf247 nw247_0 nw247_1 nw247_2 nw247_3
    rw [paf247_eq_count, paf247_eq_count, paf247_eq_count, paf247_eq_count, hgr_val]
    have hsum : countEqLoop247 isPos247_0 r 247 + countEqLoop247 isPos247_1 r 247 +
        countEqLoop247 isPos247_2 r 247 + countEqLoop247 isPos247_3 r 247 = 494 :=
      beq_iff_eq.mp (List.all_eq_true.mp wt247_reps_ok r hr)
    omega
  have inj : ∀ {x y : ZMod 247}, x.val = y.val → x = y := by
    intro x y h; rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val y, h]
  let fa : Fin 3 := ⟨a, halt⟩
  let fb : Fin 3 := ⟨b, hblt⟩
  rcases hcase with h | h
  · rw [inj (by rw [h, ← hgr_val, ← val_actH fa fb gr] : s.val = (actH fa fb gr).val),
      jointPaf247_actH]; exact hgr_zero
  · rw [inj (by rw [h, ← hgr_val, ← val_actH fa fb gr, ← val_neg247] : s.val = (-(actH fa fb gr)).val),
      jointPaf247_neg, jointPaf247_actH]; exact hgr_zero

/-- **Main Witness Theorem (WT(247))**: Machine-checked existence of a symmetric
Williamson-type quadruple of order 247 (settling open WT(247) via NW(247) on ZMod 247, H = ⟨68, 87⟩). -/
theorem wt247_exists :
    ∃ A B C D : Matrix (Fin 247) (Fin 247) ℤ, IsWilliamsonType247 A B C D := by
  have hG : IsWilliamsonType247 (antiCirc247 nw247_0) (grpCirc247 nw247_1)
      (grpCirc247 nw247_2) (grpCirc247 nw247_3) :=
    wt_of_nw nw247_0 nw247_1 nw247_2 nw247_3
      (nw247_pm isPos247_0) (nw247_pm isPos247_1) (nw247_pm isPos247_2) (nw247_pm isPos247_3)
      nw247_1_sym nw247_2_sym nw247_3_sym wt247_paf
  have hcard : Fintype.card (ZMod 247) = 247 := ZMod.card 247
  let e : Fin 247 ≃ ZMod 247 := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨_, _, _, _, hG.reindex e⟩

/-- **Corollary (H(988))**: Real Hadamard matrix of order 988 = 4 · 247 from WT(247). -/
theorem hadamard_988_exists :
    ∃ H : Matrix (Fin 988) (Fin 988) ℝ, Hadamard.IsHadamard H := by
  rcases wt247_exists with ⟨A, B, C, D, hWT⟩
  exact hadamard_of_wt247 hWT

end NeonHad
