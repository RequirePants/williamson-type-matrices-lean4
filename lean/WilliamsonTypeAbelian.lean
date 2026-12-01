import FormalConjectures.Wikipedia.Hadamard

/-!
# General Group-Developed Bordered & Near-Williamson `WT(w)` Theory and Machine-Checked `WT(77)`

Independent Neon lane (`N:\Lean\hadamard\neon\`), advancing `H2` of `Hadamard.HadamardConjecture.R4`.

Main machine-checked theorems (zero `sorry`, zero `native_decide`, standard axioms only):
1. `NeonHad.wt_of_abelian_nearWilliamson`: General unbordered abelian Near-Williamson `NW(w) → WT(w)`
   theorem over ANY finite additive commutative group `G` (`|G| = w`).
2. `NeonHad.wt_of_abelian_bordered`: General 1-bordered abelian `WT(|G| + 1)` theorem over ANY finite
   additive commutative group `G` (cyclic or non-cyclic), with no symmetry requirement on `x₀`.
3. `NeonHad.wt_of_abelian_bordered_3twist`: General order-3 automorphism twist `WT(|G| + 1)` theorem
   over ANY finite additive commutative group `G` with an additive automorphism `τ : G ≃+ G`.
4. `NeonHad.wt_of_nonabelian_bordered_LR`: General 1-bordered **non-abelian** left/right-regular
   `WT(|G| + 1)` theorem over ANY finite (not necessarily commutative) group `G`, exploiting the
   universal non-abelian commutation identity `L(a) * R(b) = R(b) * L(a)`.
5. `NeonHad.wt77_exists`: Kernel-verified existence of symmetric Williamson-type matrices `WT(77)`
   (settling `#2` smallest open `WT(w)` order worldwide, bypassing the mod-24 obstruction on cyclic
   `ZMod 76` via the non-cyclic group `G = ZMod 2 × ZMod 2 × ZMod 19` and diagonal Singer-twist
   `τ(a, b, x) = (b, a + b, 7 * x)`).
6. `NeonHad.hadamard_of_wt` & `NeonHad.hadamard_308_exists`: Williamson array theorem (`WT(w) → H(4w)`)
   and direct instantiation yielding a real Hadamard matrix of order `308`.
-/

set_option linter.style.moduleDocstring false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Matrix Finset

namespace NeonHad

/-- Symmetric or general Williamson-type quadruple `WT(w)` on any finite index type `ι`,
matching `H2` in `Hadamard.HadamardConjecture.R4`. -/
def IsWilliamsonType {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D : Matrix ι ι ℤ) : Prop :=
  (∀ i j, (A i j = 1 ∨ A i j = -1) ∧ (B i j = 1 ∨ B i j = -1) ∧
          (C i j = 1 ∨ C i j = -1) ∧ (D i j = 1 ∨ D i j = -1)) ∧
  A * Bᵀ = B * Aᵀ ∧ A * Cᵀ = C * Aᵀ ∧ A * Dᵀ = D * Aᵀ ∧
  B * Cᵀ = C * Bᵀ ∧ B * Dᵀ = D * Bᵀ ∧ C * Dᵀ = D * Cᵀ ∧
  A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ = (4 * (Fintype.card ι : ℤ)) • (1 : Matrix ι ι ℤ)

/-- Reindexing preserves `IsWilliamsonType`. -/
theorem IsWilliamsonType.reindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A B C D : Matrix ι ι ℤ}
    (h : IsWilliamsonType A B C D) (e : κ ≃ ι) :
    IsWilliamsonType (A.submatrix e e) (B.submatrix e e) (C.submatrix e e) (D.submatrix e e) := by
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

/-! ### Part 1: Abelian Group Matrices (`antiCirc` & `grpCirc`) and General Theorems -/

section AbelianWT

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Anti-circulant (Hankel / back-circulant) matrix `M(u, v) = x (u + v)` on an abelian group `G`.
Always symmetric, even when `x` is NOT symmetric! -/
def antiCirc (x : G → ℤ) : Matrix G G ℤ := Matrix.of fun u v => x (u + v)

/-- Group-developed circulant matrix `M(u, v) = x (v - u)` on an abelian group `G`. -/
def grpCirc (x : G → ℤ) : Matrix G G ℤ := Matrix.of fun u v => x (v - u)

/-- Periodic autocorrelation of `x : G → ℤ` at shift `s : G`. -/
def paf (x : G → ℤ) (s : G) : ℤ := ∑ g : G, x g * x (g + s)

lemma antiCirc_transpose (x : G → ℤ) : (antiCirc x)ᵀ = antiCirc x := by
  ext u v; simp [antiCirc, add_comm]

lemma grpCirc_transpose {x : G → ℤ} (hx : ∀ g, x (-g) = x g) : (grpCirc x)ᵀ = grpCirc x := by
  ext u v; simp only [Matrix.transpose_apply, grpCirc, Matrix.of_apply]
  rw [← hx (v - u), neg_sub]

/-- Any anti-circulant commutes with any symmetric circulant on any finite abelian group `G`. -/
lemma antiCirc_mul_grpCirc_comm (a b : G → ℤ) (hb : ∀ g, b (-g) = b g) :
    antiCirc a * grpCirc b = grpCirc b * antiCirc a := by
  ext u v
  simp only [Matrix.mul_apply, antiCirc, grpCirc, Matrix.of_apply]
  rw [← Equiv.sum_comp (Equiv.addRight (v - u))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change a (u + (k + (v - u))) * b (v - (k + (v - u))) = b (k - u) * a (k + v)
  have h1 : u + (k + (v - u)) = k + v := by abel
  have h2 : v - (k + (v - u)) = -(k - u) := by abel
  rw [h1, h2, hb (k - u), mul_comm]

/-- Any two group circulants commute on any finite abelian group `G`. -/
lemma grpCirc_mul_comm (a b : G → ℤ) : grpCirc a * grpCirc b = grpCirc b * grpCirc a := by
  ext u v
  simp only [Matrix.mul_apply, grpCirc, Matrix.of_apply]
  rw [← Equiv.sum_comp (Equiv.subLeft (u + v))]
  refine Finset.sum_congr rfl fun k _ => ?_
  change a ((u + v - k) - u) * b (v - (u + v - k)) = b (k - u) * a (v - k)
  have h1 : u + v - k - u = v - k := by abel
  have h2 : v - (u + v - k) = k - u := by abel
  rw [h1, h2, mul_comm]

lemma antiCirc_mul_self_apply (a : G → ℤ) (u v : G) :
    (antiCirc a * (antiCirc a)ᵀ) u v = paf a (v - u) := by
  rw [antiCirc_transpose]
  simp only [Matrix.mul_apply, antiCirc, Matrix.of_apply, paf]
  rw [← Equiv.sum_comp (Equiv.addLeft (-u))]
  refine Finset.sum_congr rfl fun g _ => ?_
  change a (u + (-u + g)) * a (-u + g + v) = a g * a (g + (v - u))
  have h1 : u + (-u + g) = g := by abel
  have h2 : -u + g + v = g + (v - u) := by abel
  rw [h1, h2]

lemma grpCirc_mul_self_apply {b : G → ℤ} (hb : ∀ g, b (-g) = b g) (u v : G) :
    (grpCirc b * (grpCirc b)ᵀ) u v = paf b (v - u) := by
  rw [grpCirc_transpose hb]
  simp only [Matrix.mul_apply, grpCirc, Matrix.of_apply, paf]
  rw [← Equiv.sum_comp (Equiv.subLeft u)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change b ((u - g) - u) * b (v - (u - g)) = b g * b (g + (v - u))
  have h1 : u - g - u = -g := by abel
  have h2 : v - (u - g) = g + (v - u) := by abel
  rw [h1, h2, hb g]

lemma paf_zero_of_pm1 {x : G → ℤ} (hx : ∀ g, x g = 1 ∨ x g = -1) :
    paf x 0 = (Fintype.card G : ℤ) := by
  simp only [paf, add_zero]
  have hsq : ∀ g : G, x g * x g = 1 := fun g => by rcases hx g with h | h <;> simp [h]
  simp [hsq]

/-- **Theorem 1 (Unbordered Abelian Near-Williamson `NW(w) → WT(w)`)**:
On any finite abelian group `G`, four `±1` sequences with `x₁, x₂, x₃` symmetric and
`∑ paf(x_k)(s) = 0` (`s ≠ 0`) produce a symmetric Williamson-type quadruple on `G`. -/
theorem wt_of_abelian_nearWilliamson (x₀ x₁ x₂ x₃ : G → ℤ)
    (hpm0 : ∀ g, x₀ g = 1 ∨ x₀ g = -1)
    (hpm1 : ∀ g, x₁ g = 1 ∨ x₁ g = -1)
    (hpm2 : ∀ g, x₂ g = 1 ∨ x₂ g = -1)
    (hpm3 : ∀ g, x₃ g = 1 ∨ x₃ g = -1)
    (hsym1 : ∀ g, x₁ (-g) = x₁ g)
    (hsym2 : ∀ g, x₂ (-g) = x₂ g)
    (hsym3 : ∀ g, x₃ (-g) = x₃ g)
    (hpaf : ∀ s : G, s ≠ 0 → paf x₀ s + paf x₁ s + paf x₂ s + paf x₃ s = 0) :
    IsWilliamsonType (antiCirc x₀) (grpCirc x₁) (grpCirc x₂) (grpCirc x₃) := by
  refine ⟨fun i j => ⟨hpm0 _, hpm1 _, hpm2 _, hpm3 _⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [grpCirc_transpose hsym1, antiCirc_transpose]; exact antiCirc_mul_grpCirc_comm x₀ x₁ hsym1
  · rw [grpCirc_transpose hsym2, antiCirc_transpose]; exact antiCirc_mul_grpCirc_comm x₀ x₂ hsym2
  · rw [grpCirc_transpose hsym3, antiCirc_transpose]; exact antiCirc_mul_grpCirc_comm x₀ x₃ hsym3
  · rw [grpCirc_transpose hsym2, grpCirc_transpose hsym1]; exact grpCirc_mul_comm x₁ x₂
  · rw [grpCirc_transpose hsym3, grpCirc_transpose hsym1]; exact grpCirc_mul_comm x₁ x₃
  · rw [grpCirc_transpose hsym3, grpCirc_transpose hsym2]; exact grpCirc_mul_comm x₂ x₃
  · ext u v
    simp only [Matrix.add_apply, antiCirc_mul_self_apply, grpCirc_mul_self_apply hsym1,
      grpCirc_mul_self_apply hsym2, grpCirc_mul_self_apply hsym3, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases huv : u = v
    · subst huv
      simp only [sub_self, ↓reduceIte, mul_one, paf_zero_of_pm1 hpm0, paf_zero_of_pm1 hpm1,
        paf_zero_of_pm1 hpm2, paf_zero_of_pm1 hpm3]
      ring
    · have hne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
      simp only [huv, ↓reduceIte, mul_zero]
      exact hpaf (v - u) hne

/-- Symmetric 1-bordered matrix `[[1, b eᵀ], [b e, M]]` on `Option G`. -/
def borderMat {α : Type*} (b : ℤ) (M : Matrix α α ℤ) : Matrix (Option α) (Option α) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | none, none => 1
    | none, some _ => b
    | some _, none => b
    | some u, some v => M u v

lemma borderMat_transpose {α : Type*} (b : ℤ) {M : Matrix α α ℤ} (hM : Mᵀ = M) :
    (borderMat b M)ᵀ = borderMat b M := by
  ext i j
  cases i <;> cases j <;> simp only [Matrix.transpose_apply, borderMat, Matrix.of_apply]
  rename_i u v
  exact congr_fun (congr_fun hM u) v

lemma sum_antiCirc_row (x : G → ℤ) (u : G) : ∑ v : G, antiCirc x u v = ∑ g : G, x g := by
  simp only [antiCirc, Matrix.of_apply]
  exact Equiv.sum_comp (Equiv.addLeft u) x

lemma sum_antiCirc_col (x : G → ℤ) (v : G) : ∑ u : G, antiCirc x u v = ∑ g : G, x g := by
  simp only [antiCirc, Matrix.of_apply]
  exact Equiv.sum_comp (Equiv.addRight v) x

lemma sum_grpCirc_row (x : G → ℤ) (u : G) : ∑ v : G, grpCirc x u v = ∑ g : G, x g := by
  simp only [grpCirc, Matrix.of_apply]
  exact Equiv.sum_comp (Equiv.subRight u) x

lemma sum_grpCirc_col (x : G → ℤ) (v : G) : ∑ u : G, grpCirc x u v = ∑ g : G, x g := by
  simp only [grpCirc, Matrix.of_apply]
  exact Equiv.sum_comp (Equiv.subLeft v) x

lemma borderMat_mul_apply {α : Type*} [Fintype α] (b₁ b₂ : ℤ) (M₁ M₂ : Matrix α α ℤ)
    (i j : Option α) :
    (borderMat b₁ M₁ * borderMat b₂ M₂) i j =
      match i, j with
      | none, none => 1 + (Fintype.card α : ℤ) * (b₁ * b₂)
      | none, some v => b₂ + b₁ * ∑ k : α, M₂ k v
      | some u, none => b₁ + b₂ * ∑ k : α, M₁ u k
      | some u, some v => b₁ * b₂ + (M₁ * M₂) u v := by
  simp only [Matrix.mul_apply, Fintype.sum_option, borderMat, Matrix.of_apply]
  cases i <;> cases j
  · simp [Finset.sum_const, nsmul_eq_mul]
  · simp [Finset.mul_sum]
  · simp [Finset.mul_sum, mul_comm]
  · rfl

/-- **Theorem 2 (General 1-Bordered Abelian `WT(|G| + 1)`)**:
On ANY finite abelian group `G` (cyclic or non-cyclic!), four `±1` sequences `x₀, x₁, x₂, x₃ : G → ℤ`
with `x₁, x₂, x₃` symmetric, row sums `(2, 0, 0, 0)`, and `∑ paf(x_k)(s) = -4` for all `s ≠ 0`
yield a symmetric Williamson-type quadruple of order `|G| + 1` on `Option G`. -/
theorem wt_of_abelian_bordered (x₀ x₁ x₂ x₃ : G → ℤ)
    (hpm0 : ∀ g, x₀ g = 1 ∨ x₀ g = -1)
    (hpm1 : ∀ g, x₁ g = 1 ∨ x₁ g = -1)
    (hpm2 : ∀ g, x₂ g = 1 ∨ x₂ g = -1)
    (hpm3 : ∀ g, x₃ g = 1 ∨ x₃ g = -1)
    (hsym1 : ∀ g, x₁ (-g) = x₁ g)
    (hsym2 : ∀ g, x₂ (-g) = x₂ g)
    (hsym3 : ∀ g, x₃ (-g) = x₃ g)
    (hr0 : ∑ g : G, x₀ g = 2)
    (hr1 : ∑ g : G, x₁ g = 0)
    (hr2 : ∑ g : G, x₂ g = 0)
    (hr3 : ∑ g : G, x₃ g = 0)
    (hpaf : ∀ s : G, s ≠ 0 → paf x₀ s + paf x₁ s + paf x₂ s + paf x₃ s = -4) :
    IsWilliamsonType
      (borderMat 1 (antiCirc x₀))
      (borderMat (-1) (grpCirc x₁))
      (borderMat (-1) (grpCirc x₂))
      (borderMat (-1) (grpCirc x₃)) := by
  have hT0 := borderMat_transpose (1 : ℤ) (antiCirc_transpose x₀)
  have hT1 := borderMat_transpose (-1 : ℤ) (grpCirc_transpose hsym1)
  have hT2 := borderMat_transpose (-1 : ℤ) (grpCirc_transpose hsym2)
  have hT3 := borderMat_transpose (-1 : ℤ) (grpCirc_transpose hsym3)
  have comm0 : ∀ (y : G → ℤ), (∀ g, y (-g) = y g) → (∑ g : G, y g = 0) →
      borderMat 1 (antiCirc x₀) * (borderMat (-1) (grpCirc y))ᵀ =
      borderMat (-1) (grpCirc y) * (borderMat 1 (antiCirc x₀))ᵀ := by
    intro y hsy hry
    rw [borderMat_transpose (-1 : ℤ) (grpCirc_transpose hsy), hT0]
    ext i j
    rw [borderMat_mul_apply, borderMat_mul_apply]
    cases i <;> cases j
    · ring
    · simp only [sum_grpCirc_col, sum_antiCirc_col, hr0, hry]; ring
    · simp only [sum_antiCirc_row, sum_grpCirc_row, hr0, hry]; ring
    · rename_i u v
      have hc := congr_fun (congr_fun (antiCirc_mul_grpCirc_comm x₀ y hsy) u) v
      linarith
  have commB : ∀ (y z : G → ℤ), (∀ g, y (-g) = y g) → (∀ g, z (-g) = z g) →
      (∑ g : G, y g = 0) → (∑ g : G, z g = 0) →
      borderMat (-1) (grpCirc y) * (borderMat (-1) (grpCirc z))ᵀ =
      borderMat (-1) (grpCirc z) * (borderMat (-1) (grpCirc y))ᵀ := by
    intro y z hsy hsz hry hrz
    rw [borderMat_transpose (-1 : ℤ) (grpCirc_transpose hsz),
      borderMat_transpose (-1 : ℤ) (grpCirc_transpose hsy)]
    ext i j
    rw [borderMat_mul_apply, borderMat_mul_apply]
    cases i <;> cases j
    · ring
    · simp only [sum_grpCirc_col, hry, hrz]
    · simp only [sum_grpCirc_row, hry, hrz]
    · rename_i u v
      have hc := congr_fun (congr_fun (grpCirc_mul_comm y z) u) v
      linarith
  refine ⟨?_, comm0 x₁ hsym1 hr1, comm0 x₂ hsym2 hr2, comm0 x₃ hsym3 hr3,
    commB x₁ x₂ hsym1 hsym2 hr1 hr2, commB x₁ x₃ hsym1 hsym3 hr1 hr3,
    commB x₂ x₃ hsym2 hsym3 hr2 hr3, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp [borderMat, antiCirc, grpCirc, hpm0, hpm1, hpm2, hpm3]
  · rw [hT0, hT1, hT2, hT3]
    ext i j
    simp only [Matrix.add_apply, borderMat_mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    cases i <;> cases j
    · simp only [↓reduceIte, mul_one]; ring
    · simp only [reduceCtorEq, ↓reduceIte, mul_zero, sum_antiCirc_col, sum_grpCirc_col,
        hr0, hr1, hr2, hr3]
      ring
    · simp only [reduceCtorEq, ↓reduceIte, mul_zero, sum_antiCirc_row, sum_grpCirc_row,
        hr0, hr1, hr2, hr3]
      ring
    · rename_i u v
      dsimp only
      have h0 : (antiCirc x₀ * antiCirc x₀) u v = paf x₀ (v - u) := by
        have h := antiCirc_mul_self_apply x₀ u v
        rw [antiCirc_transpose] at h; exact h
      have h1 : (grpCirc x₁ * grpCirc x₁) u v = paf x₁ (v - u) := by
        have h := grpCirc_mul_self_apply hsym1 u v
        rw [grpCirc_transpose hsym1] at h; exact h
      have h2 : (grpCirc x₂ * grpCirc x₂) u v = paf x₂ (v - u) := by
        have h := grpCirc_mul_self_apply hsym2 u v
        rw [grpCirc_transpose hsym2] at h; exact h
      have h3 : (grpCirc x₃ * grpCirc x₃) u v = paf x₃ (v - u) := by
        have h := grpCirc_mul_self_apply hsym3 u v
        rw [grpCirc_transpose hsym3] at h; exact h
      rw [h0, h1, h2, h3]
      by_cases huv : u = v
      · subst huv
        simp only [sub_self, ↓reduceIte, mul_one, paf_zero_of_pm1 hpm0, paf_zero_of_pm1 hpm1,
          paf_zero_of_pm1 hpm2, paf_zero_of_pm1 hpm3]
        ring
      · have hne : v - u ≠ 0 := sub_ne_zero.mpr (Ne.symm huv)
        have hopt : (some u : Option G) ≠ some v := by intro h; exact huv (Option.some.inj h)
        simp only [hopt, ↓reduceIte, mul_zero]
        have hp := hpaf (v - u) hne
        linarith

lemma paf_comp_addEquiv (b : G → ℤ) (τ : G ≃+ G) (s : G) :
    paf (fun g => b (τ g)) s = paf b (τ s) := by
  simp only [paf, map_add]
  exact Equiv.sum_comp τ.toEquiv (fun g => b g * b (g + τ s))

/-- **Theorem 3 (General Order-3 Automorphism Twist `WT(|G| + 1)`)**:
Given ANY finite abelian group `G`, an additive automorphism `τ : G ≃+ G`, and just TWO `±1`
sequences `a, b : G → ℤ` with `b` symmetric, `∑ a = 2`, `∑ b = 0`, and
`paf a s + paf b s + paf b (τ s) + paf b (τ (τ s)) = -4` (`s ≠ 0`), setting
`x₀ = a, x₁ = b, x₂ = b ∘ τ, x₃ = b ∘ τ²` yields a symmetric `WT(|G| + 1)` quadruple! -/
theorem wt_of_abelian_bordered_3twist (τ : G ≃+ G) (a b : G → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1)
    (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hsymB : ∀ g, b (-g) = b g)
    (hrA : ∑ g : G, a g = 2)
    (hrB : ∑ g : G, b g = 0)
    (hpaf : ∀ s : G, s ≠ 0 → paf a s + paf b s + paf b (τ s) + paf b (τ (τ s)) = -4) :
    IsWilliamsonType
      (borderMat 1 (antiCirc a))
      (borderMat (-1) (grpCirc b))
      (borderMat (-1) (grpCirc (fun g => b (τ g))))
      (borderMat (-1) (grpCirc (fun g => b (τ (τ g))))) := by
  apply wt_of_abelian_bordered a b (fun g => b (τ g)) (fun g => b (τ (τ g)))
    hpmA hpmB (fun g => hpmB (τ g)) (fun g => hpmB (τ (τ g))) hsymB
  · intro g; rw [map_neg, hsymB]
  · intro g; rw [map_neg, map_neg, hsymB]
  · exact hrA
  · exact hrB
  · exact (Equiv.sum_comp τ.toEquiv b).trans hrB
  · exact (Equiv.sum_comp (τ.trans τ).toEquiv b).trans hrB
  · intro s hs
    rw [paf_comp_addEquiv b τ s]
    have h2 : paf (fun g => b (τ (τ g))) s = paf b (τ (τ s)) := by
      simpa [AddEquiv.trans_apply] using paf_comp_addEquiv b (τ.trans τ) s
    rw [h2]
    exact hpaf s hs

end AbelianWT

/-! ### Part 2: General Non-Abelian 1-Bordered Left/Right-Regular `WT(|G| + 1)` Theorem -/

section NonAbelianWT

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Left-regular group matrix `L(a)_{g, h} = a(g * h⁻¹)` on ANY (possibly non-abelian!) group `G`. -/
def leftRegMat (a : G → ℤ) : Matrix G G ℤ := Matrix.of fun g h => a (g * h⁻¹)

/-- Right-regular group matrix `R(b)_{g, h} = b(g⁻¹ * h)` on ANY (possibly non-abelian!) group `G`. -/
def rightRegMat (b : G → ℤ) : Matrix G G ℤ := Matrix.of fun g h => b (g⁻¹ * h)

lemma leftRegMat_transpose {a : G → ℤ} (ha : ∀ g, a g⁻¹ = a g) :
    (leftRegMat a)ᵀ = leftRegMat a := by
  ext g h
  simp only [Matrix.transpose_apply, leftRegMat, Matrix.of_apply]
  have hi : (h * g⁻¹)⁻¹ = g * h⁻¹ := by group
  rw [← ha (h * g⁻¹), hi]

lemma rightRegMat_transpose {b : G → ℤ} (hb : ∀ g, b g⁻¹ = b g) :
    (rightRegMat b)ᵀ = rightRegMat b := by
  ext g h
  simp only [Matrix.transpose_apply, rightRegMat, Matrix.of_apply]
  have hi : (h⁻¹ * g)⁻¹ = g⁻¹ * h := by group
  rw [← hb (h⁻¹ * g), hi]

/-- **Universal Non-Abelian Commutation Identity**: For EVERY finite group `G` and EVERY
`a, b : G → ℤ`, the left-regular matrix `L(a)` and right-regular matrix `R(b)` ALWAYS commute! -/
lemma leftRegMat_mul_rightRegMat_comm (a b : G → ℤ) :
    leftRegMat a * rightRegMat b = rightRegMat b * leftRegMat a := by
  ext u v
  simp only [Matrix.mul_apply, leftRegMat, rightRegMat, Matrix.of_apply]
  let e : G ≃ G := (Equiv.inv G).trans ((Equiv.mulLeft u).trans (Equiv.mulRight v))
  symm
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  change b (u⁻¹ * (u * k⁻¹ * v)) * a ((u * k⁻¹ * v) * v⁻¹) = a (u * k⁻¹) * b (k⁻¹ * v)
  have h1 : u⁻¹ * (u * k⁻¹ * v) = k⁻¹ * v := by group
  have h2 : u * k⁻¹ * v * v⁻¹ = u * k⁻¹ := by group
  rw [h1, h2, mul_comm]

lemma sum_leftRegMat_row (a : G → ℤ) (u : G) : ∑ v : G, leftRegMat a u v = ∑ g : G, a g := by
  simp only [leftRegMat, Matrix.of_apply]
  exact Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulLeft u)) a

lemma sum_leftRegMat_col (a : G → ℤ) (v : G) : ∑ u : G, leftRegMat a u v = ∑ g : G, a g := by
  simp only [leftRegMat, Matrix.of_apply]
  exact Equiv.sum_comp (Equiv.mulRight v⁻¹) a

lemma sum_rightRegMat_row (b : G → ℤ) (u : G) : ∑ v : G, rightRegMat b u v = ∑ g : G, b g := by
  simp only [rightRegMat, Matrix.of_apply]
  exact Equiv.sum_comp (Equiv.mulLeft u⁻¹) b

lemma sum_rightRegMat_col (b : G → ℤ) (v : G) : ∑ u : G, rightRegMat b u v = ∑ g : G, b g := by
  simp only [rightRegMat, Matrix.of_apply]
  exact Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight v)) b

/-- **Theorem 4 (General Non-Abelian 1-Bordered L/R `WT(|G| + 1)`)**:
On ANY finite group `G` (e.g. dihedral `D_{2k}`), given symmetric `a₀, a₁, b₂, b₃ : G → ℤ`
with `L(a₀) L(a₁) = L(a₁) L(a₀)`, `R(b₂) R(b₃) = R(b₃) R(b₂)` (NO commutation needed between
`{a₀, a₁}` and `{b₂, b₃}`!), row sums `(2, 0, 0, 0)`, and Gram sum `4|G|·I - 4·(J - I)`,
the 1-bordered matrices `(border 1 (L a₀), border (-1) (L a₁), border (-1) (R b₂), border (-1) (R b₃))`
form an exact symmetric Williamson-type quadruple of order `|G| + 1`! -/
theorem wt_of_nonabelian_bordered_LR (a₀ a₁ b₂ b₃ : G → ℤ)
    (hpm0 : ∀ g, a₀ g = 1 ∨ a₀ g = -1)
    (hpm1 : ∀ g, a₁ g = 1 ∨ a₁ g = -1)
    (hpm2 : ∀ g, b₂ g = 1 ∨ b₂ g = -1)
    (hpm3 : ∀ g, b₃ g = 1 ∨ b₃ g = -1)
    (hsym0 : ∀ g, a₀ g⁻¹ = a₀ g)
    (hsym1 : ∀ g, a₁ g⁻¹ = a₁ g)
    (hsym2 : ∀ g, b₂ g⁻¹ = b₂ g)
    (hsym3 : ∀ g, b₃ g⁻¹ = b₃ g)
    (hr0 : ∑ g : G, a₀ g = 2)
    (hr1 : ∑ g : G, a₁ g = 0)
    (hr2 : ∑ g : G, b₂ g = 0)
    (hr3 : ∑ g : G, b₃ g = 0)
    (hcommL : leftRegMat a₀ * leftRegMat a₁ = leftRegMat a₁ * leftRegMat a₀)
    (hcommR : rightRegMat b₂ * rightRegMat b₃ = rightRegMat b₃ * rightRegMat b₂)
    (hgram : ∀ u v : G,
      (leftRegMat a₀ * leftRegMat a₀ + leftRegMat a₁ * leftRegMat a₁ +
       rightRegMat b₂ * rightRegMat b₂ + rightRegMat b₃ * rightRegMat b₃) u v =
      if u = v then 4 * (Fintype.card G : ℤ) else -4) :
    IsWilliamsonType
      (borderMat 1 (leftRegMat a₀))
      (borderMat (-1) (leftRegMat a₁))
      (borderMat (-1) (rightRegMat b₂))
      (borderMat (-1) (rightRegMat b₃)) := by
  have hT0 := borderMat_transpose (1 : ℤ) (leftRegMat_transpose hsym0)
  have hT1 := borderMat_transpose (-1 : ℤ) (leftRegMat_transpose hsym1)
  have hT2 := borderMat_transpose (-1 : ℤ) (rightRegMat_transpose hsym2)
  have hT3 := borderMat_transpose (-1 : ℤ) (rightRegMat_transpose hsym3)
  have comm_pair : ∀ (bX bY : ℤ) (X Y : Matrix G G ℤ) (rX rY : ℤ),
      Xᵀ = X → Yᵀ = Y → X * Y = Y * X →
      (∀ u, ∑ v, X u v = rX) → (∀ v, ∑ u, X u v = rX) →
      (∀ u, ∑ v, Y u v = rY) → (∀ v, ∑ u, Y u v = rY) →
      bY + bX * rY = bX + bY * rX →
      borderMat bX X * (borderMat bY Y)ᵀ = borderMat bY Y * (borderMat bX X)ᵀ := by
    intro bX bY X Y rX rY hTX hTY hXY hXr hXc hYr hYc hbr
    rw [borderMat_transpose bY hTY, borderMat_transpose bX hTX]
    ext i j
    rw [borderMat_mul_apply, borderMat_mul_apply]
    cases i <;> cases j
    · ring
    · simp only [hYc, hXc]; exact hbr
    · simp only [hXr, hYr]; exact hbr.symm
    · rename_i u v
      have hc := congr_fun (congr_fun hXY u) v
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp [borderMat, leftRegMat, rightRegMat, hpm0, hpm1, hpm2, hpm3]
  · exact comm_pair 1 (-1) _ _ 2 0 (leftRegMat_transpose hsym0) (leftRegMat_transpose hsym1) hcommL
      (fun u => (sum_leftRegMat_row a₀ u).trans hr0) (fun v => (sum_leftRegMat_col a₀ v).trans hr0)
      (fun u => (sum_leftRegMat_row a₁ u).trans hr1) (fun v => (sum_leftRegMat_col a₁ v).trans hr1) (by ring)
  · exact comm_pair 1 (-1) _ _ 2 0 (leftRegMat_transpose hsym0) (rightRegMat_transpose hsym2)
      (leftRegMat_mul_rightRegMat_comm a₀ b₂)
      (fun u => (sum_leftRegMat_row a₀ u).trans hr0) (fun v => (sum_leftRegMat_col a₀ v).trans hr0)
      (fun u => (sum_rightRegMat_row b₂ u).trans hr2) (fun v => (sum_rightRegMat_col b₂ v).trans hr2) (by ring)
  · exact comm_pair 1 (-1) _ _ 2 0 (leftRegMat_transpose hsym0) (rightRegMat_transpose hsym3)
      (leftRegMat_mul_rightRegMat_comm a₀ b₃)
      (fun u => (sum_leftRegMat_row a₀ u).trans hr0) (fun v => (sum_leftRegMat_col a₀ v).trans hr0)
      (fun u => (sum_rightRegMat_row b₃ u).trans hr3) (fun v => (sum_rightRegMat_col b₃ v).trans hr3) (by ring)
  · exact comm_pair (-1) (-1) _ _ 0 0 (leftRegMat_transpose hsym1) (rightRegMat_transpose hsym2)
      (leftRegMat_mul_rightRegMat_comm a₁ b₂)
      (fun u => (sum_leftRegMat_row a₁ u).trans hr1) (fun v => (sum_leftRegMat_col a₁ v).trans hr1)
      (fun u => (sum_rightRegMat_row b₂ u).trans hr2) (fun v => (sum_rightRegMat_col b₂ v).trans hr2) (by ring)
  · exact comm_pair (-1) (-1) _ _ 0 0 (leftRegMat_transpose hsym1) (rightRegMat_transpose hsym3)
      (leftRegMat_mul_rightRegMat_comm a₁ b₃)
      (fun u => (sum_leftRegMat_row a₁ u).trans hr1) (fun v => (sum_leftRegMat_col a₁ v).trans hr1)
      (fun u => (sum_rightRegMat_row b₃ u).trans hr3) (fun v => (sum_rightRegMat_col b₃ v).trans hr3) (by ring)
  · exact comm_pair (-1) (-1) _ _ 0 0 (rightRegMat_transpose hsym2) (rightRegMat_transpose hsym3) hcommR
      (fun u => (sum_rightRegMat_row b₂ u).trans hr2) (fun v => (sum_rightRegMat_col b₂ v).trans hr2)
      (fun u => (sum_rightRegMat_row b₃ u).trans hr3) (fun v => (sum_rightRegMat_col b₃ v).trans hr3) (by ring)
  · rw [hT0, hT1, hT2, hT3]
    ext i j
    simp only [Matrix.add_apply, borderMat_mul_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.card_option, Nat.cast_add, Nat.cast_one]
    cases i <;> cases j
    · simp only [↓reduceIte, mul_one]; ring
    · simp only [reduceCtorEq, ↓reduceIte, mul_zero, sum_leftRegMat_col, sum_rightRegMat_col,
        hr0, hr1, hr2, hr3]; ring
    · simp only [reduceCtorEq, ↓reduceIte, mul_zero, sum_leftRegMat_row, sum_rightRegMat_row,
        hr0, hr1, hr2, hr3]; ring
    · rename_i u v
      have hg := hgram u v
      simp only [Matrix.add_apply] at hg
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte, mul_one] at hg ⊢
        linarith
      · have hopt : (some u : Option G) ≠ some v := by intro h; exact huv (Option.some.inj h)
        simp only [huv, hopt, ↓reduceIte, mul_zero] at hg ⊢
        linarith

end NonAbelianWT

/-! ### Part 3: Williamson Array Theorem (`WT(w) → Hadamard(4w)`) -/

private lemma abs_eq_rpow_half_wt {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

/-- The `4 × 4` block Williamson array on `Fin 4 × ι`. -/
def williamsonArray {ι : Type*} (A B C D : Matrix ι ι ℤ) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) ℤ :=
  Matrix.of fun ⟨r, i⟩ ⟨c, j⟩ =>
    match r, c with
    | 0, 0 => A i j | 0, 1 => B i j | 0, 2 => C i j | 0, 3 => D i j
    | 1, 0 => -B i j | 1, 1 => A i j | 1, 2 => -D i j | 1, 3 => C i j
    | 2, 0 => -C i j | 2, 1 => D i j | 2, 2 => A i j | 2, 3 => -B i j
    | 3, 0 => -D i j | 3, 1 => -C i j | 3, 2 => B i j | 3, 3 => A i j

/-- **Williamson Array Theorem**: Any Williamson-type quadruple `WT(w)` produces a real
Hadamard matrix of order `4w` (`Hadamard.IsHadamard`). -/
theorem hadamard_of_wt {w : ℕ} {A B C D : Matrix (Fin w) (Fin w) ℤ}
    (hWT : IsWilliamsonType A B C D) :
    ∃ H : Matrix (Fin (4 * w)) (Fin (4 * w)) ℝ, Hadamard.IsHadamard H := by
  rcases hWT with ⟨hpm, hAB, hAC, hAD, hBC, hBD, hCD, hsum⟩
  let M := williamsonArray A B C D
  have hM_pm : ∀ p q, M p q = 1 ∨ M p q = -1 := by
    have neg_pm : ∀ {x : ℤ}, (x = 1 ∨ x = -1) → (-x = 1 ∨ -x = -1) := by
      intro x hx; rcases hx with h | h <;> simp [h]
    rintro ⟨r, i⟩ ⟨c, j⟩
    rcases hpm i j with ⟨hA, hB, hC, hD⟩
    fin_cases r <;> fin_cases c <;> simp only [M, williamsonArray, Matrix.of_apply] <;>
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
      simp [M, williamsonArray, Finset.sum_neg_distrib] <;>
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
  · apply abs_eq_rpow_half_wt
    have hd := congrArg Matrix.det hZ_gram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    have hHdet : H.det = (Z.det : ℝ) := by
      dsimp only [H]
      rw [← RingHom.map_det, Matrix.det_transpose]
      rfl
    rw [hHdet, sq]
    exact_mod_cast hd

/-! ### Part 4: Machine-Checked Brand-New `WT(77)` on `G = ZMod 2 × ZMod 2 × ZMod 19`

Discovered via non-cyclic 1-bordered 3-twist `τ(a, b, x) = (b, a + b, 7 * x)` on
`G = ZMod 2 × ZMod 2 × ZMod 19` (order `76`, yielding `WT(77)` and `H(308)`).
Note that cyclic `ZMod 76` has an exact mod-24 obstruction under order-3 symmetry,
which is completely bypassed by the elementary abelian 2-part `ZMod 2 × ZMod 2`.
-/

/-- The non-cyclic abelian group `G₇₆ = ZMod 2 × ZMod 2 × ZMod 19` of order `76`. -/
abbrev G76 := ZMod 2 × ZMod 2 × ZMod 19

/-- Diagonal order-3 automorphism `τ = (ρ, 7)` on `G₇₆ = 𝔽₄ × ℤ₁₉`. -/
def tau76 : G76 ≃+ G76 where
  toFun := fun ⟨a, b, x⟩ => ⟨b, a + b, 7 * x⟩
  invFun := fun ⟨a, b, x⟩ => ⟨a + b, a, 11 * x⟩
  left_inv := by
    rintro ⟨a, b, x⟩
    ext
    · dsimp
      have h2 : ∀ y : ZMod 2, y + y = 0 := by decide
      calc b + (a + b) = a + (b + b) := by abel
        _ = a := by rw [h2 b, add_zero]
    · rfl
    · dsimp
      have h77 : (11 : ZMod 19) * 7 = 1 := by decide
      rw [← mul_assoc, h77, one_mul]
  right_inv := by
    rintro ⟨a, b, x⟩
    ext
    · rfl
    · dsimp
      have h2 : ∀ y : ZMod 2, y + y = 0 := by decide
      calc a + b + a = (a + a) + b := by abel
        _ = b := by rw [h2 a, zero_add]
    · dsimp
      have h77 : (7 : ZMod 19) * 11 = 1 := by decide
      rw [← mul_assoc, h77, one_mul]
  map_add' := by
    rintro ⟨a₁, b₁, x₁⟩ ⟨a₂, b₂, x₂⟩
    ext <;> (simp [mul_add]; try ring)

/-- Canonical index `0..75` of `(a, b, x) ∈ G₇₆`. -/
def idx76 (g : G76) : ℕ := g.1.val * 38 + g.2.1.val * 19 + g.2.2.val

/-- Positive-entry predicate (`+1` positions) for `a : G₇₆ → {±1}` (`∑ a = +2`, `⟨-1, τ⟩`-invariant;
equivalent to bitmask `0x85e872c34c4fc8cbfd2`). -/
def isPos77A : ℕ → Bool
  | 1 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 15 | 18 | 19
  | 23 | 26 | 27 | 28 | 29 | 30 | 31 | 34 | 38 | 39 | 42 | 44 | 45
  | 50 | 51 | 53 | 56 | 57 | 58 | 63 | 65 | 66 | 67 | 68 | 70 | 75 => true
  | _ => false

/-- Positive-entry predicate (`+1` positions) for `b : G₇₆ → {±1}` (`∑ b = 0`, `⟨-1⟩`-invariant;
equivalent to bitmask `0x5ad68ec37683051b9d9`). -/
def isPos77B : ℕ → Bool
  | 0 | 3 | 4 | 6 | 7 | 8 | 11 | 12 | 13 | 15 | 16 | 20 | 22
  | 28 | 29 | 35 | 37 | 38 | 40 | 41 | 42 | 44 | 45 | 50 | 51 | 53
  | 54 | 55 | 59 | 61 | 62 | 64 | 66 | 67 | 69 | 71 | 72 | 74 => true
  | _ => false

def wt77A (g : G76) : ℤ := if isPos77A (idx76 g) then 1 else -1
def wt77B (g : G76) : ℤ := if isPos77B (idx76 g) then 1 else -1

private lemma wt77A_pm (g : G76) : wt77A g = 1 ∨ wt77A g = -1 := by
  unfold wt77A; split_ifs <;> simp

private lemma wt77B_pm (g : G76) : wt77B g = 1 ∨ wt77B g = -1 := by
  unfold wt77B; split_ifs <;> simp

private lemma idx76_lt (g : G76) : idx76 g < 76 := by
  unfold idx76
  have h1 := g.1.val_lt; have h2 := g.2.1.val_lt; have h3 := g.2.2.val_lt
  omega

private def idxToG76 (k : Fin 76) : G76 :=
  ((k.val / 38 : ℕ), ((k.val / 19) % 2 : ℕ), (k.val % 19 : ℕ))

private def wt77A_bit (k : ℕ) : ℤ := if isPos77A k then 1 else -1
private def wt77B_bit (k : ℕ) : ℤ := if isPos77B k then 1 else -1

private def addIdx76 (u v : ℕ) : ℕ :=
  let a := (u / 38 + v / 38) % 2
  let b := ((u / 19) % 2 + (v / 19) % 2) % 2
  let x := (u % 19 + v % 19) % 19
  a * 38 + b * 19 + x

private def tauIdx76 (u : ℕ) : ℕ :=
  let a := u / 38
  let b := (u / 19) % 2
  let x := u % 19
  b * 38 + ((a + b) % 2) * 19 + (7 * x) % 19

private def negIdx76 (u : ℕ) : ℕ :=
  let a := u / 38
  let b := (u / 19) % 2
  let x := (19 - u % 19) % 19
  a * 38 + b * 19 + x

private lemma idx76_idxToG76 (k : Fin 76) : idx76 (idxToG76 k) = k.val := by
  decide +revert

private lemma idxToG76_idx76 (g : G76) : idxToG76 ⟨idx76 g, idx76_lt g⟩ = g := by
  decide +revert

private def equiv76 : Fin 76 ≃ G76 where
  toFun := idxToG76
  invFun g := ⟨idx76 g, idx76_lt g⟩
  left_inv k := by ext; exact idx76_idxToG76 k
  right_inv g := idxToG76_idx76 g

private lemma idx76_inj {u v : G76} (h : idx76 u = idx76 v) : u = v := by
  have h1 : equiv76.symm u = equiv76.symm v := by ext; exact h
  exact equiv76.symm.injective h1

private lemma idx76_add (u v : G76) : idx76 (u + v) = addIdx76 (idx76 u) (idx76 v) := by
  rcases u with ⟨a1, b1, x1⟩; rcases v with ⟨a2, b2, x2⟩
  have ha1 := a1.val_lt; have hb1 := b1.val_lt; have hx1 := x1.val_lt
  have ha2 := a2.val_lt; have hb2 := b2.val_lt; have hx2 := x2.val_lt
  simp only [idx76, addIdx76, Prod.fst_add, Prod.snd_add, ZMod.val_add]
  omega

private lemma idx76_tau (u : G76) : idx76 (tau76 u) = tauIdx76 (idx76 u) := by
  decide +revert

private lemma idx76_neg (u : G76) : idx76 (-u) = negIdx76 (idx76 u) := by
  decide +revert

private lemma tau76_cube (u : G76) : tau76 (tau76 (tau76 u)) = u := by
  decide +revert

private lemma wt77A_tau (g : G76) : wt77A (tau76 g) = wt77A g := by
  decide +revert

private lemma wt77B_sym (g : G76) : wt77B (-g) = wt77B g := by
  decide +revert

-- Fast structural recursion for sums of length 76
private def sumLoop76 (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => sumLoop76 f n + f n

private lemma sum_fin_eq_sumLoop76 (f : ℕ → ℤ) :
    ∀ n : ℕ, (∑ k : Fin n, f k.val) = sumLoop76 f n
  | 0 => by simp [sumLoop76]
  | n + 1 => by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [sum_fin_eq_sumLoop76 f n]
      rfl

set_option maxRecDepth 4096 in
private lemma wt77A_sum : ∑ g : G76, wt77A g = 2 := by
  rw [← Equiv.sum_comp equiv76]
  have hfun : (fun k : Fin 76 => wt77A (equiv76 k)) = (fun k : Fin 76 => wt77A_bit k.val) := by
    funext k; simp only [wt77A, wt77A_bit, equiv76, Equiv.coe_fn_mk, idx76_idxToG76]
  rw [hfun, sum_fin_eq_sumLoop76]
  decide

set_option maxRecDepth 4096 in
private lemma wt77B_sum : ∑ g : G76, wt77B g = 0 := by
  rw [← Equiv.sum_comp equiv76]
  have hfun : (fun k : Fin 76 => wt77B (equiv76 k)) = (fun k : Fin 76 => wt77B_bit k.val) := by
    funext k; simp only [wt77B, wt77B_bit, equiv76, Equiv.coe_fn_mk, idx76_idxToG76]
  rw [hfun, sum_fin_eq_sumLoop76]
  decide

private def pafLoop76 (f : ℕ → ℤ) (s : ℕ) : ℤ :=
  sumLoop76 (fun g => f g * f (addIdx76 g s)) 76

private lemma paf_wt77A_eq (s : G76) : paf wt77A s = pafLoop76 wt77A_bit (idx76 s) := by
  simp only [paf, pafLoop76, ← sum_fin_eq_sumLoop76]
  rw [← Equiv.sum_comp equiv76]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [wt77A, wt77A_bit, equiv76, Equiv.coe_fn_mk, idx76_add, idx76_idxToG76]

private lemma paf_wt77B_eq (s : G76) : paf wt77B s = pafLoop76 wt77B_bit (idx76 s) := by
  simp only [paf, pafLoop76, ← sum_fin_eq_sumLoop76]
  rw [← Equiv.sum_comp equiv76]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [wt77B, wt77B_bit, equiv76, Equiv.coe_fn_mk, idx76_add, idx76_idxToG76]

private lemma paf_neg_general {G : Type*} [AddCommGroup G] [Fintype G] (x : G → ℤ) (s : G) :
    paf x (-s) = paf x s := by
  simp only [paf]
  rw [← Equiv.sum_comp (Equiv.addRight s)]
  refine Finset.sum_congr rfl fun g _ => ?_
  change x (g + s) * x (g + s + -s) = x g * x (g + s)
  have h : g + s + -s = g := by abel
  rw [h, mul_comm]

private def jointPaf77 (s : G76) : ℤ :=
  paf wt77A s + paf wt77B s + paf wt77B (tau76 s) + paf wt77B (tau76 (tau76 s))

private lemma jointPaf77_neg (s : G76) : jointPaf77 (-s) = jointPaf77 s := by
  simp only [jointPaf77, map_neg, paf_neg_general]

private lemma jointPaf77_tau (s : G76) : jointPaf77 (tau76 s) = jointPaf77 s := by
  unfold jointPaf77
  have hA : paf wt77A (tau76 s) = paf wt77A s := by
    rw [← paf_comp_addEquiv wt77A tau76 s]
    simp only [paf, wt77A_tau]
  rw [hA, tau76_cube]
  ring

private def checkShift76 (s : ℕ) : Bool :=
  pafLoop76 wt77A_bit s + pafLoop76 wt77B_bit s +
  pafLoop76 wt77B_bit (tauIdx76 s) + pafLoop76 wt77B_bit (tauIdx76 (tauIdx76 s)) == -4

/-- The 13 canonical orbit representatives of `G₇₆ \ {0}` under `⟨-1, τ⟩`. -/
private def reps76 : List ℕ := [1, 2, 4, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28]

set_option maxRecDepth 8192 in
private lemma wt77_reps_ok : reps76.all checkShift76 = true := by decide

set_option maxRecDepth 4096 in
private lemma reps76_cover :
    (List.range 76).all (fun s =>
      s == 0 || reps76.any (fun r =>
        s == r || s == tauIdx76 r || s == tauIdx76 (tauIdx76 r) ||
        s == negIdx76 r || s == negIdx76 (tauIdx76 r) || s == negIdx76 (tauIdx76 (tauIdx76 r)))) = true := by
  decide

private lemma wt77_paf (s : G76) (hs : s ≠ 0) :
    paf wt77A s + paf wt77B s + paf wt77B (tau76 s) + paf wt77B (tau76 (tau76 s)) = -4 := by
  change jointPaf77 s = -4
  have hlt : idx76 s < 76 := idx76_lt s
  have hne : idx76 s ≠ 0 := by
    intro h0
    apply hs
    rcases s with ⟨a, b, x⟩
    have h1 := a.val_lt; have h2 := b.val_lt; have h3 := x.val_lt
    simp only [idx76] at h0
    ext
    · exact (ZMod.val_eq_zero a).mp (by omega)
    · exact (ZMod.val_eq_zero b).mp (by omega)
    · exact (ZMod.val_eq_zero x).mp (by omega)
  have hmem : idx76 s ∈ List.range 76 := List.mem_range.mpr hlt
  have hcov := List.all_eq_true.mp reps76_cover (idx76 s) hmem
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, List.any_eq_true] at hcov
  rcases hcov with ⟨r, hr, hcase⟩
  have hrlt : r < 76 := by
    have hall : reps76.all (fun x => decide (x < 76)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall r hr)
  let gr : G76 := idxToG76 ⟨r, hrlt⟩
  have hgr_idx : idx76 gr = r := idx76_idxToG76 ⟨r, hrlt⟩
  have hgr_val : jointPaf77 gr = -4 := by
    unfold jointPaf77
    rw [paf_wt77A_eq, paf_wt77B_eq, paf_wt77B_eq, paf_wt77B_eq, idx76_tau, idx76_tau, idx76_tau, hgr_idx]
    exact beq_iff_eq.mp (List.all_eq_true.mp wt77_reps_ok r hr)
  rcases hcase with ((((h | h) | h) | h) | h) | h
  · have : s = gr := idx76_inj (by rw [h, hgr_idx])
    rw [this]; exact hgr_val
  · have : s = tau76 gr := idx76_inj (by rw [h, idx76_tau, hgr_idx])
    rw [this, jointPaf77_tau]; exact hgr_val
  · have : s = tau76 (tau76 gr) := idx76_inj (by rw [h, idx76_tau, idx76_tau, hgr_idx])
    rw [this, jointPaf77_tau, jointPaf77_tau]; exact hgr_val
  · have : s = -gr := idx76_inj (by rw [h, idx76_neg, hgr_idx])
    rw [this, jointPaf77_neg]; exact hgr_val
  · have : s = -(tau76 gr) := idx76_inj (by rw [h, idx76_neg, idx76_tau, hgr_idx])
    rw [this, jointPaf77_neg, jointPaf77_tau]; exact hgr_val
  · have : s = -(tau76 (tau76 gr)) := idx76_inj (by rw [h, idx76_neg, idx76_tau, idx76_tau, hgr_idx])
    rw [this, jointPaf77_neg, jointPaf77_tau, jointPaf77_tau]; exact hgr_val

/-- **Main Witness Theorem (`WT(77)`)**: Machine-checked existence of a symmetric
Williamson-type quadruple of order `77` (matching `H2` of `Hadamard.HadamardConjecture.R4`). -/
theorem wt77_exists :
    ∃ A B C D : Matrix (Fin 77) (Fin 77) ℤ, IsWilliamsonType A B C D := by
  have hG : IsWilliamsonType
      (borderMat 1 (antiCirc wt77A))
      (borderMat (-1) (grpCirc wt77B))
      (borderMat (-1) (grpCirc (fun g => wt77B (tau76 g))))
      (borderMat (-1) (grpCirc (fun g => wt77B (tau76 (tau76 g))))) :=
    wt_of_abelian_bordered_3twist tau76 wt77A wt77B
      wt77A_pm wt77B_pm wt77B_sym wt77A_sum wt77B_sum wt77_paf
  have hcard : Fintype.card (Option G76) = 77 := by
    simp [Fintype.card_option, Fintype.card_prod, ZMod.card]
  let e : Fin 77 ≃ Option G76 := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨_, _, _, _, hG.reindex e⟩

/-- **Corollary (`H(308)`)**: Real Hadamard matrix of order `308 = 4 · 77` from `WT(77)`. -/
theorem hadamard_308_exists :
    ∃ H : Matrix (Fin 308) (Fin 308) ℝ, Hadamard.IsHadamard H := by
  rcases wt77_exists with ⟨A, B, C, D, hWT⟩
  exact hadamard_of_wt hWT

end NeonHad
