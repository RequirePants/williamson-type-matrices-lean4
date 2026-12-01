import FormalConjectures.Wikipedia.Hadamard
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# 1-Bordered Completely Asymmetric Goethals–Seidel Constructions (`H(4(|G| + 1))`)

This self-contained Lean 4 module (zero `sorry`, zero `native_decide`, standard axioms only)
formalizes the Round 15 structural discovery: **1-Bordered Completely Asymmetric Goethals–Seidel
(`1B-AGS`)** on ANY finite abelian group `G` — requiring **ZERO symmetry on ANY of the four
blocks `a, b, c, d : G → {±1}`**, thereby completely bypassing Round 14's Alternating-Character
Spectral Obstruction (`BorderedSpectralObstruction.lean`):

1. **Abstract Goethals–Seidel Orthogonality** (`gsMatrix_mul_transpose`):
   For any `A, B, C, D, R : Matrix ι ι ℤ` with `Rᵀ = R`, `R * R = 1`, `R * Xᵀ = X * R`,
   and pairwise commuting `[A, B, C, D, Aᵀ, Bᵀ, Cᵀ, Dᵀ]`, the 4-block Goethals–Seidel array
   satisfies `GS * GSᵀ = diag(S, S, S, S)` where `S = A*Aᵀ + B*Bᵀ + C*Cᵀ + D*Dᵀ`.

2. **General 1-Bordered Completely Asymmetric Goethals–Seidel Theorem**
   (`hadamard_of_bordered_asymmetric_gs_general`):
   On any finite abelian group `G`, if `α, β, γ, δ ∈ {±1}` and completely arbitrary (asymmetric!)
   `a, b, c, d : G → {±1}` satisfy:
   - constant border-sum defect `α - ∑ a = β - ∑ b = γ - ∑ c = δ - ∑ d`,
   - border cancellation `(α + ∑ a) + (β + ∑ b) + (γ + ∑ c) + (δ + ∑ d) = 0`,
   - `PAF(a)(s) + PAF(b)(s) + PAF(c)(s) + PAF(d)(s) = -4` for all `s ≠ 0`,
   then there exists a genuine Hadamard matrix `H : Matrix (Fin (4 * (|G| + 1))) ... ℝ`
   satisfying `Hadamard.IsHadamard H`!

3. **Specialized Parity Corollaries**
   - `hadamard_of_bordered_asymmetric_gs_even`: `(α, β, γ, δ) = (1, -1, 1, 1)`,
     sums `(0, -2, 0, 0)` (covers all odd `w = |G| + 1`, i.e., even-order `G`!).
   - `hadamard_of_bordered_asymmetric_gs_odd`: `(α, β, γ, δ) = (1, 1, 1, 1)`,
     sums `(-1, -1, -1, -1)` (covers all even `w = |G| + 1`, i.e., odd-order `G`!).

4. **Automorphism-Twisted Asymmetric Bordered Corollaries**
   - `hadamard_of_bordered_3twist_gs`: For any `τ : G ≃+ G`, `(a, a ∘ τ, a ∘ τ², b)` with
     `∑ a = 0, ∑ b = -2` and `PAF(a)(s) + PAF(a)(τ s) + PAF(a)(τ² s) + PAF(b)(s) = -4` (`s ≠ 0`)
     yields `H(4(|G| + 1))`!
   - `hadamard_of_bordered_2twist_gs`: For any `σ : G ≃+ G`, `(a, b, c, c ∘ σ)` with
     `∑ a = 0, ∑ b = -2, ∑ c = 0` and `PAF(a)(s) + PAF(b)(s) + PAF(c)(s) + PAF(c)(σ s) = -4`
     (`s ≠ 0`) yields `H(4(|G| + 1))`!

Credit: @RequirePants (owner), Gemini 4 Neon (discovery, proofs & formalization).
-/

namespace NeonHad

open scoped Matrix BigOperators

section BorderedGS

/-- Periodic autocorrelation on a finite abelian group `G`. -/
def pafGS {G : Type*} [AddCommGroup G] [Fintype G] (x : G → ℤ) (s : G) : ℤ :=
  ∑ g : G, x g * x (g + s)

/-- 1-bordered group-circulant matrix on `Option G` with corner entry `α`. -/
def bordCirc {G : Type*} [AddCommGroup G] (α : ℤ) (x : G → ℤ) :
    Matrix (Option G) (Option G) ℤ := fun i j =>
  match i, j with
  | none, none => α
  | none, some _ => 1
  | some _, none => 1
  | some g, some h => x (g - h)

/-- 1-bordered back-diagonal involution `R_bord = diag(1, R_G)` on `Option G`. -/
def bordR {G : Type*} [AddCommGroup G] [DecidableEq G] :
    Matrix (Option G) (Option G) ℤ := fun i j =>
  match i, j with
  | none, none => 1
  | some g, some h => if g + h = 0 then 1 else 0
  | _, _ => 0

/-- 4-block Goethals–Seidel array indexed by `Fin 4 × ι`. -/
def gsMatrix {ι : Type*} [Fintype ι] (A B C D R : Matrix ι ι ℤ) :
    Matrix (Fin 4 × ι) (Fin 4 × ι) ℤ := fun p q =>
  match p.1, q.1 with
  | 0, 0 => A p.2 q.2
  | 0, 1 => (B * R) p.2 q.2
  | 0, 2 => (C * R) p.2 q.2
  | 0, 3 => (D * R) p.2 q.2
  | 1, 0 => -(B * R) p.2 q.2
  | 1, 1 => A p.2 q.2
  | 1, 2 => -(Dᵀ * R) p.2 q.2
  | 1, 3 => (Cᵀ * R) p.2 q.2
  | 2, 0 => -(C * R) p.2 q.2
  | 2, 1 => (Dᵀ * R) p.2 q.2
  | 2, 2 => A p.2 q.2
  | 2, 3 => -(Bᵀ * R) p.2 q.2
  | 3, 0 => -(D * R) p.2 q.2
  | 3, 1 => -(Cᵀ * R) p.2 q.2
  | 3, 2 => (Bᵀ * R) p.2 q.2
  | 3, 3 => A p.2 q.2

/-- **Theorem 1 (Abstract Goethals–Seidel Orthogonality)**:
If `Rᵀ = R`, `R * R = 1`, `R * Xᵀ = X * R` for `X ∈ {A, B, C, D}`, and all pairs in
`[A, B, C, D, Aᵀ, Bᵀ, Cᵀ, Dᵀ]` commute, then `(gsMatrix A B C D R) * (gsMatrix A B C D R)ᵀ`
is block-diagonal with each diagonal block equal to `A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ`. -/
theorem gsMatrix_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B C D R : Matrix ι ι ℤ)
    (hRsym : Rᵀ = R) (hRsq : R * R = 1)
    (hAR : R * Aᵀ = A * R) (hBR : R * Bᵀ = B * R)
    (hCR : R * Cᵀ = C * R) (hDR : R * Dᵀ = D * R)
    (hcomm : ∀ X ∈ ([A, B, C, D, Aᵀ, Bᵀ, Cᵀ, Dᵀ] : List (Matrix ι ι ℤ)),
      ∀ Y ∈ ([A, B, C, D, Aᵀ, Bᵀ, Cᵀ, Dᵀ] : List (Matrix ι ι ℤ)), X * Y = Y * X) :
    gsMatrix A B C D R * (gsMatrix A B C D R)ᵀ =
      fun p q => if p.1 = q.1 then (A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ) p.2 q.2 else 0 := by
  have hRX : ∀ X : Matrix ι ι ℤ, R * Xᵀ = X * R → R * X = Xᵀ * R := fun X hX => by
    calc R * X = R * (X * (R * R)) := by rw [hRsq, Matrix.mul_one]
      _ = R * ((X * R) * R) := by rw [Matrix.mul_assoc]
      _ = R * ((R * Xᵀ) * R) := by rw [← hX]
      _ = (R * R) * (Xᵀ * R) := by simp only [Matrix.mul_assoc]
      _ = Xᵀ * R := by rw [hRsq, Matrix.one_mul]
  have hRB : R * B = Bᵀ * R := hRX B hBR
  have hRC : R * C = Cᵀ * R := hRX C hCR
  have hRD : R * D = Dᵀ * R := hRX D hDR
  have hsym_XR : ∀ X : Matrix ι ι ℤ, R * Xᵀ = X * R → (X * R)ᵀ = X * R := fun X hX => by
    rw [Matrix.transpose_mul, hRsym, hX]
  have hsym_XtR : ∀ X : Matrix ι ι ℤ, R * X = Xᵀ * R → (Xᵀ * R)ᵀ = Xᵀ * R := fun X hX => by
    rw [Matrix.transpose_mul, hRsym, Matrix.transpose_transpose, hX]
  have hBRt : (B * R)ᵀ = B * R := hsym_XR B hBR
  have hCRt : (C * R)ᵀ = C * R := hsym_XR C hCR
  have hDRt : (D * R)ᵀ = D * R := hsym_XR D hDR
  have hBtRt : (Bᵀ * R)ᵀ = Bᵀ * R := hsym_XtR B hRB
  have hCtRt : (Cᵀ * R)ᵀ = Cᵀ * R := hsym_XtR C hRC
  have hDtRt : (Dᵀ * R)ᵀ = Dᵀ * R := hsym_XtR D hRD
  have mul_XR_YR : ∀ X Y : Matrix ι ι ℤ, R * Y = Yᵀ * R → (X * R) * (Y * R) = X * Yᵀ := by
    intro X Y hY
    calc (X * R) * (Y * R) = X * (R * Y) * R := by simp [Matrix.mul_assoc]
      _ = X * (Yᵀ * R) * R := by rw [hY]
      _ = X * Yᵀ * (R * R) := by simp [Matrix.mul_assoc]
      _ = X * Yᵀ := by rw [hRsq, Matrix.mul_one]
  have mul_XR_YtR : ∀ X Y : Matrix ι ι ℤ, R * Yᵀ = Y * R → (X * R) * (Yᵀ * R) = X * Y := by
    intro X Y hY
    calc (X * R) * (Yᵀ * R) = X * (R * Yᵀ) * R := by simp [Matrix.mul_assoc]
      _ = X * (Y * R) * R := by rw [hY]
      _ = X * Y * (R * R) := by simp [Matrix.mul_assoc]
      _ = X * Y := by rw [hRsq, Matrix.mul_one]
  have mul_XtR_YtR : ∀ X Y : Matrix ι ι ℤ, R * Yᵀ = Y * R → (Xᵀ * R) * (Yᵀ * R) = Xᵀ * Y := by
    intro X Y hY
    calc (Xᵀ * R) * (Yᵀ * R) = Xᵀ * (R * Yᵀ) * R := by simp [Matrix.mul_assoc]
      _ = Xᵀ * (Y * R) * R := by rw [hY]
      _ = Xᵀ * Y * (R * R) := by simp [Matrix.mul_assoc]
      _ = Xᵀ * Y := by rw [hRsq, Matrix.mul_one]
  have mul_XtR_YR : ∀ X Y : Matrix ι ι ℤ, R * Y = Yᵀ * R → (Xᵀ * R) * (Y * R) = Xᵀ * Yᵀ := by
    intro X Y hY
    calc (Xᵀ * R) * (Y * R) = Xᵀ * (R * Y) * R := by simp [Matrix.mul_assoc]
      _ = Xᵀ * (Yᵀ * R) * R := by rw [hY]
      _ = Xᵀ * Yᵀ * (R * R) := by simp [Matrix.mul_assoc]
      _ = Xᵀ * Yᵀ := by rw [hRsq, Matrix.mul_one]
  have mul_YR_Xt : ∀ X Y : Matrix ι ι ℤ, R * Xᵀ = X * R → (Y * R) * Xᵀ = Y * X * R := by
    intro X Y hX
    calc (Y * R) * Xᵀ = Y * (R * Xᵀ) := by simp [Matrix.mul_assoc]
      _ = Y * (X * R) := by rw [hX]
      _ = Y * X * R := by simp [Matrix.mul_assoc]
  have cAB : A * B = B * A := hcomm A (by simp) B (by simp)
  have cAC : A * C = C * A := hcomm A (by simp) C (by simp)
  have cAD : A * D = D * A := hcomm A (by simp) D (by simp)
  have cBC : B * C = C * B := hcomm B (by simp) C (by simp)
  have cBD : B * D = D * B := hcomm B (by simp) D (by simp)
  have cCD : C * D = D * C := hcomm C (by simp) D (by simp)
  have cABt : A * Bᵀ = Bᵀ * A := hcomm A (by simp) Bᵀ (by simp)
  have cACt : A * Cᵀ = Cᵀ * A := hcomm A (by simp) Cᵀ (by simp)
  have cADt : A * Dᵀ = Dᵀ * A := hcomm A (by simp) Dᵀ (by simp)
  have cBCt : B * Cᵀ = Cᵀ * B := hcomm B (by simp) Cᵀ (by simp)
  have cBDt : B * Dᵀ = Dᵀ * B := hcomm B (by simp) Dᵀ (by simp)
  have cCDt : C * Dᵀ = Dᵀ * C := hcomm C (by simp) Dᵀ (by simp)
  have cBtC : Bᵀ * C = C * Bᵀ := hcomm Bᵀ (by simp) C (by simp)
  have cBtD : Bᵀ * D = D * Bᵀ := hcomm Bᵀ (by simp) D (by simp)
  have cCtD : Cᵀ * D = D * Cᵀ := hcomm Cᵀ (by simp) D (by simp)
  have cBtB : Bᵀ * B = B * Bᵀ := hcomm Bᵀ (by simp) B (by simp)
  have cCtC : Cᵀ * C = C * Cᵀ := hcomm Cᵀ (by simp) C (by simp)
  have cDtD : Dᵀ * D = D * Dᵀ := hcomm Dᵀ (by simp) D (by simp)
  have cCtDt : Cᵀ * Dᵀ = Dᵀ * Cᵀ := hcomm Cᵀ (by simp) Dᵀ (by simp)
  have cBtDt : Bᵀ * Dᵀ = Dᵀ * Bᵀ := hcomm Bᵀ (by simp) Dᵀ (by simp)
  have cBtCt : Bᵀ * Cᵀ = Cᵀ * Bᵀ := hcomm Bᵀ (by simp) Cᵀ (by simp)
  ext ⟨bi, i⟩ ⟨bj, j⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_four]
  have hmul : ∀ (M N : Matrix ι ι ℤ), ∑ k : ι, M i k * N j k = (M * Nᵀ) i j := fun M N => by
    simp [Matrix.mul_apply]
  fin_cases bi <;> fin_cases bj <;>
    simp only [gsMatrix, ← Matrix.neg_apply, hmul, Matrix.transpose_neg, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, hBRt, hCRt, hDRt, hBtRt, hCtRt, hDtRt,
      ← Matrix.add_apply, ↓reduceIte]
  -- (0, 0)
  · rw [mul_XR_YR B B hRB, mul_XR_YR C C hRC, mul_XR_YR D D hRD]
  -- (0, 1)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A B hAR, mul_XR_YtR C D hDR, mul_XR_YtR D C hCR, ← Matrix.mul_assoc, cAB, cCD]; abel
  -- (0, 2)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A C hAR, mul_XR_YtR B D hDR, mul_XR_YtR D B hBR, ← Matrix.mul_assoc, cAC, cBD]; abel
  -- (0, 3)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A D hAR, mul_XR_YtR B C hCR, mul_XR_YtR C B hBR, ← Matrix.mul_assoc, cAD, cBC]; abel
  -- (1, 0)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A B hAR, mul_XtR_YR D C hRC, mul_XtR_YR C D hRD, ← Matrix.mul_assoc, cAB, cCtDt]; abel
  -- (1, 1)
  · refine congrFun (congrFun ?_ i) j
    rw [mul_XR_YR B B hRB, mul_XtR_YtR D D hDR, mul_XtR_YtR C C hCR, cCtC, cDtD]; abel
  -- (1, 2)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A Dᵀ hAR, mul_XR_YR B C hRC, mul_XtR_YtR C B hBR, ← Matrix.mul_assoc, cADt, cBCt]; abel
  -- (1, 3)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A Cᵀ hAR, mul_XR_YR B D hRD, mul_XtR_YtR D B hBR, ← Matrix.mul_assoc, cACt, cBDt]; abel
  -- (2, 0)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A C hAR, mul_XtR_YR D B hRB, mul_XtR_YR B D hRD, ← Matrix.mul_assoc, cAC, cBtDt]; abel
  -- (2, 1)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A Dᵀ hAR, mul_XR_YR C B hRB, mul_XtR_YtR B C hCR, ← Matrix.mul_assoc, cADt, cBtC]; abel
  -- (2, 2)
  · refine congrFun (congrFun ?_ i) j
    rw [mul_XR_YR C C hRC, mul_XtR_YtR D D hDR, mul_XtR_YtR B B hBR, cBtB, cDtD]; abel
  -- (2, 3)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A Bᵀ hAR, mul_XR_YR C D hRD, mul_XtR_YtR D C hCR, ← Matrix.mul_assoc, cABt, cCDt]; abel
  -- (3, 0)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A D hAR, mul_XtR_YR C B hRB, mul_XtR_YR B C hRC, ← Matrix.mul_assoc, cAD, cBtCt]; abel
  -- (3, 1)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A Cᵀ hAR, mul_XR_YR D B hRB, mul_XtR_YtR B D hDR, ← Matrix.mul_assoc, cACt, cBtD]; abel
  -- (3, 2)
  · rw [if_neg (by decide)]; change _ = (0 : Matrix ι ι ℤ) i j; refine congrFun (congrFun ?_ i) j
    rw [mul_YR_Xt A Bᵀ hAR, mul_XR_YR D C hRC, mul_XtR_YtR C D hDR, ← Matrix.mul_assoc, cABt, cCtD]; abel
  -- (3, 3)
  · refine congrFun (congrFun ?_ i) j
    rw [mul_XR_YR D D hRD, mul_XtR_YtR C C hCR, mul_XtR_YtR B B hBR, cBtB, cCtC]; abel

private lemma sum_ite_add_left_eq_zero {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (g : G) (f : G → ℤ) :
    ∑ k : G, (if g + k = 0 then (1 : ℤ) else 0) * f k = f (-g) := by
  have h1 : ∀ k : G, (if g + k = 0 then (1 : ℤ) else 0) * f k =
      if k = -g then f (-g) else 0 := fun k => by
    by_cases hk : k = -g
    · subst hk; simp
    · have hne : g + k ≠ 0 := fun heq => hk (eq_neg_of_add_eq_zero_right heq)
      simp [hk, hne]
  simp [h1]

private lemma sum_ite_add_right_eq_zero {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (h : G) (f : G → ℤ) :
    ∑ k : G, f k * (if k + h = 0 then (1 : ℤ) else 0) = f (-h) := by
  have h1 : ∀ k : G, f k * (if k + h = 0 then (1 : ℤ) else 0) =
      if k = -h then f (-h) else 0 := fun k => by
    by_cases hk : k = -h
    · subst hk; simp
    · have hne : k + h ≠ 0 := fun heq => hk (eq_neg_of_add_eq_zero_left heq)
      simp [hk, hne]
  simp [h1]

private lemma bordR_sym {G : Type*} [AddCommGroup G] [DecidableEq G] :
    (bordR (G := G))ᵀ = bordR := by
  ext i j
  cases i <;> cases j <;> simp [bordR, add_comm]

private lemma bordR_sq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    (bordR (G := G)) * bordR = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_option]
  cases i <;> cases j
  · simp [bordR]
  · simp [bordR]
  · simp [bordR]
  · rename_i g h
    simp only [bordR, zero_mul, zero_add]
    rw [sum_ite_add_left_eq_zero g (fun k => if k + h = 0 then (1 : ℤ) else 0)]
    by_cases hgh : g = h
    · subst hgh; simp
    · have hne : -g + h ≠ 0 := fun heq => hgh (by
        have := eq_neg_of_add_eq_zero_right heq; simpa using this.symm)
      simp [hgh, hne]

private lemma bordCirc_transpose {G : Type*} [AddCommGroup G] (α : ℤ) (x : G → ℤ) :
    (bordCirc α x)ᵀ = bordCirc α (fun g => x (-g)) := by
  ext i j
  cases i <;> cases j <;> simp [bordCirc]

private lemma bordR_mul_bordCirc_transpose {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (α : ℤ) (x : G → ℤ) :
    bordR * (bordCirc α x)ᵀ = bordCirc α x * bordR := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option]
  cases i <;> cases j
  · simp [bordR, bordCirc]
  · rename_i h
    simp only [bordR, bordCirc, mul_zero, zero_mul, one_mul, zero_add]
    simpa using (sum_ite_add_right_eq_zero h (fun _ => (1 : ℤ))).symm
  · rename_i g
    simp only [bordR, bordCirc, mul_zero, zero_mul, mul_one, zero_add]
    simpa using sum_ite_add_left_eq_zero g (fun _ => (1 : ℤ))
  · rename_i g h
    simp only [bordR, bordCirc, zero_mul, mul_zero, zero_add]
    rw [sum_ite_add_left_eq_zero g (fun k => x (h - k)),
      sum_ite_add_right_eq_zero h (fun k => x (g - k)),
      sub_neg_eq_add, sub_neg_eq_add, add_comm]

private lemma bordCirc_comm {G : Type*} [AddCommGroup G] [Fintype G]
    (α β : ℤ) (a b : G → ℤ) (hdef : α - ∑ g : G, a g = β - ∑ g : G, b g) :
    bordCirc α a * bordCirc β b = bordCirc β b * bordCirc α a := by
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_option]
  cases i <;> cases j
  · simp [bordCirc]; ring
  · rename_i h
    simp only [bordCirc, mul_one, one_mul]
    have hs1 : ∑ k : G, b (k - h) = ∑ g : G, b g := Equiv.sum_comp (Equiv.subRight h) b
    have hs2 : ∑ k : G, a (k - h) = ∑ g : G, a g := Equiv.sum_comp (Equiv.subRight h) a
    rw [hs1, hs2]; linarith
  · rename_i g
    simp only [bordCirc, mul_one, one_mul]
    have hs1 : ∑ k : G, a (g - k) = ∑ u : G, a u := Equiv.sum_comp (Equiv.subLeft g) a
    have hs2 : ∑ k : G, b (g - k) = ∑ u : G, b u := Equiv.sum_comp (Equiv.subLeft g) b
    rw [hs1, hs2]; linarith
  · rename_i g h
    simp only [bordCirc, mul_one]
    congr 1
    let e : G ≃ G := {
      toFun := fun k => g + h - k
      invFun := fun k => g + h - k
      left_inv := fun k => sub_sub_cancel (g + h) k
      right_inv := fun k => sub_sub_cancel (g + h) k
    }
    rw [← Equiv.sum_comp e (fun k => b (g - k) * a (k - h))]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : g - (g + h - k) = k - h := by abel
    have h2 : g + h - k - h = g - k := by abel
    dsimp [e]; rw [h1, h2, mul_comm]

private lemma bordCirc_mul_transpose_entry {G : Type*} [AddCommGroup G] [Fintype G]
    (α : ℤ) (x : G → ℤ) :
    ∀ (i j : Option G), (bordCirc α x * (bordCirc α x)ᵀ) i j =
      match i, j with
      | none, none => α * α + (Fintype.card G : ℤ)
      | none, some _ => α + ∑ g : G, x g
      | some _, none => α + ∑ g : G, x g
      | some g, some h => 1 + pafGS x (g - h) := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_option]
  cases i <;> cases j
  · simp [bordCirc]
  · rename_i h
    simp only [bordCirc, mul_one, one_mul]
    have hs : ∑ k : G, x (h - k) = ∑ u : G, x u := Equiv.sum_comp (Equiv.subLeft h) x
    rw [hs]
  · rename_i g
    simp only [bordCirc, mul_one, one_mul]
    have hs : ∑ k : G, x (g - k) = ∑ u : G, x u := Equiv.sum_comp (Equiv.subLeft g) x
    rw [hs]
  · rename_i g h
    simp only [bordCirc, mul_one, pafGS]
    congr 1
    rw [← Equiv.sum_comp (Equiv.subLeft h) (fun u => x u * x (u + (g - h)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.subLeft_apply]
    have h1 : h - k + (g - h) = g - k := by abel
    rw [h1, mul_comm]

private lemma abs_eq_rpow_half_gs {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

private lemma isHadamard_of_int_equiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (e : Fin n ≃ ι) (H : Matrix ι ι ℤ)
    (hpm : ∀ i j, H i j = 1 ∨ H i j = -1)
    (horth : H * Hᵀ = (n : ℤ) • (1 : Matrix ι ι ℤ)) :
    ∃ M : Matrix (Fin n) (Fin n) ℝ, Hadamard.IsHadamard M := by
  let Hi : Matrix (Fin n) (Fin n) ℤ := Matrix.submatrix H e e
  let Hr : Matrix (Fin n) (Fin n) ℝ := Hi.map (Int.cast : ℤ → ℝ)
  refine ⟨Hr, fun i j => ?_, ?_⟩
  · rcases hpm (e i) (e j) with h1 | h1 <;> simp [Hr, Hi, h1]
  · have hmul_int : Hi * Hiᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      ext i j
      have hij := congrFun (congrFun horth (e i)) (e j)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, Hi, Matrix.submatrix_apply] at hij ⊢
      rw [Equiv.sum_comp e (fun k => H (e i) k * H (e j) k)]
      simpa [e.injective.eq_iff] using hij
    have hRmul : Hr * Hrᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      have hij := congrFun (congrFun hmul_int i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at hij ⊢
      have hcast : ((∑ k : Fin n, Hi i k * Hi j k : ℤ) : ℝ) =
          (((n : ℤ) * if i = j then (1 : ℤ) else 0 : ℤ) : ℝ) := congrArg Int.cast hij
      push_cast at hcast
      simpa [Hr] using hcast
    apply abs_eq_rpow_half_gs
    have hd := congrArg Matrix.det hRmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    rw [sq]; exact hd

/-- **Theorem 2 (General 1-Bordered Completely Asymmetric Goethals–Seidel Theorem)**:
On ANY finite abelian group `G`, for ANY `α, β, γ, δ ∈ {±1}` and ANY completely arbitrary
(asymmetric!) `a, b, c, d : G → {±1}` with constant border-sum defect
`α - ∑ a = β - ∑ b = γ - ∑ c = δ - ∑ d`, border cancellation
`(α + ∑ a) + (β + ∑ b) + (γ + ∑ c) + (δ + ∑ d) = 0`, and
`pafGS a s + pafGS b s + pafGS c s + pafGS d s = -4` (`s ≠ 0`),
there exists a genuine Hadamard matrix of order `4 * (|G| + 1)`. -/
theorem hadamard_of_bordered_asymmetric_gs_general
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (α β γ δ : ℤ) (hα : α = 1 ∨ α = -1) (hβ : β = 1 ∨ β = -1)
    (hγ : γ = 1 ∨ γ = -1) (hδ : δ = 1 ∨ δ = -1)
    (a b c d : G → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1) (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpmC : ∀ g, c g = 1 ∨ c g = -1) (hpmD : ∀ g, d g = 1 ∨ d g = -1)
    (hdefAB : α - ∑ g : G, a g = β - ∑ g : G, b g)
    (hdefAC : α - ∑ g : G, a g = γ - ∑ g : G, c g)
    (hdefAD : α - ∑ g : G, a g = δ - ∑ g : G, d g)
    (hbord : (α + ∑ g : G, a g) + (β + ∑ g : G, b g) + (γ + ∑ g : G, c g) + (δ + ∑ g : G, d g) = 0)
    (hpaf : ∀ s : G, s ≠ 0 → pafGS a s + pafGS b s + pafGS c s + pafGS d s = -4) :
    ∃ H : Matrix (Fin (4 * (Fintype.card G + 1))) (Fin (4 * (Fintype.card G + 1))) ℝ,
      Hadamard.IsHadamard H := by
  let A := bordCirc α a
  let B := bordCirc β b
  let C := bordCirc γ c
  let D := bordCirc δ d
  let R := bordR (G := G)
  have hsum_rev : ∀ x : G → ℤ, ∑ g : G, x (-g) = ∑ g : G, x g := fun x =>
    Equiv.sum_comp (Equiv.neg G) x
  have hcomm : ∀ X ∈ ([A, B, C, D, Aᵀ, Bᵀ, Cᵀ, Dᵀ] : List (Matrix (Option G) (Option G) ℤ)),
      ∀ Y ∈ ([A, B, C, D, Aᵀ, Bᵀ, Cᵀ, Dᵀ] : List (Matrix (Option G) (Option G) ℤ)),
      X * Y = Y * X := by
    have hmem : ∀ X ∈ ([A, B, C, D, Aᵀ, Bᵀ, Cᵀ, Dᵀ] : List (Matrix (Option G) (Option G) ℤ)),
        ∃ (ε : ℤ) (x : G → ℤ), X = bordCirc ε x ∧ ε - ∑ g : G, x g = α - ∑ g : G, a g := by
      intro X hX
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
      rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨α, a, rfl, rfl⟩
      · exact ⟨β, b, rfl, hdefAB.symm⟩
      · exact ⟨γ, c, rfl, hdefAC.symm⟩
      · exact ⟨δ, d, rfl, hdefAD.symm⟩
      · exact ⟨α, fun g => a (-g), bordCirc_transpose α a, by rw [hsum_rev]⟩
      · exact ⟨β, fun g => b (-g), bordCirc_transpose β b, by rw [hsum_rev]; exact hdefAB.symm⟩
      · exact ⟨γ, fun g => c (-g), bordCirc_transpose γ c, by rw [hsum_rev]; exact hdefAC.symm⟩
      · exact ⟨δ, fun g => d (-g), bordCirc_transpose δ d, by rw [hsum_rev]; exact hdefAD.symm⟩
    intro X hX Y hY
    rcases hmem X hX with ⟨ε1, x1, rfl, hd1⟩
    rcases hmem Y hY with ⟨ε2, x2, rfl, hd2⟩
    exact bordCirc_comm ε1 ε2 x1 x2 (hd1.trans hd2.symm)
  have hS : A * Aᵀ + B * Bᵀ + C * Cᵀ + D * Dᵀ =
      ((4 * (Fintype.card G + 1) : ℕ) : ℤ) • (1 : Matrix (Option G) (Option G) ℤ) := by
    ext i j
    simp only [A, B, C, D, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      bordCirc_mul_transpose_entry]
    have hsq1 : ∀ t : ℤ, (t = 1 ∨ t = -1) → t * t = 1 := fun t ht => by rcases ht with rfl | rfl <;> norm_num
    have hpaf0 : ∀ x : G → ℤ, (∀ g, x g = 1 ∨ x g = -1) → pafGS x 0 = (Fintype.card G : ℤ) := fun x hx => by
      simp only [pafGS, add_zero]
      have h1 : ∀ g, x g * x g = 1 := fun g => hsq1 (x g) (hx g)
      simp [h1]
    cases i <;> cases j
    · simp only [↓reduceIte, mul_one]
      rw [hsq1 α hα, hsq1 β hβ, hsq1 γ hγ, hsq1 δ hδ]; push_cast; ring
    · simp only [reduceCtorEq, ↓reduceIte, mul_zero]; exact hbord
    · simp only [reduceCtorEq, ↓reduceIte, mul_zero]; exact hbord
    · rename_i g h
      by_cases hgh : g = h
      · subst hgh
        simp only [sub_self, ↓reduceIte, mul_one, hpaf0 a hpmA, hpaf0 b hpmB, hpaf0 c hpmC, hpaf0 d hpmD]
        push_cast; ring
      · have hne : g - h ≠ 0 := sub_ne_zero.mpr hgh
        have hs := hpaf (g - h) hne
        simp only [Option.some.injEq, hgh, ↓reduceIte, mul_zero]
        linarith
  have hgs_orth : gsMatrix A B C D R * (gsMatrix A B C D R)ᵀ =
      ((4 * (Fintype.card G + 1) : ℕ) : ℤ) • (1 : Matrix (Fin 4 × Option G) (Fin 4 × Option G) ℤ) := by
    rw [gsMatrix_mul_transpose A B C D R bordR_sym bordR_sq
      (bordR_mul_bordCirc_transpose α a) (bordR_mul_bordCirc_transpose β b)
      (bordR_mul_bordCirc_transpose γ c) (bordR_mul_bordCirc_transpose δ d) hcomm, hS]
    ext ⟨bi, i⟩ ⟨bj, j⟩
    by_cases h1 : bi = bj <;> by_cases h2 : i = j <;>
      simp [Matrix.smul_apply, Prod.ext_iff, h1, h2]
  have hbord_pm : ∀ (ε : ℤ) (x : G → ℤ), (ε = 1 ∨ ε = -1) → (∀ g, x g = 1 ∨ x g = -1) →
      ∀ i j, bordCirc ε x i j = 1 ∨ bordCirc ε x i j = -1 := by
    intro ε x hε hx i j
    cases i <;> cases j
    · exact hε
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact hx _
  have hXR_pm : ∀ (ε : ℤ) (x : G → ℤ), (ε = 1 ∨ ε = -1) → (∀ g, x g = 1 ∨ x g = -1) →
      ∀ i j, (bordCirc ε x * R) i j = 1 ∨ (bordCirc ε x * R) i j = -1 := by
    intro ε x hε hx i j
    have heq : (bordCirc ε x * R) i j = bordCirc ε x i (Option.map Neg.neg j) := by
      simp only [Matrix.mul_apply, Fintype.sum_option, R]
      cases i <;> cases j
      · simp [bordR, bordCirc]
      · rename_i h
        simp only [bordR, bordCirc, mul_zero, zero_add, Option.map_some]
        simpa using sum_ite_add_right_eq_zero h (fun _ => (1 : ℤ))
      · simp [bordR, bordCirc]
      · rename_i g h
        simp only [bordR, bordCirc, mul_zero, zero_add, Option.map_some]
        exact sum_ite_add_right_eq_zero h (fun k => x (g - k))
    rw [heq]; exact hbord_pm ε x hε hx _ _
  have hneg_pm : ∀ {t : ℤ}, (t = 1 ∨ t = -1) → (-t = 1 ∨ -t = -1) := fun h => by
    rcases h with rfl | rfl <;> simp
  have hgs_pm : ∀ p q, gsMatrix A B C D R p q = 1 ∨ gsMatrix A B C D R p q = -1 := by
    rintro ⟨bi, i⟩ ⟨bj, j⟩
    have hpmB' : ∀ g, b (-g) = 1 ∨ b (-g) = -1 := fun g => hpmB (-g)
    have hpmC' : ∀ g, c (-g) = 1 ∨ c (-g) = -1 := fun g => hpmC (-g)
    have hpmD' : ∀ g, d (-g) = 1 ∨ d (-g) = -1 := fun g => hpmD (-g)
    fin_cases bi <;> fin_cases bj <;> dsimp only [gsMatrix]
    · exact hbord_pm α a hα hpmA i j
    · exact hXR_pm β b hβ hpmB i j
    · exact hXR_pm γ c hγ hpmC i j
    · exact hXR_pm δ d hδ hpmD i j
    · exact hneg_pm (hXR_pm β b hβ hpmB i j)
    · exact hbord_pm α a hα hpmA i j
    · rw [bordCirc_transpose]; exact hneg_pm (hXR_pm δ (fun g => d (-g)) hδ hpmD' i j)
    · rw [bordCirc_transpose]; exact hXR_pm γ (fun g => c (-g)) hγ hpmC' i j
    · exact hneg_pm (hXR_pm γ c hγ hpmC i j)
    · rw [bordCirc_transpose]; exact hXR_pm δ (fun g => d (-g)) hδ hpmD' i j
    · exact hbord_pm α a hα hpmA i j
    · rw [bordCirc_transpose]; exact hneg_pm (hXR_pm β (fun g => b (-g)) hβ hpmB' i j)
    · exact hneg_pm (hXR_pm δ d hδ hpmD i j)
    · rw [bordCirc_transpose]; exact hneg_pm (hXR_pm γ (fun g => c (-g)) hγ hpmC' i j)
    · rw [bordCirc_transpose]; exact hXR_pm β (fun g => b (-g)) hβ hpmB' i j
    · exact hbord_pm α a hα hpmA i j
  have hcard : Fintype.card (Fin 4 × Option G) = 4 * (Fintype.card G + 1) := by
    simp [Fintype.card_prod, Fintype.card_option]
  exact isHadamard_of_int_equiv (Fintype.equivFinOfCardEq hcard).symm
    (gsMatrix A B C D R) hgs_pm hgs_orth

/-- **Theorem 3a (1-Bordered Completely Asymmetric Goethals–Seidel for Even-Order `G`, Odd `w = |G| + 1`)**:
For ANY completely asymmetric `a, b, c, d : G → {±1}` with `∑ a = 0, ∑ b = -2, ∑ c = 0, ∑ d = 0`
and `pafGS a s + pafGS b s + pafGS c s + pafGS d s = -4` (`s ≠ 0`), there exists `H(4(|G| + 1))`. -/
theorem hadamard_of_bordered_asymmetric_gs_even
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c d : G → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1) (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpmC : ∀ g, c g = 1 ∨ c g = -1) (hpmD : ∀ g, d g = 1 ∨ d g = -1)
    (hsumA : ∑ g : G, a g = 0) (hsumB : ∑ g : G, b g = -2)
    (hsumC : ∑ g : G, c g = 0) (hsumD : ∑ g : G, d g = 0)
    (hpaf : ∀ s : G, s ≠ 0 → pafGS a s + pafGS b s + pafGS c s + pafGS d s = -4) :
    ∃ H : Matrix (Fin (4 * (Fintype.card G + 1))) (Fin (4 * (Fintype.card G + 1))) ℝ,
      Hadamard.IsHadamard H :=
  hadamard_of_bordered_asymmetric_gs_general 1 (-1) 1 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
    (Or.inl rfl) a b c d hpmA hpmB hpmC hpmD
    (by linarith) (by linarith) (by linarith) (by linarith) hpaf

/-- **Theorem 3b (1-Bordered Completely Asymmetric Goethals–Seidel for Odd-Order `G`, Even `w = |G| + 1`)**:
For ANY completely asymmetric `a, b, c, d : G → {±1}` with `∑ a = ∑ b = ∑ c = ∑ d = -1`
and `pafGS a s + pafGS b s + pafGS c s + pafGS d s = -4` (`s ≠ 0`), there exists `H(4(|G| + 1))`. -/
theorem hadamard_of_bordered_asymmetric_gs_odd
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b c d : G → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1) (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpmC : ∀ g, c g = 1 ∨ c g = -1) (hpmD : ∀ g, d g = 1 ∨ d g = -1)
    (hsumA : ∑ g : G, a g = -1) (hsumB : ∑ g : G, b g = -1)
    (hsumC : ∑ g : G, c g = -1) (hsumD : ∑ g : G, d g = -1)
    (hpaf : ∀ s : G, s ≠ 0 → pafGS a s + pafGS b s + pafGS c s + pafGS d s = -4) :
    ∃ H : Matrix (Fin (4 * (Fintype.card G + 1))) (Fin (4 * (Fintype.card G + 1))) ℝ,
      Hadamard.IsHadamard H :=
  hadamard_of_bordered_asymmetric_gs_general 1 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    (Or.inl rfl) a b c d hpmA hpmB hpmC hpmD
    (by linarith) (by linarith) (by linarith) (by linarith) hpaf

private lemma sum_comp_addEquiv {G : Type*} [AddCommGroup G] [Fintype G]
    (τ : G ≃+ G) (x : G → ℤ) : ∑ g : G, x (τ g) = ∑ g : G, x g :=
  Equiv.sum_comp τ.toEquiv x

private lemma pafGS_comp_addEquiv {G : Type*} [AddCommGroup G] [Fintype G]
    (τ : G ≃+ G) (x : G → ℤ) (s : G) :
    pafGS (fun g => x (τ g)) s = pafGS x (τ s) := by
  simp only [pafGS, map_add]
  exact Equiv.sum_comp τ.toEquiv (fun u => x u * x (u + τ s))

/-- **Theorem 4 (1-Bordered Asymmetric 3-Twist Goethals–Seidel `1B-AGS-3Tw`)**:
For ANY additive automorphism `τ : G ≃+ G` and ANY completely asymmetric `a, b : G → {±1}`
with `∑ a = 0`, `∑ b = -2`, and
`pafGS a s + pafGS a (τ s) + pafGS a (τ (τ s)) + pafGS b s = -4` (`s ≠ 0`),
there exists `H(4(|G| + 1))`. -/
theorem hadamard_of_bordered_3twist_gs
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (τ : G ≃+ G) (a b : G → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1) (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hsumA : ∑ g : G, a g = 0) (hsumB : ∑ g : G, b g = -2)
    (hpaf : ∀ s : G, s ≠ 0 →
      pafGS a s + pafGS a (τ s) + pafGS a (τ (τ s)) + pafGS b s = -4) :
    ∃ H : Matrix (Fin (4 * (Fintype.card G + 1))) (Fin (4 * (Fintype.card G + 1))) ℝ,
      Hadamard.IsHadamard H := by
  refine hadamard_of_bordered_asymmetric_gs_even a b (fun g => a (τ g)) (fun g => a (τ (τ g)))
    hpmA hpmB (fun g => hpmA _) (fun g => hpmA _) hsumA hsumB
    ((sum_comp_addEquiv τ a).trans hsumA)
    ((sum_comp_addEquiv τ (fun g => a (τ g))).trans ((sum_comp_addEquiv τ a).trans hsumA)) ?_
  intro s hs
  rw [pafGS_comp_addEquiv τ a s, pafGS_comp_addEquiv τ (fun g => a (τ g)) s,
    pafGS_comp_addEquiv τ a (τ s)]
  have h := hpaf s hs
  linarith

/-- **Theorem 5 (1-Bordered Asymmetric 2-Twist Goethals–Seidel `1B-AGS-2Tw`)**:
For ANY additive automorphism `σ : G ≃+ G` and ANY completely asymmetric `a, b, c : G → {±1}`
with `∑ a = 0`, `∑ b = -2`, `∑ c = 0`, and
`pafGS a s + pafGS b s + pafGS c s + pafGS c (σ s) = -4` (`s ≠ 0`),
there exists `H(4(|G| + 1))`. -/
theorem hadamard_of_bordered_2twist_gs
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (σ : G ≃+ G) (a b c : G → ℤ)
    (hpmA : ∀ g, a g = 1 ∨ a g = -1) (hpmB : ∀ g, b g = 1 ∨ b g = -1)
    (hpmC : ∀ g, c g = 1 ∨ c g = -1)
    (hsumA : ∑ g : G, a g = 0) (hsumB : ∑ g : G, b g = -2) (hsumC : ∑ g : G, c g = 0)
    (hpaf : ∀ s : G, s ≠ 0 →
      pafGS a s + pafGS b s + pafGS c s + pafGS c (σ s) = -4) :
    ∃ H : Matrix (Fin (4 * (Fintype.card G + 1))) (Fin (4 * (Fintype.card G + 1))) ℝ,
      Hadamard.IsHadamard H := by
  refine hadamard_of_bordered_asymmetric_gs_even a b c (fun g => c (σ g))
    hpmA hpmB hpmC (fun g => hpmC _) hsumA hsumB hsumC
    ((sum_comp_addEquiv σ c).trans hsumC) ?_
  intro s hs
  rw [pafGS_comp_addEquiv σ c s]
  exact hpaf s hs

end BorderedGS

end NeonHad
