import FormalConjectures.Wikipedia.Hadamard
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Tactic

/-!
# General Structural Theory of Williamson-Type Matrices, Asymmetric Propus, and Multipliers

This self-contained Lean 4 module (zero `sorry`, zero `native_decide`, standard axioms only)
establishes five permanent structural theorems for Hadamard's Conjecture (`H2`):

1. **Abelian Asymmetric Propus → Symmetric Commuting `WT(|G|)`**
   (`wt_of_abelian_asymmetric_propus`, `bh4_of_abelian_asymmetric_propus`,
    `hadamard_of_abelian_asymmetric_propus`):
   On any finite abelian group `G`, if `a, b : G → {±1}` are symmetric and `c : G → {±1}` is
   *completely arbitrary (asymmetric)* with `PAF(a) + PAF(b) + 2·PAF(c) = 4|G|·δ₀`, then
   `(grpCirc a, grpCirc b, antiCirc c, antiCirc c)` is a symmetric commuting Williamson-type
   quadruple `WT(|G|)`, lifting immediately to `BH(4, 2|G|)` and `H(4|G|)`.

2. **1-Bordered Abelian Asymmetric Propus → Symmetric Commuting `WT(|G| + 1)`**
   (`wt_of_bordered_asymmetric_propus`):
   Extends Theorem 1 to 1-bordered abelian matrices of order `|G| + 1` (covering even-order
   abelian groups `G` of order `w - 1` with `∑ a = 0, ∑ b = -2, ∑ c = 0`, `c` asymmetric).

3. **Universal Obstruction for Symmetric Abelian T-Matrices** (`no_sym_abelian_tmatrix_of_odd`):
   On any odd-order finite abelian group `G` with `|G| > 1`, NO symmetric periodic T-matrix
   quadruple exists (direct conceptual consequence of the Symmetric PAF Parity Law).

4. **General Non-Circulant `3 × 3` Diagonal Pigeonhole Obstruction** (`no_sym_comm_wt_mult_three`):
   NO general (not even circulant or group-invariant) symmetric commuting `3 × 3` linear
   multiplier `WT(w) → WT(3w)` exists. Pure conceptual proof over `Matrix (Fin 3) (Fin 3) ℤ`.

5. **3×-Sharpened Odd-Quotient Free-Action Obstructions**
   (`sym_row_sum_bound_of_odd_quotient`, `no_invariant_nw_of_odd_quotient_bound`,
    `no_invariant_apropus_of_odd_quotient_bound`):
   When an odd-order group `H` (`|H| = d`) acts on odd-order abelian `G` fixing `0` and freely
   on `G \ {0}` with **odd** symmetric quotient `m = (|G| - 1) / (2d)`, every `⟨-1, H⟩`-invariant
   symmetric `y : G → {±1}` satisfies `∑ y = y(0) + 2d * (2k - m)` and `|∑ y| ≥ 2d - 1`,
   ruling out `H`-invariant `NW(G)` whenever `3(2d - 1)^2 + 1 > 4|G|` and `H`-invariant
   `APropus(G)` whenever `2(2d - 1)^2 + 2 > 4|G|`.

Credit: @RequirePants (owner), Gemini 4 Neon (proofs & formalization).
-/

namespace NeonHad

open scoped Matrix BigOperators

/- ### Core Definitions -/

/-- A symmetric commuting Williamson-type quadruple of order `w` over `ℤ`. -/
structure IsSymCommWT' {w : ℕ} (A B C D : Matrix (Fin w) (Fin w) ℤ) : Prop where
  entA : ∀ i j, A i j = 1 ∨ A i j = -1
  entB : ∀ i j, B i j = 1 ∨ B i j = -1
  entC : ∀ i j, C i j = 1 ∨ C i j = -1
  entD : ∀ i j, D i j = 1 ∨ D i j = -1
  symA : Aᵀ = A
  symB : Bᵀ = B
  symC : Cᵀ = C
  symD : Dᵀ = D
  commAB : A * B = B * A
  commAC : A * C = C * A
  commAD : A * D = D * A
  commBC : B * C = C * B
  commBD : B * D = D * B
  commCD : C * D = D * C
  sumSq : A * A + B * B + C * C + D * D = (4 * (w : ℤ)) • (1 : Matrix (Fin w) (Fin w) ℤ)

/-- Integer Hadamard matrix of order `n`. -/
def IsIntHad {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- Quaternary Butson Hadamard matrix `BH(4, n)` represented by `(R, I)` over `ℤ`. -/
structure IsBH4' {n : ℕ} (R I : Matrix (Fin n) (Fin n) ℤ) : Prop where
  entries : ∀ i j, (R i j, I i j) = (1, 0) ∨ (R i j, I i j) = (-1, 0) ∨
                   (R i j, I i j) = (0, 1) ∨ (R i j, I i j) = (0, -1)
  orthRe : R * Rᵀ + I * Iᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
  orthIm : I * Rᵀ - R * Iᵀ = 0

/-- Periodic autocorrelation on a finite abelian group `G`. -/
def pafG {G : Type*} [AddCommGroup G] [Fintype G] (x : G → ℤ) (s : G) : ℤ :=
  ∑ g : G, x g * x (g + s)

/-- Group-circulant matrix `(grpCirc x)_{g, h} = x (g - h)`. -/
def grpCirc {G : Type*} [AddCommGroup G] (x : G → ℤ) : Matrix G G ℤ :=
  fun g h => x (g - h)

/-- Group-anti-circulant (Hankel) matrix `(antiCirc x)_{g, h} = x (g + h)`. -/
def antiCirc {G : Type*} [AddCommGroup G] (x : G → ℤ) : Matrix G G ℤ :=
  fun g h => x (g + h)

/-- `2 × 2` block matrix over `Fin (2 * n)` built from four `n × n` blocks. -/
private def blk2 {n : ℕ} (M00 M01 M10 M11 : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then M00 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else M01 ⟨i.val, hi⟩ ⟨j.val - n, by omega⟩
    else
      if hj : j.val < n then M10 ⟨i.val - n, by omega⟩ ⟨j.val, hj⟩
      else M11 ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩

private lemma blk2_mul {n : ℕ} (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin n) (Fin n) ℤ) :
    blk2 A00 A01 A10 A11 * blk2 B00 B01 B10 B11 =
      blk2 (A00 * B00 + A01 * B10) (A00 * B01 + A01 * B11)
           (A10 * B00 + A11 * B10) (A10 * B01 + A11 * B11) := by
  ext i j
  simp only [Matrix.mul_apply]
  have hsum : ∀ f : Fin (2 * n) → ℤ,
      ∑ k : Fin (2 * n), f k =
        (∑ k : Fin n, f ⟨k.val, by omega⟩) + ∑ k : Fin n, f ⟨k.val + n, by omega⟩ := by
    intro f
    let e : Fin n ⊕ Fin n ≃ Fin (2 * n) := {
      toFun := fun x => match x with
        | Sum.inl k => ⟨k.val, by omega⟩
        | Sum.inr k => ⟨k.val + n, by omega⟩
      invFun := fun k => if h : k.val < n then Sum.inl ⟨k.val, h⟩
                         else Sum.inr ⟨k.val - n, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl k => simp [k.isLt]
        | inr k =>
          have h1 : ¬ (k.val + n < n) := by omega
          simp [h1]
      right_inv := fun k => by
        by_cases h : k.val < n
        · simp [h]
        · simp only [h, ↓reduceDIte]; ext; dsimp; omega
    }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    rfl
  rw [hsum]
  have hlt : ∀ k : Fin n, k.val < n := fun k => k.isLt
  have hge : ∀ k : Fin n, ¬ (k.val + n < n) := fun k => by omega
  have hsub : ∀ k : Fin n, (⟨k.val + n - n, by omega⟩ : Fin n) = k := fun k => by
    ext; dsimp; omega
  by_cases hi : i.val < n <;> by_cases hj : j.val < n <;>
    simp only [blk2, hi, hj, ↓reduceDIte, hlt, hge, hsub, Matrix.add_apply, Matrix.mul_apply]

private lemma blk2_transpose {n : ℕ} (M00 M01 M10 M11 : Matrix (Fin n) (Fin n) ℤ) :
    (blk2 M00 M01 M10 M11)ᵀ = blk2 M00ᵀ M10ᵀ M01ᵀ M11ᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, blk2]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp [hi, hj]

private lemma blk2_add {n : ℕ} (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin n) (Fin n) ℤ) :
    blk2 A00 A01 A10 A11 + blk2 B00 B01 B10 B11 =
      blk2 (A00 + B00) (A01 + B01) (A10 + B10) (A11 + B11) := by
  ext i j; simp only [Matrix.add_apply, blk2]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp [hi, hj]

private lemma blk2_sub {n : ℕ} (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin n) (Fin n) ℤ) :
    blk2 A00 A01 A10 A11 - blk2 B00 B01 B10 B11 =
      blk2 (A00 - B00) (A01 - B01) (A10 - B10) (A11 - B11) := by
  ext i j; simp only [Matrix.sub_apply, blk2]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp [hi, hj]

private lemma blk2_smul_one {n : ℕ} (c : ℤ) :
    blk2 (c • (1 : Matrix (Fin n) (Fin n) ℤ)) 0 0 (c • (1 : Matrix (Fin n) (Fin n) ℤ)) =
      c • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ) := by
  ext i j
  simp only [blk2, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n
  · simp only [hi, hj, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val, hi⟩ : Fin n) ≠ ⟨j.val, hj⟩ := by
        intro h; apply hij; ext; exact congrArg (Fin.val : Fin n → ℕ) h
      simp [hij, hne]
  · simp only [hi, hj, ↓reduceDIte]
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    simp [hij]
  · simp only [hi, hj, ↓reduceDIte]
    have hij : i ≠ j := fun h => hi (h.symm ▸ hj)
    simp [hij]
  · simp only [hi, hj, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val - n, by omega⟩ : Fin n) ≠ ⟨j.val - n, by omega⟩ := by
        intro h; apply hij; ext; have := congrArg (Fin.val : Fin n → ℕ) h; dsimp at this; omega
      simp [hij, hne]

private lemma blk2_zero {n : ℕ} :
    blk2 (0 : Matrix (Fin n) (Fin n) ℤ) 0 0 0 = 0 := by
  ext i j; simp only [blk2, Matrix.zero_apply]
  by_cases hi : i.val < n <;> by_cases hj : j.val < n <;> simp [hi, hj]

private lemma abs_eq_rpow_half' {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

private lemma isHadamard_of_int' {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (h : IsIntHad H) :
    Hadamard.IsHadamard (H.map (Int.cast : ℤ → ℝ)) := by
  let R : Matrix (Fin n) (Fin n) ℝ := H.map (Int.cast : ℤ → ℝ)
  refine ⟨fun i j => ?_, ?_⟩
  · rcases h.1 i j with h1 | h1 <;> simp [h1]
  · have hRmul : R * Rᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      have hij := congrFun (congrFun h.2 i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at hij ⊢
      have hcast : ((∑ k : Fin n, H i k * H j k : ℤ) : ℝ) =
          (((n : ℤ) * if i = j then (1 : ℤ) else 0 : ℤ) : ℝ) := congrArg Int.cast hij
      push_cast at hcast
      simpa [R] using hcast
    apply abs_eq_rpow_half'
    have hd := congrArg Matrix.det hRmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    rw [sq]
    exact hd

private lemma bh4_of_wt' {w : ℕ} {A B C D : Matrix (Fin w) (Fin w) ℤ}
    (h : IsSymCommWT' A B C D) :
    ∃ (R I : Matrix (Fin (2 * w)) (Fin (2 * w)) ℤ), IsBH4' R I := by
  let Xr : Matrix (Fin w) (Fin w) ℤ := fun i j => (A i j + B i j) / 2
  let Xi : Matrix (Fin w) (Fin w) ℤ := fun i j => (A i j - B i j) / 2
  let Yr : Matrix (Fin w) (Fin w) ℤ := fun i j => (C i j + D i j) / 2
  let Yi : Matrix (Fin w) (Fin w) ℤ := fun i j => (C i j - D i j) / 2
  have h2Xr : (2 : ℤ) • Xr = A + B := by
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; dsimp only [Xr]
    rcases h.entA i j with ha | ha <;> rcases h.entB i j with hb | hb <;> simp [ha, hb]
  have h2Xi : (2 : ℤ) • Xi = A - B := by
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; dsimp only [Xi]
    rcases h.entA i j with ha | ha <;> rcases h.entB i j with hb | hb <;> simp [ha, hb]
  have h2Yr : (2 : ℤ) • Yr = C + D := by
    ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; dsimp only [Yr]
    rcases h.entC i j with hc | hc <;> rcases h.entD i j with hd | hd <;> simp [hc, hd]
  have h2Yi : (2 : ℤ) • Yi = C - D := by
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; dsimp only [Yi]
    rcases h.entC i j with hc | hc <;> rcases h.entD i j with hd | hd <;> simp [hc, hd]
  have cancel2 : ∀ M N : Matrix (Fin w) (Fin w) ℤ, (2 : ℤ) • M = (2 : ℤ) • N → M = N := by
    intro M N hMN; ext i j
    have hij := congrFun (congrFun hMN i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij; omega
  have cancel4 : ∀ M N : Matrix (Fin w) (Fin w) ℤ, (4 : ℤ) • M = (4 : ℤ) • N → M = N := by
    intro M N hMN; ext i j
    have hij := congrFun (congrFun hMN i) j
    simp only [Matrix.smul_apply, smul_eq_mul] at hij; omega
  have four_eq : ∀ M : Matrix (Fin w) (Fin w) ℤ, (4 : ℤ) • M = (2 : ℤ) • ((2 : ℤ) • M) := by
    intro M; rw [smul_smul]; norm_num
  have symXr : Xrᵀ = Xr := cancel2 _ _ (by rw [← Matrix.transpose_smul, h2Xr, Matrix.transpose_add, h.symA, h.symB])
  have symXi : Xiᵀ = Xi := cancel2 _ _ (by rw [← Matrix.transpose_smul, h2Xi, Matrix.transpose_sub, h.symA, h.symB])
  have symYr : Yrᵀ = Yr := cancel2 _ _ (by rw [← Matrix.transpose_smul, h2Yr, Matrix.transpose_add, h.symC, h.symD])
  have symYi : Yiᵀ = Yi := cancel2 _ _ (by rw [← Matrix.transpose_smul, h2Yi, Matrix.transpose_sub, h.symC, h.symD])
  have comm_Xr_Xi : Xr * Xi = Xi * Xr := cancel4 _ _ (by
    rw [four_eq, four_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xr, h2Xi, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xr, h2Xi]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, h.commAB]; abel)
  have comm_Yr_Yi : Yr * Yi = Yi * Yr := cancel4 _ _ (by
    rw [four_eq, four_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Yr, h2Yi, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Yr, h2Yi]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, h.commCD]; abel)
  have comm_Xr_Yr : Xr * Yr = Yr * Xr := cancel4 _ _ (by
    rw [four_eq, four_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xr, h2Yr, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xr, h2Yr]
    simp only [Matrix.add_mul, Matrix.mul_add, h.commAC, h.commAD, h.commBC, h.commBD]; abel)
  have comm_Xi_Yi : Xi * Yi = Yi * Xi := cancel4 _ _ (by
    rw [four_eq, four_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xi, h2Yi, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xi, h2Yi]
    simp only [Matrix.sub_mul, Matrix.mul_sub, h.commAC, h.commAD, h.commBC, h.commBD]; abel)
  have comm_Xr_Yi : Xr * Yi = Yi * Xr := cancel4 _ _ (by
    rw [four_eq, four_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xr, h2Yi, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xr, h2Yi]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, h.commAC, h.commAD, h.commBC, h.commBD]; abel)
  have comm_Xi_Yr : Xi * Yr = Yr * Xi := cancel4 _ _ (by
    rw [four_eq, four_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xi, h2Yr, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xi, h2Yr]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, h.commAC, h.commAD, h.commBC, h.commBD]; abel)
  have hsq : Xr * Xr + Xi * Xi + Yr * Yr + Yi * Yi =
      ((2 * w : ℕ) : ℤ) • (1 : Matrix (Fin w) (Fin w) ℤ) := by
    apply cancel4
    simp only [smul_add]
    have hsq1 : (4 : ℤ) • (Xr * Xr) = (A + B) * (A + B) := by rw [four_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xr]
    have hsq2 : (4 : ℤ) • (Xi * Xi) = (A - B) * (A - B) := by rw [four_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Xi]
    have hsq3 : (4 : ℤ) • (Yr * Yr) = (C + D) * (C + D) := by rw [four_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Yr]
    have hsq4 : (4 : ℤ) • (Yi * Yi) = (C - D) * (C - D) := by rw [four_eq, ← Matrix.smul_mul, ← Matrix.mul_smul, h2Yi]
    rw [hsq1, hsq2, hsq3, hsq4]
    have hexp : (A + B) * (A + B) + (A - B) * (A - B) + (C + D) * (C + D) + (C - D) * (C - D) =
        (2 : ℤ) • (A * A + B * B + C * C + D * D) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [hexp, h.sumSq, smul_smul, smul_smul]; congr 1; push_cast; ring
  refine ⟨blk2 Xr Yr (-Yr) Xr, blk2 Xi Yi Yi (-Xi), ⟨?_, ?_, ?_⟩⟩
  · intro i j
    simp only [blk2]
    by_cases hi : i.val < w <;> by_cases hj : j.val < w
    · simp only [hi, hj, ↓reduceDIte]; dsimp only [Xr, Xi]
      rcases h.entA ⟨i.val, hi⟩ ⟨j.val, hj⟩ with ha | ha <;>
        rcases h.entB ⟨i.val, hi⟩ ⟨j.val, hj⟩ with hb | hb <;> simp [ha, hb]
    · simp only [hi, hj, ↓reduceDIte]; dsimp only [Yr, Yi]
      rcases h.entC ⟨i.val, hi⟩ ⟨j.val - w, by omega⟩ with hc | hc <;>
        rcases h.entD ⟨i.val, hi⟩ ⟨j.val - w, by omega⟩ with hd | hd <;> simp [hc, hd]
    · simp only [hi, hj, ↓reduceDIte, Matrix.neg_apply]; dsimp only [Yr, Yi]
      rcases h.entC ⟨i.val - w, by omega⟩ ⟨j.val, hj⟩ with hc | hc <;>
        rcases h.entD ⟨i.val - w, by omega⟩ ⟨j.val, hj⟩ with hd | hd <;> simp [hc, hd]
    · simp only [hi, hj, ↓reduceDIte, Matrix.neg_apply]; dsimp only [Xr, Xi]
      rcases h.entA ⟨i.val - w, by omega⟩ ⟨j.val - w, by omega⟩ with ha | ha <;>
        rcases h.entB ⟨i.val - w, by omega⟩ ⟨j.val - w, by omega⟩ with hb | hb <;> simp [ha, hb]
  · rw [blk2_transpose, blk2_transpose, blk2_mul, blk2_mul, blk2_add]
    simp only [Matrix.transpose_neg, symXr, symXi, symYr, symYi]
    have h00 : Xr * Xr + Yr * Yr + (Xi * Xi + Yi * Yi) = ((2 * w : ℕ) : ℤ) • 1 := by
      rw [← hsq]; abel
    have h11 : (-Yr) * (-Yr) + Xr * Xr + (Yi * Yi + (-Xi) * (-Xi)) = ((2 * w : ℕ) : ℤ) • 1 := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]; rw [← hsq]; abel
    have h01 : Xr * (-Yr) + Yr * Xr + (Xi * Yi + Yi * (-Xi)) = 0 := by
      simp only [Matrix.mul_neg, comm_Xr_Yr, comm_Xi_Yi]; abel
    have h10 : (-Yr) * Xr + Xr * Yr + (Yi * Xi + (-Xi) * Yi) = 0 := by
      simp only [Matrix.neg_mul, comm_Xr_Yr, comm_Xi_Yi]; abel
    rw [h00, h01, h10, h11, blk2_smul_one]
  · rw [blk2_transpose, blk2_transpose, blk2_mul, blk2_mul, blk2_sub]
    simp only [Matrix.transpose_neg, symXr, symXi, symYr, symYi]
    have h00 : (Xi * Xr + Yi * Yr) - (Xr * Xi + Yr * Yi) = 0 := by
      rw [comm_Xr_Xi, comm_Yr_Yi, sub_self]
    have h11 : (Yi * (-Yr) + (-Xi) * Xr) - ((-Yr) * Yi + Xr * (-Xi)) = 0 := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, comm_Xr_Xi, comm_Yr_Yi]; abel
    have h01 : (Xi * (-Yr) + Yi * Xr) - (Xr * Yi + Yr * (-Xi)) = 0 := by
      simp only [Matrix.mul_neg, comm_Xi_Yr, comm_Xr_Yi]; abel
    have h10 : (Yi * Xr + (-Xi) * Yr) - ((-Yr) * Xi + Xr * Yi) = 0 := by
      simp only [Matrix.neg_mul, comm_Xi_Yr, comm_Xr_Yi]; abel
    rw [h00, h01, h10, h11, blk2_zero]

private lemma hadamard_of_bh4' {n : ℕ} {R I : Matrix (Fin n) (Fin n) ℤ} (h : IsBH4' R I) :
    Hadamard.IsHadamard ((blk2 (R + I) (R - I) (R - I) (-R - I)).map (Int.cast : ℤ → ℝ)) := by
  apply isHadamard_of_int'
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [blk2]
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp only [hi, hj, ↓reduceDIte, Matrix.add_apply]
      rcases h.entries ⟨i.val, hi⟩ ⟨j.val, hj⟩ with h1 | h1 | h1 | h1 <;>
        rcases Prod.mk.inj h1 with ⟨hr, hi'⟩ <;> simp [hr, hi']
    · simp only [hi, hj, ↓reduceDIte, Matrix.sub_apply]
      rcases h.entries ⟨i.val, hi⟩ ⟨j.val - n, by omega⟩ with h1 | h1 | h1 | h1 <;>
        rcases Prod.mk.inj h1 with ⟨hr, hi'⟩ <;> simp [hr, hi']
    · simp only [hi, hj, ↓reduceDIte, Matrix.sub_apply]
      rcases h.entries ⟨i.val - n, by omega⟩ ⟨j.val, hj⟩ with h1 | h1 | h1 | h1 <;>
        rcases Prod.mk.inj h1 with ⟨hr, hi'⟩ <;> simp [hr, hi']
    · simp only [hi, hj, ↓reduceDIte, Matrix.sub_apply, Matrix.neg_apply]
      rcases h.entries ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩ with h1 | h1 | h1 | h1 <;>
        rcases Prod.mk.inj h1 with ⟨hr, hi'⟩ <;> simp [hr, hi']
  · rw [blk2_transpose, blk2_mul]
    have h00 : (R + I) * (R + I)ᵀ + (R - I) * (R - I)ᵀ =
        ((2 * n : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      have hexp : (R + I) * (R + I)ᵀ + (R - I) * (R - I)ᵀ = (2 : ℤ) • (R * Rᵀ + I * Iᵀ) := by
        simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.add_mul, Matrix.mul_add,
          Matrix.sub_mul, Matrix.mul_sub]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hexp, h.orthRe, smul_smul, Nat.cast_mul, Nat.cast_ofNat]
    have h11 : (R - I) * (R - I)ᵀ + (-R - I) * (-R - I)ᵀ =
        ((2 * n : ℕ) : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      have hexp : (R - I) * (R - I)ᵀ + (-R - I) * (-R - I)ᵀ = (2 : ℤ) • (R * Rᵀ + I * Iᵀ) := by
        simp only [Matrix.transpose_sub, Matrix.transpose_neg, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.neg_mul, Matrix.mul_neg]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]; ring
      rw [hexp, h.orthRe, smul_smul, Nat.cast_mul, Nat.cast_ofNat]
    have h01 : (R + I) * (R - I)ᵀ + (R - I) * (-R - I)ᵀ = 0 := by
      have hexp : (R + I) * (R - I)ᵀ + (R - I) * (-R - I)ᵀ = (2 : ℤ) • (I * Rᵀ - R * Iᵀ) := by
        simp only [Matrix.transpose_sub, Matrix.transpose_neg, Matrix.add_mul,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]; ring
      rw [hexp, h.orthIm, smul_zero]
    have h10 : (R - I) * (R + I)ᵀ + (-R - I) * (R - I)ᵀ = 0 := by
      have hexp : (R - I) * (R + I)ᵀ + (-R - I) * (R - I)ᵀ = (-2 : ℤ) • (I * Rᵀ - R * Iᵀ) := by
        simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.mul_add, Matrix.neg_mul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]; ring
      rw [hexp, h.orthIm, smul_zero]
    rw [h00, h01, h10, h11, blk2_smul_one]

/- ### Part 1: Abelian Asymmetric Propus → Symmetric Commuting `WT(|G|)` -/

section AbelianAsymmetricPropus

private lemma grpCirc_transpose_of_sym {G : Type*} [AddCommGroup G]
    {x : G → ℤ} (hsym : ∀ g, x (-g) = x g) :
    (grpCirc x)ᵀ = grpCirc x := by
  ext g h
  simp only [Matrix.transpose_apply, grpCirc]
  rw [← hsym (h - g), neg_sub]

private lemma antiCirc_transpose {G : Type*} [AddCommGroup G] (x : G → ℤ) :
    (antiCirc x)ᵀ = antiCirc x := by
  ext g h
  simp only [Matrix.transpose_apply, antiCirc, add_comm]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- An **Abelian Asymmetric Propus** triple `(a, b, c)` on a finite abelian group `G`:
`a, b` are symmetric, `c` is completely arbitrary (asymmetric!), and
`pafG a s + pafG b s + 2 * pafG c s = 4 * |G| * δ₀(s)`. -/
structure IsAbelianAsymPropus (a b c : G → ℤ) : Prop where
  pmA : ∀ g, a g = 1 ∨ a g = -1
  pmB : ∀ g, b g = 1 ∨ b g = -1
  pmC : ∀ g, c g = 1 ∨ c g = -1
  symA : ∀ g, a (-g) = a g
  symB : ∀ g, b (-g) = b g
  pafSum : ∀ s : G, pafG a s + pafG b s + 2 * pafG c s =
    if s = 0 then 4 * (Fintype.card G : ℤ) else 0

private lemma grpCirc_mul_comm {G : Type*} [AddCommGroup G] [Fintype G] (x y : G → ℤ) :
    grpCirc x * grpCirc y = grpCirc y * grpCirc x := by
  ext g h
  simp only [Matrix.mul_apply, grpCirc]
  let e : G ≃ G := {
    toFun := fun k => g + h - k
    invFun := fun k => g + h - k
    left_inv := fun k => sub_sub_cancel (g + h) k
    right_inv := fun k => sub_sub_cancel (g + h) k
  }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : g - (g + h - k) = k - h := by abel
  have h2 : g + h - k - h = g - k := by abel
  simp only [e, Equiv.coe_fn_mk, h1, h2, mul_comm]

private lemma grpCirc_comm_antiCirc_of_sym {G : Type*} [AddCommGroup G] [Fintype G]
    {x : G → ℤ} (hsym : ∀ g, x (-g) = x g) (y : G → ℤ) :
    grpCirc x * antiCirc y = antiCirc y * grpCirc x := by
  ext g h
  simp only [Matrix.mul_apply, grpCirc, antiCirc]
  let e : G ≃ G := {
    toFun := fun u => u + g - h
    invFun := fun k => k - g + h
    left_inv := fun u => by dsimp only; rw [sub_right_comm, add_sub_cancel_right, sub_add_cancel]
    right_inv := fun k => by dsimp only; rw [add_right_comm, sub_add_cancel, add_sub_cancel_right]
  }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : g - (u + g - h) = -(u - h) := by abel
  have h2 : u + g - h + h = g + u := by abel
  simp only [e, Equiv.coe_fn_mk, h1, h2, hsym (u - h), mul_comm]

private lemma grpCirc_mul_self_of_sym {G : Type*} [AddCommGroup G] [Fintype G]
    {x : G → ℤ} (hsym : ∀ g, x (-g) = x g) (g h : G) :
    (grpCirc x * grpCirc x) g h = pafG x (h - g) := by
  simp only [Matrix.mul_apply, grpCirc, pafG]
  let e : G ≃ G := {
    toFun := fun u => g - u
    invFun := fun k => g - k
    left_inv := fun u => sub_sub_cancel g u
    right_inv := fun k => sub_sub_cancel g k
  }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : g - (g - u) = u := by abel
  have h2 : g - u - h = -(u + (h - g)) := by abel
  simp only [e, Equiv.coe_fn_mk, h1, h2, hsym]

private lemma antiCirc_mul_self {G : Type*} [AddCommGroup G] [Fintype G]
    (c : G → ℤ) (g h : G) :
    (antiCirc c * antiCirc c) g h = pafG c (h - g) := by
  simp only [Matrix.mul_apply, antiCirc, pafG]
  let e : G ≃ G := {
    toFun := fun u => u - g
    invFun := fun k => k + g
    left_inv := fun u => sub_add_cancel u g
    right_inv := fun k => add_sub_cancel_right k g
  }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h1 : g + (u - g) = u := by abel
  have h2 : u - g + h = u + (h - g) := by abel
  simp only [e, Equiv.coe_fn_mk, h1, h2]

private lemma reindex_symCommWT {α : Type*} [Fintype α] [DecidableEq α]
    {A B C D : Matrix α α ℤ}
    (hA : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hB : ∀ i j, B i j = 1 ∨ B i j = -1)
    (hC : ∀ i j, C i j = 1 ∨ C i j = -1)
    (hD : ∀ i j, D i j = 1 ∨ D i j = -1)
    (hsA : Aᵀ = A) (hsB : Bᵀ = B) (hsC : Cᵀ = C) (hsD : Dᵀ = D)
    (hcAB : A * B = B * A) (hcAC : A * C = C * A) (hcAD : A * D = D * A)
    (hcBC : B * C = C * B) (hcBD : B * D = D * B) (hcCD : C * D = D * C)
    (hsq : A * A + B * B + C * C + D * D = (4 * (Fintype.card α : ℤ)) • (1 : Matrix α α ℤ)) :
    ∃ (A' B' C' D' : Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℤ),
      IsSymCommWT' A' B' C' D' := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let re : Matrix α α ℤ → Matrix (Fin (Fintype.card α)) (Fin (Fintype.card α)) ℤ :=
    fun M => M.submatrix e.symm e.symm
  have hmul : ∀ M N : Matrix α α ℤ, re M * re N = re (M * N) := fun M N => by
    ext i j
    simp only [re, Matrix.mul_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp e.symm (fun k => M (e.symm i) k * N k (e.symm j))
  have htr : ∀ M : Matrix α α ℤ, (re M)ᵀ = re Mᵀ := fun M => by
    ext i j; rfl
  have hadd : ∀ M N : Matrix α α ℤ, re M + re N = re (M + N) := fun M N => by
    ext i j; rfl
  refine ⟨re A, re B, re C, re D, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun i j => hA _ _
  · exact fun i j => hB _ _
  · exact fun i j => hC _ _
  · exact fun i j => hD _ _
  · rw [htr, hsA]
  · rw [htr, hsB]
  · rw [htr, hsC]
  · rw [htr, hsD]
  · rw [hmul, hmul, hcAB]
  · rw [hmul, hmul, hcAC]
  · rw [hmul, hmul, hcAD]
  · rw [hmul, hmul, hcBC]
  · rw [hmul, hmul, hcBD]
  · rw [hmul, hmul, hcCD]
  · rw [hmul, hmul, hmul, hmul, hadd, hadd, hadd, hsq]
    ext i j
    simp only [re, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      e.symm.injective.eq_iff]

/-- **Theorem 1 (Abelian Asymmetric Propus → Symmetric Commuting `WT(|G|)`)**:
Every Abelian Asymmetric Propus triple `(a, b, c)` on a finite abelian group `G` (`a, b` symmetric,
`c` completely arbitrary/asymmetric!) yields a symmetric commuting Williamson-type quadruple
`WT(|G|)` via `(grpCirc a, grpCirc b, antiCirc c, antiCirc c)`. -/
theorem wt_of_abelian_asymmetric_propus {a b c : G → ℤ} (h : IsAbelianAsymPropus a b c) :
    ∃ (A B C D : Matrix (Fin (Fintype.card G)) (Fin (Fintype.card G)) ℤ),
      IsSymCommWT' A B C D := by
  refine reindex_symCommWT
    (A := grpCirc a) (B := grpCirc b) (C := antiCirc c) (D := antiCirc c)
    (fun g h' => h.pmA _) (fun g h' => h.pmB _) (fun g h' => h.pmC _) (fun g h' => h.pmC _)
    (grpCirc_transpose_of_sym h.symA) (grpCirc_transpose_of_sym h.symB)
    (antiCirc_transpose c) (antiCirc_transpose c)
    (grpCirc_mul_comm a b) (grpCirc_comm_antiCirc_of_sym h.symA c)
    (grpCirc_comm_antiCirc_of_sym h.symA c) (grpCirc_comm_antiCirc_of_sym h.symB c)
    (grpCirc_comm_antiCirc_of_sym h.symB c) rfl ?_
  ext g h'
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    grpCirc_mul_self_of_sym h.symA, grpCirc_mul_self_of_sym h.symB, antiCirc_mul_self]
  have hp := h.pafSum (h' - g)
  have h2 : pafG a (h' - g) + pafG b (h' - g) + pafG c (h' - g) + pafG c (h' - g) =
      pafG a (h' - g) + pafG b (h' - g) + 2 * pafG c (h' - g) := by ring
  rw [h2, hp]
  by_cases hgh : g = h'
  · subst hgh; simp
  · have hne : h' - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hgh)
    simp [hgh, hne]

/-- **Corollary 1a**: Every Abelian Asymmetric Propus triple on `G` yields a quaternary Hadamard
matrix `BH(4, 2 * |G|)`. -/
theorem bh4_of_abelian_asymmetric_propus {a b c : G → ℤ} (h : IsAbelianAsymPropus a b c) :
    ∃ (R I : Matrix (Fin (2 * Fintype.card G)) (Fin (2 * Fintype.card G)) ℤ), IsBH4' R I := by
  rcases wt_of_abelian_asymmetric_propus h with ⟨A, B, C, D, hwt⟩
  exact bh4_of_wt' hwt

/-- **Corollary 1b**: Every Abelian Asymmetric Propus triple on `G` yields a real Hadamard matrix
of order `4 * |G|`. -/
theorem hadamard_of_abelian_asymmetric_propus {a b c : G → ℤ} (h : IsAbelianAsymPropus a b c) :
    ∃ H : Matrix (Fin (4 * Fintype.card G)) (Fin (4 * Fintype.card G)) ℝ,
      Hadamard.IsHadamard H := by
  rcases bh4_of_abelian_asymmetric_propus h with ⟨R, I, hbh⟩
  have hreal := hadamard_of_bh4' hbh
  have heq : 2 * (2 * Fintype.card G) = 4 * Fintype.card G := by ring
  exact heq ▸ (⟨_, hreal⟩ : ∃ H : Matrix (Fin (2 * (2 * Fintype.card G)))
    (Fin (2 * (2 * Fintype.card G))) ℝ, Hadamard.IsHadamard H)

/- ### Part 2: 1-Bordered Abelian Asymmetric Propus → Symmetric Commuting `WT(|G| + 1)` -/

/-- A **1-Bordered Abelian Asymmetric Propus** triple `(a, b, c)` on a finite abelian group `G`
(e.g., an even-order group `G` of order `w - 1` with `α = 1, β = -1, γ = 1`, `∑ a = 0`,
`∑ b = -2`, `∑ c = 0`, and `c` completely asymmetric!). -/
structure IsBorderedAsymPropus (α β γ : ℤ) (a b c : G → ℤ) : Prop where
  pmα : α = 1 ∨ α = -1
  pmβ : β = 1 ∨ β = -1
  pmγ : γ = 1 ∨ γ = -1
  pmA : ∀ g, a g = 1 ∨ a g = -1
  pmB : ∀ g, b g = 1 ∨ b g = -1
  pmC : ∀ g, c g = 1 ∨ c g = -1
  symA : ∀ g, a (-g) = a g
  symB : ∀ g, b (-g) = b g
  commAB_sum : α - ∑ g : G, a g = β - ∑ g : G, b g
  commAC_sum : α - ∑ g : G, a g = γ - ∑ g : G, c g
  orthBorder : (α + ∑ g : G, a g) + (β + ∑ g : G, b g) + 2 * (γ + ∑ g : G, c g) = 0
  pafOff : ∀ s : G, s ≠ 0 → pafG a s + pafG b s + 2 * pafG c s = -4

private def bordCirc (α : ℤ) (x : G → ℤ) : Matrix (Option G) (Option G) ℤ
  | none, none => α
  | none, some _ => 1
  | some _, none => 1
  | some g, some h => x (g - h)

private def bordAnti (γ : ℤ) (c : G → ℤ) : Matrix (Option G) (Option G) ℤ
  | none, none => γ
  | none, some _ => 1
  | some _, none => 1
  | some g, some h => c (g + h)

private lemma sum_shift_sub {G : Type*} [AddCommGroup G] [Fintype G] (x : G → ℤ) (g : G) :
    ∑ k : G, x (g - k) = ∑ u : G, x u := by
  let e : G ≃ G := {
    toFun := fun u => g - u
    invFun := fun k => g - k
    left_inv := fun u => sub_sub_cancel g u
    right_inv := fun k => sub_sub_cancel g k
  }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => by simp [e]

private lemma sum_shift_sub_right {G : Type*} [AddCommGroup G] [Fintype G] (x : G → ℤ) (h : G) :
    ∑ k : G, x (k - h) = ∑ u : G, x u := by
  let e : G ≃ G := {
    toFun := fun u => u + h
    invFun := fun k => k - h
    left_inv := fun u => add_sub_cancel_right u h
    right_inv := fun k => sub_add_cancel k h
  }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun u _ => by simp [e]

private lemma sum_shift_add {G : Type*} [AddCommGroup G] [Fintype G] (c : G → ℤ) (g : G) :
    ∑ k : G, c (g + k) = ∑ u : G, c u := by
  exact Equiv.sum_comp (Equiv.addLeft g) c

private lemma sum_shift_add_right {G : Type*} [AddCommGroup G] [Fintype G] (c : G → ℤ) (h : G) :
    ∑ k : G, c (k + h) = ∑ u : G, c u := by
  exact Equiv.sum_comp (Equiv.addRight h) c

/-- **Theorem 2 (1-Bordered Abelian Asymmetric Propus → Symmetric Commuting `WT(|G| + 1)`)**:
Every 1-bordered asymmetric Propus triple `(a, b, c)` on a finite abelian group `G` (`a, b`
symmetric, `c` arbitrary/asymmetric!) yields a symmetric commuting `WT(|G| + 1)` quadruple. -/
theorem wt_of_bordered_asymmetric_propus {α β γ : ℤ} {a b c : G → ℤ}
    (h : IsBorderedAsymPropus α β γ a b c) :
    ∃ (A B C D : Matrix (Fin (Fintype.card G + 1)) (Fin (Fintype.card G + 1)) ℤ),
      IsSymCommWT' A B C D := by
  have hwt_opt : ∃ (A B C D : Matrix (Fin (Fintype.card (Option G)))
      (Fin (Fintype.card (Option G))) ℤ), IsSymCommWT' A B C D := by
    refine reindex_symCommWT
      (A := bordCirc α a) (B := bordCirc β b) (C := bordAnti γ c) (D := bordAnti γ c)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_
    · intro i j; cases i <;> cases j <;> simp [bordCirc, h.pmα, h.pmA]
    · intro i j; cases i <;> cases j <;> simp [bordCirc, h.pmβ, h.pmB]
    · intro i j; cases i <;> cases j <;> simp [bordAnti, h.pmγ, h.pmC]
    · intro i j; cases i <;> cases j <;> simp [bordAnti, h.pmγ, h.pmC]
    · ext i j; cases i <;> cases j <;> simp [bordCirc]
      rename_i g h'; rw [← h.symA (h' - g), neg_sub]
    · ext i j; cases i <;> cases j <;> simp [bordCirc]
      rename_i g h'; rw [← h.symB (h' - g), neg_sub]
    · ext i j; cases i <;> cases j <;> simp [bordAnti, add_comm]
    · ext i j; cases i <;> cases j <;> simp [bordAnti, add_comm]
    · ext i j; simp only [Matrix.mul_apply, Fintype.sum_option]
      cases i <;> cases j
      · simp [bordCirc, mul_comm]
      · simp only [bordCirc, one_mul, sum_shift_sub_right]
        linarith [h.commAB_sum]
      · simp only [bordCirc, mul_one, sum_shift_sub]
        linarith [h.commAB_sum]
      · simp only [bordCirc, one_mul]
        congr 1
        exact congrFun (congrFun (grpCirc_mul_comm a b) _) _
    · ext i j; simp only [Matrix.mul_apply, Fintype.sum_option]
      cases i <;> cases j
      · simp [bordCirc, bordAnti, mul_comm]
      · simp only [bordCirc, bordAnti, one_mul, sum_shift_add_right, sum_shift_sub_right]
        linarith [h.commAC_sum]
      · simp only [bordCirc, bordAnti, mul_one, sum_shift_sub, sum_shift_add]
        linarith [h.commAC_sum]
      · simp only [bordCirc, bordAnti, one_mul]
        congr 1
        exact congrFun (congrFun (grpCirc_comm_antiCirc_of_sym h.symA c) _) _
    · ext i j; simp only [Matrix.mul_apply, Fintype.sum_option]
      cases i <;> cases j
      · simp [bordCirc, bordAnti, mul_comm]
      · simp only [bordCirc, bordAnti, one_mul, sum_shift_add_right, sum_shift_sub_right]
        linarith [h.commAC_sum]
      · simp only [bordCirc, bordAnti, mul_one, sum_shift_sub, sum_shift_add]
        linarith [h.commAC_sum]
      · simp only [bordCirc, bordAnti, one_mul]
        congr 1
        exact congrFun (congrFun (grpCirc_comm_antiCirc_of_sym h.symA c) _) _
    · ext i j; simp only [Matrix.mul_apply, Fintype.sum_option]
      cases i <;> cases j
      · simp [bordCirc, bordAnti, mul_comm]
      · simp only [bordCirc, bordAnti, one_mul, sum_shift_add_right, sum_shift_sub_right]
        linarith [h.commAB_sum, h.commAC_sum]
      · simp only [bordCirc, bordAnti, mul_one, sum_shift_sub, sum_shift_add]
        linarith [h.commAB_sum, h.commAC_sum]
      · simp only [bordCirc, bordAnti, one_mul]
        congr 1
        exact congrFun (congrFun (grpCirc_comm_antiCirc_of_sym h.symB c) _) _
    · ext i j; simp only [Matrix.mul_apply, Fintype.sum_option]
      cases i <;> cases j
      · simp [bordCirc, bordAnti, mul_comm]
      · simp only [bordCirc, bordAnti, one_mul, sum_shift_add_right, sum_shift_sub_right]
        linarith [h.commAB_sum, h.commAC_sum]
      · simp only [bordCirc, bordAnti, mul_one, sum_shift_sub, sum_shift_add]
        linarith [h.commAB_sum, h.commAC_sum]
      · simp only [bordCirc, bordAnti, one_mul]
        congr 1
        exact congrFun (congrFun (grpCirc_comm_antiCirc_of_sym h.symB c) _) _
    · ext i j
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Fintype.card_option]
      have hα2 : α * α = 1 := by rcases h.pmα with h1 | h1 <;> simp [h1]
      have hβ2 : β * β = 1 := by rcases h.pmβ with h1 | h1 <;> simp [h1]
      have hγ2 : γ * γ = 1 := by rcases h.pmγ with h1 | h1 <;> simp [h1]
      cases i <;> cases j
      · simp only [bordCirc, bordAnti, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, ↓reduceIte, hα2, hβ2, hγ2]
        push_cast; ring
      · simp only [bordCirc, bordAnti, one_mul, mul_one, sum_shift_sub_right, sum_shift_add_right,
          reduceCtorEq, ↓reduceIte, mul_zero]
        linarith [h.orthBorder]
      · simp only [bordCirc, bordAnti, one_mul, mul_one, sum_shift_sub, sum_shift_add,
          reduceCtorEq, ↓reduceIte, mul_zero]
        linarith [h.orthBorder]
      · rename_i g h'
        simp only [bordCirc, bordAnti, one_mul]
        have hA : ∑ k : G, a (g - k) * a (k - h') = pafG a (h' - g) :=
          grpCirc_mul_self_of_sym h.symA g h'
        have hB : ∑ k : G, b (g - k) * b (k - h') = pafG b (h' - g) :=
          grpCirc_mul_self_of_sym h.symB g h'
        have hC : ∑ k : G, c (g + k) * c (k + h') = pafG c (h' - g) :=
          antiCirc_mul_self c g h'
        rw [hA, hB, hC]
        by_cases hgh : g = h'
        · subst hgh
          have hpa : pafG a 0 = (Fintype.card G : ℤ) := by
            simp only [pafG, add_zero]
            have h1 : ∀ u : G, a u * a u = 1 := fun u => by rcases h.pmA u with hu | hu <;> simp [hu]
            simp [h1]
          have hpb : pafG b 0 = (Fintype.card G : ℤ) := by
            simp only [pafG, add_zero]
            have h1 : ∀ u : G, b u * b u = 1 := fun u => by rcases h.pmB u with hu | hu <;> simp [hu]
            simp [h1]
          have hpc : pafG c 0 = (Fintype.card G : ℤ) := by
            simp only [pafG, add_zero]
            have h1 : ∀ u : G, c u * c u = 1 := fun u => by rcases h.pmC u with hu | hu <;> simp [hu]
            simp [h1]
          simp only [sub_self, hpa, hpb, hpc, ↓reduceIte, mul_one]
          push_cast; ring
        · have hne : h' - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hgh)
          have hoff := h.pafOff (h' - g) hne
          have hopt : (some g : Option G) ≠ some h' := fun h1 => hgh (Option.some.inj h1)
          simp only [hopt, ↓reduceIte, mul_zero]
          linarith
  have hc : Fintype.card (Option G) = Fintype.card G + 1 := Fintype.card_option
  exact hc ▸ hwt_opt

end AbelianAsymmetricPropus

/- ### Part 3: Universal Obstruction for Symmetric Abelian T-Matrices of Odd Order -/

section SymmetricTMatrixObstruction

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

private lemma eq_zero_of_addOrderOf_eq_one' {G : Type*} [AddCommGroup G] {g : G}
    (h : addOrderOf g = 1) : g = 0 := by
  have h1 := addOrderOf_nsmul_eq_zero g
  rw [h, one_nsmul] at h1
  exact h1

private lemma add_self_injective_of_odd' {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {a b : G}
    (h : a + a = b + b) : a = b := by
  have hdiff : (a - b) + (a - b) = 0 := by
    calc (a - b) + (a - b) = (a + a) - (b + b) := by abel
      _ = 0 := sub_eq_zero.mpr h
  have h2 : 2 • (a - b) = 0 := by rw [two_nsmul]; exact hdiff
  have hdvd2 : addOrderOf (a - b) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have hdvdG : addOrderOf (a - b) ∣ Fintype.card G := addOrderOf_dvd_card (x := a - b)
  have hcop : Nat.Coprime 2 (Fintype.card G) := Nat.coprime_two_left.mpr hodd
  have hone : addOrderOf (a - b) = 1 :=
    Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd2 hdvdG)
  exact sub_eq_zero.mp (eq_zero_of_addOrderOf_eq_one' hone)

private lemma two_dvd_sum_of_fpf_involution' {G : Type*} [DecidableEq G]
    {S : Finset G} (ι : G → G) (f : G → ℤ)
    (hι_inv : ∀ g, ι (ι g) = g)
    (hι_mem : ∀ g ∈ S, ι g ∈ S)
    (hι_ne : ∀ g ∈ S, ι g ≠ g)
    (hf_inv : ∀ g, f (ι g) = f g) :
    2 ∣ ∑ g ∈ S, f g := by
  let eqv : Setoid G := {
    r := fun a b => a = b ∨ a = ι b
    iseqv := {
      refl := fun a => Or.inl rfl
      symm := fun {a b} h => by
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (hι_inv _).symm
      trans := fun {a b c} h1 h2 => by
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (hι_inv _)
    }
  }
  let _ : DecidableRel eqv.r := fun a b => inferInstanceAs (Decidable (a = b ∨ a = ι b))
  let Q : Finset (Quotient eqv) := S.image (Quotient.mk eqv)
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk eqv) (t := Q)
    (fun g hg => Finset.mem_image_of_mem _ hg)]
  refine Finset.dvd_sum fun q hq => ?_
  rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
  have hne : ι a ≠ a := hι_ne a ha
  have hfib : S.filter (fun g => Quotient.mk eqv g = Quotient.mk eqv a) = {a, ι a} := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hq'⟩
      rcases Quotient.exact hq' with h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact ⟨ha, rfl⟩
      · exact ⟨hι_mem a ha, Quotient.sound (Or.inr rfl)⟩
  rw [hfib, Finset.sum_pair hne.symm, hf_inv a]
  exact ⟨f a, by ring⟩

private lemma pafG_sym_mod_two (hodd : Odd (Fintype.card G)) (x : G → ℤ)
    (hsym : ∀ g, x (-g) = x g)
    (htern : ∀ g, x g = 0 ∨ x g = 1 ∨ x g = -1)
    (s : G) :
    2 ∣ (pafG x (s + s) - |x s|) := by
  let ι : G → G := fun g => -(g + (s + s))
  have hι_inv : ∀ g, ι (ι g) = g := fun g => by simp [ι]; abel
  have hι_fix : ∀ g, ι g = g ↔ g = -s := by
    intro g
    constructor
    · intro h
      have h2 : g + g = (-s) + (-s) := by
        have h0 : g + g + (s + s) = 0 := by
          calc g + g + (s + s) = ι g + (g + (s + s)) := by rw [h, add_assoc]
            _ = -(g + (s + s)) + (g + (s + s)) := rfl
            _ = 0 := neg_add_cancel _
        calc g + g = g + g + (s + s) + ((-s) + (-s)) := by abel
          _ = 0 + ((-s) + (-s)) := by rw [h0]
          _ = (-s) + (-s) := zero_add _
      exact add_self_injective_of_odd' hodd h2
    · rintro rfl; simp only [ι]; abel
  let f : G → ℤ := fun g => x g * x (g + (s + s))
  have hf_inv : ∀ g, f (ι g) = f g := by
    intro g
    simp only [f, ι]
    have h1 : x (-(g + (s + s))) = x (g + (s + s)) := hsym (g + (s + s))
    have h2 : -(g + (s + s)) + (s + s) = -g := by abel
    rw [h1, h2, hsym g, mul_comm]
  have hf_fix : f (-s) = |x s| := by
    simp only [f]
    have h1 : -s + (s + s) = s := by abel
    rw [h1, hsym s]
    rcases htern s with h | h | h <;> simp [h]
  have hsplit : pafG x (s + s) - |x s| = ∑ g ∈ Finset.univ.erase (-s), f g := by
    have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (-s))
    change ∑ g : G, f g - |x s| = ∑ g ∈ Finset.univ.erase (-s), f g
    rw [← h, hf_fix]; ring
  rw [hsplit]
  refine two_dvd_sum_of_fpf_involution' ι f hι_inv ?_ ?_ hf_inv
  · intro g hg
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hfix : ι (-s) = -s := (hι_fix (-s)).mpr rfl
    have hgs : g = -s := by rw [← hι_inv g, heq, hfix]
    exact (Finset.mem_erase.mp hg).1 hgs
  · intro g hg heq
    exact (Finset.mem_erase.mp hg).1 ((hι_fix g).mp heq)

/-- A symmetric periodic abelian T-matrix quadruple on `G`. -/
structure IsSymAbelianTMatrix (t : Fin 4 → G → ℤ) : Prop where
  tern : ∀ r g, t r g = 0 ∨ t r g = 1 ∨ t r g = -1
  sym : ∀ r g, t r (-g) = t r g
  part : ∀ g, ∑ r : Fin 4, |t r g| = 1
  pafZero : ∀ s : G, s ≠ 0 → ∑ r : Fin 4, pafG (t r) s = 0

/-- **Theorem 3 (No Symmetric Abelian Periodic T-Matrices of Odd Order `|G| > 1`)**:
On ANY finite abelian group `G` of odd order `|G| > 1`, NO symmetric periodic T-matrix quadruple
exists. (Explains conceptually why Cooper–Wallis cannot use symmetric `T(t)` to multiply arbitrary
asymmetric Goethals–Seidel quadruples!) -/
theorem no_sym_abelian_tmatrix_of_odd (hodd : Odd (Fintype.card G)) (hgt : 1 < Fintype.card G)
    (t : Fin 4 → G → ℤ) : ¬ IsSymAbelianTMatrix t := by
  intro ht
  have hex : ∃ g : G, g ≠ 0 := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset G) ⊆ {0} := fun g _ => Finset.mem_singleton.mpr (hall g)
    have hle : Fintype.card G ≤ 1 := by
      simpa using Finset.card_le_card hsub
    omega
  rcases hex with ⟨g, hg⟩
  have h2g : g + g ≠ 0 := by
    intro h0
    have h0' : g + g = (0 : G) + 0 := by simpa using h0
    exact hg (add_self_injective_of_odd' hodd h0')
  have hdvd : 2 ∣ ∑ r : Fin 4, (pafG (t r) (g + g) - |t r g|) :=
    Finset.dvd_sum fun r _ => pafG_sym_mod_two hodd (t r) (ht.sym r) (ht.tern r) g
  rw [Finset.sum_sub_distrib, ht.pafZero (g + g) h2g, ht.part g, zero_sub] at hdvd
  rcases hdvd with ⟨k, hk⟩
  omega

end SymmetricTMatrixObstruction

/- ### Part 4: General Non-Circulant `3 × 3` Diagonal Pigeonhole Obstruction -/

section NonCirculantMult3Obstruction

/-- A general (NOT necessarily circulant or group-invariant!) symmetric commuting `3 × 3`
linear Williamson-type multiplier `WT(w) → WT(3w)`. -/
structure IsSymCommWTMult3 (M : Fin 4 → Fin 4 → Matrix (Fin 3) (Fin 3) ℤ) : Prop where
  tern : ∀ r k i j, M r k i j = 0 ∨ M r k i j = 1 ∨ M r k i j = -1
  sym : ∀ r k, (M r k)ᵀ = M r k
  part : ∀ r i j, ∑ k : Fin 4, |M r k i j| = 1
  comm : ∀ k r s, M r k * M s k = M s k * M r k
  sumSq : ∀ k, ∑ r : Fin 4, M r k * M r k = (3 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)

private lemma sq_eq_abs_of_tern {z : ℤ} (h : z = 0 ∨ z = 1 ∨ z = -1) : z * z = |z| := by
  rcases h with rfl | rfl | rfl <;> norm_num

private lemma univ_fin3_eq_triple {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
  apply Finset.eq_of_subset_of_card_le
  · intro x _; fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · rw [Finset.card_univ, Fintype.card_fin]
    have h1 : a ∉ ({b, c} : Finset (Fin 3)) := by simp [hab, hac]
    have h2 : b ∉ ({c} : Finset (Fin 3)) := by simp [hbc]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]

private lemma sum_fin3_triple {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Fin 3 → ℤ) : ∑ x : Fin 3, f x = f a + f b + f c := by
  rw [univ_fin3_eq_triple hab hac hbc]
  have h1 : a ∉ ({b, c} : Finset (Fin 3)) := by simp [hab, hac]
  have h2 : b ∉ ({c} : Finset (Fin 3)) := by simp [hbc]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]; ring

private lemma unique_nz_of_sum_abs_eq_one {f : Fin 4 → ℤ}
    (ht : ∀ r, f r = 0 ∨ f r = 1 ∨ f r = -1) (hsum : ∑ r : Fin 4, |f r| = 1) :
    ∃ r0 : Fin 4, f r0 ≠ 0 ∧ ∀ r : Fin 4, r ≠ r0 → f r = 0 := by
  have hex : ∃ r0 : Fin 4, f r0 ≠ 0 := by
    by_contra h; push Not at h
    have : ∑ r : Fin 4, |f r| = 0 := Finset.sum_eq_zero fun r _ => by simp [h r]
    omega
  rcases hex with ⟨r0, hr0⟩
  have habs0 : |f r0| = 1 := by rcases ht r0 with h | h | h <;> simp [h] at hr0 ⊢
  refine ⟨r0, hr0, fun r hne => ?_⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 4 => |f j|) (Finset.mem_univ r0)
  have hzero : ∑ j ∈ Finset.univ.erase r0, |f j| = 0 := by linarith
  have hle : |f r| ≤ ∑ j ∈ Finset.univ.erase r0, |f j| :=
    Finset.single_le_sum (f := fun j : Fin 4 => |f j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩)
  have hge := abs_nonneg (f r)
  exact abs_eq_zero.mp (by omega)

private lemma all_zero_of_sum_abs_eq_zero {f : Fin 4 → ℤ} (hsum : ∑ r : Fin 4, |f r| = 0) :
    ∀ r : Fin 4, f r = 0 := by
  intro r
  have hle : |f r| ≤ ∑ j : Fin 4, |f j| :=
    Finset.single_le_sum (f := fun j : Fin 4 => |f j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
  have hge := abs_nonneg (f r)
  exact abs_eq_zero.mp (by omega)

private lemma exists_nz_of_sum_abs_pos {f : Fin 4 → ℤ} (hpos : 0 < ∑ r : Fin 4, |f r|) :
    ∃ r : Fin 4, f r ≠ 0 := by
  by_contra h; push Not at h
  have : ∑ r : Fin 4, |f r| = 0 := Finset.sum_eq_zero fun r _ => by simp [h r]
  omega

/-- Single-variable `3 × 3` symmetric commuting diagonal dichotomy:
for any symmetric commuting ternary `A : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ` with `∑ A_r^2 = 3 I_3`,
either all `3` diagonal entries concentrate on a single coordinate `i`, or the total diagonal
weight is at least `5`. -/
private lemma sym_comm_three_diag_dichotomy (A : Fin 4 → Matrix (Fin 3) (Fin 3) ℤ)
    (htern : ∀ r i j, A r i j = 0 ∨ A r i j = 1 ∨ A r i j = -1)
    (hsym : ∀ r, (A r)ᵀ = A r)
    (hcomm : ∀ r s, A r * A s = A s * A r)
    (hsq : ∑ r : Fin 4, A r * A r = (3 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ)) :
    (∃ i : Fin 3, ∑ r : Fin 4, |A r i i| = 3 ∧ ∑ i' : Fin 3, ∑ r : Fin 4, |A r i' i'| = 3) ∨
      5 ≤ ∑ i : Fin 3, ∑ r : Fin 4, |A r i i| := by
  have hsym_el : ∀ r i j, A r j i = A r i j := fun r i j => by
    have := congrFun (congrFun (hsym r) i) j
    simpa [Matrix.transpose_apply] using this
  let d : Fin 3 → ℤ := fun i => ∑ r : Fin 4, |A r i i|
  let e : Fin 3 → Fin 3 → ℤ := fun i j => ∑ r : Fin 4, |A r i j|
  have he_sym : ∀ i j, e i j = e j i := fun i j =>
    Finset.sum_congr rfl fun r _ => by rw [hsym_el r i j]
  have hd_nn : ∀ i, 0 ≤ d i := fun i => Finset.sum_nonneg fun r _ => abs_nonneg _
  have he_nn : ∀ i j, 0 ≤ e i j := fun i j => Finset.sum_nonneg fun r _ => abs_nonneg _
  have hdiag_eq : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → d a + e a b + e a c = 3 := by
    intro a b c hab hac hbc
    have h1 := congrFun (congrFun hsq a) a
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      ↓reduceIte, smul_eq_mul, mul_one] at h1
    have h2 : ∑ r : Fin 4, ∑ x : Fin 3, A r a x * A r x a = d a + e a b + e a c := by
      simp_rw [sum_fin3_triple hab hac hbc, hsym_el, Finset.sum_add_distrib]
      have hs : ∀ i j, ∑ r : Fin 4, A r i j * A r i j = ∑ r : Fin 4, |A r i j| := fun i j =>
        Finset.sum_congr rfl fun r _ => sq_eq_abs_of_tern (htern r i j)
      simp only [d, e, hs]
    linarith
  have hoff_eq : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      ∑ r : Fin 4, (A r a a * A r a b + A r a b * A r b b + A r a c * A r c b) = 0 := by
    intro a b c hab hac hbc
    have h1 := congrFun (congrFun hsq a) b
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply,
      hab, ↓reduceIte, smul_eq_mul, mul_zero] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sum_fin3_triple hab hac hbc]
  have hcomm_eq : ∀ (r s : Fin 4) (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
      A r a a * A s a b + A r a b * A s b b + A r a c * A s c b =
      A s a a * A r a b + A s a b * A r b b + A s a c * A r c b := by
    intro r s a b c hab hac hbc
    have h1 := congrFun (congrFun (hcomm r s) a) b
    simp only [Matrix.mul_apply] at h1
    rw [sum_fin3_triple hab hac hbc, sum_fin3_triple hab hac hbc] at h1
    exact h1
  -- Total parity: d 0 + d 1 + d 2 + 2*(e 0 1 + e 0 2 + e 1 2) = 9
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hD0 := hdiag_eq 0 1 2 h01 h02 h12
  have hD1 := hdiag_eq 1 0 2 h01.symm h12 h02
  have hD2 := hdiag_eq 2 0 1 h02.symm h12.symm h01
  rw [he_sym 1 0] at hD1
  rw [he_sym 2 0, he_sym 2 1] at hD2
  have hdtot_sum : ∑ i : Fin 3, d i = d 0 + d 1 + d 2 := sum_fin3_triple h01 h02 h12 d
  have hparity : d 0 + d 1 + d 2 + 2 * (e 0 1 + e 0 2 + e 1 2) = 9 := by linarith
  -- Elimination Lemma 1: pattern (1, 0, 0) is impossible
  have no_100 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → d a = 1 → d b = 0 → d c = 0 → False := by
    intro a b c hab hac hbc hda hdb hdc
    have ha := hdiag_eq a b c hab hac hbc
    have hb := hdiag_eq b a c hab.symm hbc hac
    have hc := hdiag_eq c a b hac.symm hbc.symm hab
    rw [he_sym b a] at hb; rw [he_sym c a, he_sym c b] at hc
    have heab : e a b = 1 := by linarith
    have heac : e a c = 1 := by linarith
    have hb0 : ∀ r, A r b b = 0 := all_zero_of_sum_abs_eq_zero hdb
    have hc0 : ∀ r, A r c c = 0 := all_zero_of_sum_abs_eq_zero hdc
    rcases unique_nz_of_sum_abs_eq_one (fun r => htern r a b) heab with ⟨r1, hr1, hr1_o⟩
    rcases unique_nz_of_sum_abs_eq_one (fun r => htern r a c) heac with ⟨r2, hr2, hr2_o⟩
    have hoff_bc := hoff_eq b c a hbc hab.symm hac.symm
    have hsum_bc : ∑ r : Fin 4, A r b a * A r a c = 0 := by
      rw [← hoff_bc]
      refine Finset.sum_congr rfl fun r _ => by simp [hb0 r, hc0 r]
    have hne12 : r1 ≠ r2 := by
      intro heq; subst heq
      have hsingle : ∑ r : Fin 4, A r b a * A r a c = A r1 b a * A r1 a c := by
        rw [Finset.sum_eq_single r1]
        · intro r _ hne; rw [hsym_el r a b, hr1_o r hne, zero_mul]
        · intro h; exact absurd (Finset.mem_univ r1) h
      rw [hsingle, hsym_el r1 a b] at hsum_bc
      exact mul_ne_zero hr1 hr2 hsum_bc
    have hcm := hcomm_eq r1 r2 b c a hbc hab.symm hac.symm
    rw [hb0 r1, hb0 r2, hc0 r1, hc0 r2, hsym_el r1 a b, hsym_el r2 a b,
      hr1_o r2 hne12.symm, hr2_o r1 hne12] at hcm
    simp only [zero_mul, mul_zero, zero_add] at hcm
    exact mul_ne_zero hr1 hr2 hcm
  -- Elimination Lemma 2: pattern (2, 1, 0) is impossible
  have no_210 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → d a = 2 → d b = 1 → d c = 0 → False := by
    intro a b c hab hac hbc hda hdb hdc
    have ha := hdiag_eq a b c hab hac hbc
    have hb := hdiag_eq b a c hab.symm hbc hac
    have hc := hdiag_eq c a b hac.symm hbc.symm hab
    rw [he_sym b a] at hb; rw [he_sym c a, he_sym c b] at hc
    have heab : e a b = 0 := by linarith
    have heac : e a c = 1 := by linarith
    have hebc : e b c = 2 := by linarith
    have hab0 : ∀ r, A r a b = 0 := all_zero_of_sum_abs_eq_zero heab
    rcases unique_nz_of_sum_abs_eq_one (fun r => htern r a c) heac with ⟨r0, hr0, hr0_o⟩
    have hoff_ab := hoff_eq a b c hab hac hbc
    have hsum_ab : ∑ r : Fin 4, A r a c * A r c b = 0 := by
      rw [← hoff_ab]
      refine Finset.sum_congr rfl fun r _ => by simp [hab0 r]
    have hsingle : ∑ r : Fin 4, A r a c * A r c b = A r0 a c * A r0 c b := by
      rw [Finset.sum_eq_single r0]
      · intro r _ hne; rw [hr0_o r hne, zero_mul]
      · intro h; exact absurd (Finset.mem_univ r0) h
    rw [hsingle] at hsum_ab
    have hr0_cb : A r0 c b = 0 := (mul_eq_zero.mp hsum_ab).resolve_left hr0
    have hex_r1 : ∃ r1 : Fin 4, A r1 c b ≠ 0 := by
      have hpos : 0 < ∑ r : Fin 4, |A r c b| := by
        change 0 < e c b; rw [he_sym c b]; omega
      exact exists_nz_of_sum_abs_pos hpos
    rcases hex_r1 with ⟨r1, hr1⟩
    have hne01 : r1 ≠ r0 := fun heq => hr1 (heq ▸ hr0_cb)
    have hcm := hcomm_eq r0 r1 a b c hab hac hbc
    rw [hab0 r0, hab0 r1, hr0_o r1 hne01, hr0_cb] at hcm
    simp only [mul_zero, zero_mul, zero_add, add_zero] at hcm
    exact mul_ne_zero hr0 hr1 hcm
  -- Elimination Lemma 3: pattern (1, 1, 1) is impossible
  have no_111 : d 0 = 1 → d 1 = 1 → d 2 = 1 → False := by
    intro hd0 hd1 hd2
    have he01 : e 0 1 = 1 := by linarith
    have he02 : e 0 2 = 1 := by linarith
    have he12 : e 1 2 = 1 := by linarith
    rcases unique_nz_of_sum_abs_eq_one (fun r => htern r 0 1) he01 with ⟨r01, hr01, hr01_o⟩
    rcases unique_nz_of_sum_abs_eq_one (fun r => htern r 0 2) he02 with ⟨r02, hr02, hr02_o⟩
    rcases unique_nz_of_sum_abs_eq_one (fun r => htern r 1 2) he12 with ⟨r12, hr12, hr12_o⟩
    -- Helper: if r_ab ≠ r_ac and r_ab ≠ r_bc? Let's split cleanly on equalities among r01, r02, r12!
    -- Symmetry helper: when r_ab ≠ r_ac = r_bc (for pairwise distinct a, b, c):
    have no_two_eq : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
        ∀ r1 r2 : Fin 4, r1 ≠ r2 →
        A r1 a b ≠ 0 → (∀ r, r ≠ r1 → A r a b = 0) →
        A r2 a c ≠ 0 → (∀ r, r ≠ r2 → A r a c = 0) →
        A r2 b c ≠ 0 → (∀ r, r ≠ r2 → A r b c = 0) →
        d a = 1 → d b = 1 → d c = 1 → False := by
      intro a b c hab hac hbc r1 r2 hne hab1 hab1_o hac2 hac2_o hbc2 hbc2_o hda' hdb' hdc'
      have hof_ab := hoff_eq a b c hab hac hbc
      have hof_ac := hoff_eq a c b hac hab hbc.symm
      have hof_bc := hoff_eq b c a hbc hab.symm hac.symm
      -- Simplify hof_ac: only r2 has A r a c ≠ 0, and A r a b * A r b c = 0 for all r (since r1 ≠ r2)!
      have hsum_ac : A r2 a c * (A r2 a a + A r2 c c) = 0 := by
        have hterm : ∀ r : Fin 4, A r a a * A r a c + A r a c * A r c c + A r a b * A r b c =
            if r = r2 then A r2 a c * (A r2 a a + A r2 c c) else 0 := by
          intro r
          by_cases hr : r = r2
          · rw [hr, hab1_o r2 hne.symm]; simp only [if_true]; ring
          · rw [hac2_o r hr, hbc2_o r hr]; simp [hr]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hof_ac
        exact hof_ac
      have hsum_bc : A r2 b c * (A r2 b b + A r2 c c) = 0 := by
        have hterm : ∀ r : Fin 4, A r b b * A r b c + A r b c * A r c c + A r b a * A r a c =
            if r = r2 then A r2 b c * (A r2 b b + A r2 c c) else 0 := by
          intro r
          by_cases hr : r = r2
          · rw [hr, hsym_el r2 a b, hab1_o r2 hne.symm]; simp only [if_true]; ring
          · rw [hbc2_o r hr, hac2_o r hr]; simp [hr]
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hof_bc
        exact hof_bc
      have hsum_ab : A r1 a b * (A r1 a a + A r1 b b) + A r2 a c * A r2 c b = 0 := by
        have h1 : ∑ r : Fin 4, (A r a a * A r a b + A r a b * A r b b) =
            A r1 a b * (A r1 a a + A r1 b b) := by
          rw [Finset.sum_eq_single r1]
          · ring
          · intro r _ hr; rw [hab1_o r hr]; ring
          · intro h; exact absurd (Finset.mem_univ r1) h
        have h2 : ∑ r : Fin 4, A r a c * A r c b = A r2 a c * A r2 c b := by
          rw [Finset.sum_eq_single r2]
          · intro r _ hr; rw [hac2_o r hr, zero_mul]
          · intro h; exact absurd (Finset.mem_univ r2) h
        rw [Finset.sum_add_distrib, h1, h2] at hof_ab
        exact hof_ab
      have hac_zero : A r2 a a + A r2 c c = 0 := (mul_eq_zero.mp hsum_ac).resolve_left hac2
      have hbc_zero : A r2 b b + A r2 c c = 0 := (mul_eq_zero.mp hsum_bc).resolve_left hbc2
      have hab_nz : A r1 a a + A r1 b b ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_add, hsym_el r2 b c] at hsum_ab
        exact mul_ne_zero hac2 hbc2 hsum_ab
      -- Since A r1 a a + A r1 b b ≠ 0 and A r1 a b * (A r1 a a + A r1 b b) = ±1,
      -- exactly one of A r1 a a, A r1 b b is ±1 and the other is 0!
      have hsum_pm1 : |A r1 a a + A r1 b b| = 1 := by
        have h1 : |A r1 a b * (A r1 a a + A r1 b b)| = |-(A r2 a c * A r2 c b)| := by
          congr 1; linarith
        rw [abs_mul, abs_neg, abs_mul, hsym_el r2 b c] at h1
        have h_ab : |A r1 a b| = 1 := by rcases htern r1 a b with h | h | h <;> simp [h] at hab1 ⊢
        have h_ac : |A r2 a c| = 1 := by rcases htern r2 a c with h | h | h <;> simp [h] at hac2 ⊢
        have h_bc : |A r2 b c| = 1 := by rcases htern r2 b c with h | h | h <;> simp [h] at hbc2 ⊢
        rw [h_ab, h_ac, h_bc, one_mul, one_mul] at h1
        exact h1
      -- Helper: if A r1 x x ≠ 0 and d x = 1, then A r2 x x = 0!
      have uniq_diag : ∀ x : Fin 3, d x = 1 → A r1 x x ≠ 0 → A r2 x x = 0 := by
        intro x hdx hx1
        rcases unique_nz_of_sum_abs_eq_one (fun r => htern r x x) hdx with ⟨rx, _, hrx_o⟩
        have hrx : r1 = rx := by by_contra h'; exact hx1 (hrx_o r1 h')
        exact hrx_o r2 (hrx ▸ hne.symm)
      -- Split on which of A r1 a a, A r1 b b is nonzero!
      have hcases : (A r1 a a ≠ 0 ∧ A r1 b b = 0) ∨ (A r1 a a = 0 ∧ A r1 b b ≠ 0) := by
        rcases htern r1 a a with ha1 | ha1 | ha1 <;> rcases htern r1 b b with hb1 | hb1 | hb1 <;>
          simp [ha1, hb1] at hsum_pm1 ⊢
      -- By symmetry of (a, b), both cases give the exact same contradiction from commutativity!
      rcases hcases with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩
      · have hr2_aa : A r2 a a = 0 := uniq_diag a hda' ha1
        have hr2_cc : A r2 c c = 0 := by linarith
        have hr2_bb : A r2 b b = 0 := by linarith
        -- Commutativity at (b, c): A r1 b a * A r2 a c = A r2 b c * A r1 c c → A r1 c c ≠ 0
        have hcm_bc := hcomm_eq r1 r2 b c a hbc hab.symm hac.symm
        rw [hb1, hr2_bb, hr2_cc, hbc2_o r1 hne, hac2_o r1 hne, hsym_el r1 a b,
          hsym_el r2 a b, hab1_o r2 hne.symm] at hcm_bc
        simp only [zero_mul, mul_zero, zero_add, add_zero] at hcm_bc
        have hr1_cc : A r1 c c ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hcm_bc; exact mul_ne_zero hab1 hac2 hcm_bc
        -- Commutativity at (a, c): A r1 a a * A r2 a c + A r1 a b * A r2 b c = A r2 a c * A r1 c c
        have hcm_ac := hcomm_eq r1 r2 a c b hac hab hbc.symm
        rw [hr2_aa, hr2_cc, hac2_o r1 hne, hbc2_o r1 hne, hab1_o r2 hne.symm] at hcm_ac
        simp only [mul_zero, zero_add, add_zero] at hcm_ac
        -- Multiply hsum_ab by A r1 a b (using A r1 a b ^ 2 = 1) and compare!
        rw [hb1, add_zero, hsym_el r2 b c] at hsum_ab
        have hab_sq : A r1 a b * A r1 a b = 1 := by
          rcases htern r1 a b with h | h | h <;> simp [h] at hab1 ⊢
        have hac_sq : A r2 a c * A r2 a c = 1 := by
          rcases htern r2 a c with h | h | h <;> simp [h] at hac2 ⊢
        -- LHS of hcm_ac is A r1 a a * A r2 a c + A r1 a b * A r2 b c:
        -- Multiply by A r1 a b * A r2 a c:
        --   (A r1 a b * A r1 a a) * (A r2 a c)^2 + (A r1 a b)^2 * (A r2 a c * A r2 b c)
        --   = A r1 a b * A r1 a a + A r2 a c * A r2 b c = 0 (by hsum_ab)!!
        have hlhs0 : A r1 a a * A r2 a c + A r1 a b * A r2 b c = 0 := by
          have hmul : (A r1 a b * A r2 a c) * (A r1 a a * A r2 a c + A r1 a b * A r2 b c) = 0 := by
            calc (A r1 a b * A r2 a c) * (A r1 a a * A r2 a c + A r1 a b * A r2 b c)
                = (A r1 a b * A r1 a a) * (A r2 a c * A r2 a c) +
                  (A r1 a b * A r1 a b) * (A r2 a c * A r2 b c) := by ring
              _ = A r1 a b * A r1 a a + A r2 a c * A r2 b c := by rw [hab_sq, hac_sq]; ring
              _ = 0 := hsum_ab
          exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hab1 hac2)
        rw [hlhs0] at hcm_ac
        exact mul_ne_zero hac2 hr1_cc hcm_ac.symm
      · have hr2_bb : A r2 b b = 0 := uniq_diag b hdb' hb1
        have hr2_cc : A r2 c c = 0 := by linarith
        have hr2_aa : A r2 a a = 0 := by linarith
        have hcm_ac := hcomm_eq r1 r2 a c b hac hab hbc.symm
        rw [ha1, hr2_aa, hr2_cc, hac2_o r1 hne, hbc2_o r1 hne, hab1_o r2 hne.symm] at hcm_ac
        simp only [zero_mul, mul_zero, zero_add, add_zero] at hcm_ac
        have hr1_cc : A r1 c c ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hcm_ac; exact mul_ne_zero hab1 hbc2 hcm_ac
        have hcm_bc := hcomm_eq r1 r2 b c a hbc hab.symm hac.symm
        rw [hr2_bb, hr2_cc, hbc2_o r1 hne, hac2_o r1 hne, hsym_el r1 a b,
          hsym_el r2 a b, hab1_o r2 hne.symm] at hcm_bc
        simp only [mul_zero, zero_add, add_zero] at hcm_bc
        rw [ha1, zero_add, hsym_el r2 b c] at hsum_ab
        have hab_sq : A r1 a b * A r1 a b = 1 := by
          rcases htern r1 a b with h | h | h <;> simp [h] at hab1 ⊢
        have hbc_sq : A r2 b c * A r2 b c = 1 := by
          rcases htern r2 b c with h | h | h <;> simp [h] at hbc2 ⊢
        have hlhs0 : A r1 b b * A r2 b c + A r1 a b * A r2 a c = 0 := by
          have hmul : (A r1 a b * A r2 b c) * (A r1 b b * A r2 b c + A r1 a b * A r2 a c) = 0 := by
            calc (A r1 a b * A r2 b c) * (A r1 b b * A r2 b c + A r1 a b * A r2 a c)
                = (A r1 a b * A r1 b b) * (A r2 b c * A r2 b c) +
                  (A r1 a b * A r1 a b) * (A r2 a c * A r2 b c) := by ring
              _ = A r1 a b * A r1 b b + A r2 a c * A r2 b c := by rw [hab_sq, hbc_sq]; ring
              _ = 0 := hsum_ab
          exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hab1 hbc2)
        rw [hlhs0] at hcm_bc
        exact mul_ne_zero hbc2 hr1_cc hcm_bc.symm
    -- Now split on equalities among r01, r02, r12:
    by_cases h1 : r01 = r02
    · by_cases h2 : r01 = r12
      · -- All three equal: r01 = r02 = r12!
        subst h1; subst h2
        have hp_mod2 : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
            A r01 a b ≠ 0 → (∀ r, r ≠ r01 → A r a b = 0) →
            A r01 a c ≠ 0 → (∀ r, r ≠ r01 → A r a c = 0) →
            A r01 b c ≠ 0 → (A r01 a a + A r01 b b) % 2 ≠ 0 := by
          intro a b c hab hac hbc hab1 hab1_o hac1 hac1_o hbc1
          have hof := hoff_eq a b c hab hac hbc
          have hsingle : ∑ r : Fin 4, (A r a a * A r a b + A r a b * A r b b + A r a c * A r c b) =
              A r01 a b * (A r01 a a + A r01 b b) + A r01 a c * A r01 b c := by
            rw [Finset.sum_eq_single r01]
            · rw [hsym_el r01 b c]; ring
            · intro r _ hr; rw [hab1_o r hr, hac1_o r hr]; ring
            · intro h; exact absurd (Finset.mem_univ r01) h
          rw [hsingle] at hof
          have h_ac : |A r01 a c| = 1 := by rcases htern r01 a c with h | h | h <;> simp [h] at hac1 ⊢
          have h_bc : |A r01 b c| = 1 := by rcases htern r01 b c with h | h | h <;> simp [h] at hbc1 ⊢
          have h_ab : |A r01 a b| = 1 := by rcases htern r01 a b with h | h | h <;> simp [h] at hab1 ⊢
          have habs : |A r01 a a + A r01 b b| = 1 := by
            have h' : |A r01 a b * (A r01 a a + A r01 b b)| = |-(A r01 a c * A r01 b c)| := by
              congr 1; linarith
            rw [abs_mul, abs_neg, abs_mul, h_ab, h_ac, h_bc, one_mul, one_mul] at h'
            exact h'
          rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp habs with h1 | h1 <;> omega
        have hm01 := hp_mod2 0 1 2 h01 h02 h12 hr01 hr01_o hr02 hr02_o hr12
        have hm02 := hp_mod2 0 2 1 h02 h01 h12.symm hr02 hr02_o hr01 hr01_o (by rw [hsym_el r01 1 2]; exact hr12)
        have hm12 := hp_mod2 1 2 0 h12 h01.symm h02.symm hr12 hr12_o
          (by rw [hsym_el r01 0 1]; exact hr01) (fun r hr => by rw [hsym_el r 0 1]; exact hr01_o r hr)
          (by rw [hsym_el r01 0 2]; exact hr02)
        omega
      · subst h1
        exact no_two_eq 1 2 0 h12 h01.symm h02.symm r12 r01 (Ne.symm h2) hr12 hr12_o
          (by rw [hsym_el r01 0 1]; exact hr01) (fun r hr => by rw [hsym_el r 0 1]; exact hr01_o r hr)
          (by rw [hsym_el r01 0 2]; exact hr02) (fun r hr => by rw [hsym_el r 0 2]; exact hr02_o r hr)
          hd1 hd2 hd0
    · by_cases h2 : r02 = r12
      · subst h2
        exact no_two_eq 0 1 2 h01 h02 h12 r01 r02 h1 hr01 hr01_o hr02 hr02_o
          hr12 hr12_o hd0 hd1 hd2
      · by_cases h3 : r01 = r12
        · subst h3
          exact no_two_eq 0 2 1 h02 h01 h12.symm r02 r01 (Ne.symm h1) hr02 hr02_o hr01 hr01_o
            (by rw [hsym_el r01 1 2]; exact hr12) (fun r hr => by rw [hsym_el r 1 2]; exact hr12_o r hr)
            hd0 hd2 hd1
        · -- All three r01, r02, r12 pairwise distinct: commutativity at (1, 2) for (r01, r02) gives ±1 = 0!
          have hcm := hcomm_eq r01 r02 1 2 0 h12 h01.symm h02.symm
          rw [hr12_o r01 h3, hr12_o r02 h2, hsym_el r01 0 1, hsym_el r02 0 1,
            hr01_o r02 (Ne.symm h1), hr02_o r01 h1] at hcm
          simp only [mul_zero, zero_mul, zero_add] at hcm
          exact mul_ne_zero hr01 hr02 hcm
  -- Now finish by elementary case analysis on d 0, d 1, d 2 ≥ 0 with d 0 + d 1 + d 2 odd!
  have hd0_nn := hd_nn 0
  have hd1_nn := hd_nn 1
  have hd2_nn := hd_nn 2
  by_cases hge5 : 5 ≤ d 0 + d 1 + d 2
  · right; rw [hdtot_sum]; exact hge5
  · left
    have hsum13 : d 0 + d 1 + d 2 = 1 ∨ d 0 + d 1 + d 2 = 3 := by omega
    rcases hsum13 with h1 | h3
    · -- Sum = 1: one of (1,0,0), (0,1,0), (0,0,1) — all eliminated by no_100!
      by_cases h0 : d 0 = 1
      · exact (no_100 0 1 2 h01 h02 h12 h0 (by omega) (by omega)).elim
      · by_cases h1' : d 1 = 1
        · exact (no_100 1 0 2 h01.symm h12 h02 h1' (by omega) (by omega)).elim
        · exact (no_100 2 0 1 h02.symm h12.symm h01 (by omega) (by omega) (by omega)).elim
    · -- Sum = 3: either (3,0,0) perm (our goal!), or (1,1,1) / (2,1,0) perm (eliminated!)
      by_cases h30 : d 0 = 3
      · exact ⟨0, h30, by rw [hdtot_sum]; exact h3⟩
      · by_cases h31 : d 1 = 3
        · exact ⟨1, h31, by rw [hdtot_sum]; exact h3⟩
        · by_cases h32 : d 2 = 3
          · exact ⟨2, h32, by rw [hdtot_sum]; exact h3⟩
          · -- Neither is 3, sum is 3, all ≥ 0 → split cleanly on zeros!
            by_cases hz0 : d 0 = 0
            · by_cases h12' : d 1 = 2
              · exact (no_210 1 2 0 h12 h01.symm h02.symm h12' (by omega) hz0).elim
              · exact (no_210 2 1 0 h12.symm h02.symm h01.symm (by omega) (by omega) hz0).elim
            · by_cases hz1 : d 1 = 0
              · by_cases h02' : d 0 = 2
                · exact (no_210 0 2 1 h02 h01 h12.symm h02' (by omega) hz1).elim
                · exact (no_210 2 0 1 h02.symm h12.symm h01 (by omega) (by omega) hz1).elim
              · by_cases hz2 : d 2 = 0
                · by_cases h01' : d 0 = 2
                  · exact (no_210 0 1 2 h01 h02 h12 h01' (by omega) hz2).elim
                  · exact (no_210 1 0 2 h01.symm h12 h02 (by omega) (by omega) hz2).elim
                · exact (no_111 (by omega) (by omega) (by omega)).elim

/-- **Theorem 4 (General Non-Circulant `3 × 3` Diagonal Pigeonhole Obstruction)**:
NO general (not even circulant or group-invariant!) symmetric commuting `3 × 3` linear
Williamson-type multiplier `WT(w) → WT(3w)` exists! -/
theorem no_sym_comm_wt_mult_three (M : Fin 4 → Fin 4 → Matrix (Fin 3) (Fin 3) ℤ) :
    ¬ IsSymCommWTMult3 M := by
  intro hm
  have hvar : ∀ k : Fin 4,
      (∃ i : Fin 3, ∑ r : Fin 4, |M r k i i| = 3 ∧ ∑ i' : Fin 3, ∑ r : Fin 4, |M r k i' i'| = 3) ∨
        5 ≤ ∑ i : Fin 3, ∑ r : Fin 4, |M r k i i| := fun k =>
    sym_comm_three_diag_dichotomy (fun r => M r k) (fun r i j => hm.tern r k i j)
      (fun r => hm.sym r k) (hm.comm k) (hm.sumSq k)
  -- Total diagonal weight across all 4 variables is ∑_k ∑_i ∑_r |M r k i i| = 3 * 4 = 12
  have htot : ∑ k : Fin 4, ∑ i : Fin 3, ∑ r : Fin 4, |M r k i i| = 12 := by
    calc ∑ k : Fin 4, ∑ i : Fin 3, ∑ r : Fin 4, |M r k i i|
        = ∑ i : Fin 3, ∑ r : Fin 4, ∑ k : Fin 4, |M r k i i| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ _i : Fin 3, ∑ _r : Fin 4, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => hm.part r i i
      _ = 12 := by norm_num
  -- Every variable has total diagonal weight ≥ 3
  have hge3 : ∀ k : Fin 4, 3 ≤ ∑ i : Fin 3, ∑ r : Fin 4, |M r k i i| := by
    intro k
    rcases hvar k with ⟨_, _, h3⟩ | h5 <;> omega
  -- Hence NO variable can have total diagonal weight ≥ 5; every k has a concentrated coordinate i_k!
  have hall3 : ∀ k : Fin 4, ∃ i : Fin 3, ∑ r : Fin 4, |M r k i i| = 3 := by
    intro k
    rcases hvar k with ⟨i, hi, _⟩ | h5
    · exact ⟨i, hi⟩
    · exfalso
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin 4 => ∑ i : Fin 3, ∑ r : Fin 4, |M r j i i|) (Finset.mem_univ k)
      have hrest : 9 ≤ ∑ j ∈ Finset.univ.erase k, ∑ i : Fin 3, ∑ r : Fin 4, |M r j i i| := by
        calc (9 : ℤ) = ∑ _j ∈ Finset.univ.erase k, (3 : ℤ) := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
          _ ≤ ∑ j ∈ Finset.univ.erase k, ∑ i : Fin 3, ∑ r : Fin 4, |M r j i i| :=
              Finset.sum_le_sum fun j _ => hge3 j
      linarith
  choose idx hidx using hall3
  -- Pigeonhole on idx : Fin 4 → Fin 3!
  have hlt : Fintype.card (Fin 3) < Fintype.card (Fin 4) := by decide
  rcases Fintype.exists_ne_map_eq_of_card_lt idx hlt with ⟨k1, k2, hne, heq⟩
  let i0 : Fin 3 := idx k1
  have hk1 : ∑ r : Fin 4, |M r k1 i0 i0| = 3 := hidx k1
  have hk2 : ∑ r : Fin 4, |M r k2 i0 i0| = 3 := by dsimp only [i0]; rw [heq]; exact hidx k2
  -- Yet ∑_k ∑_r |M r k i0 i0| = ∑_r ∑_k |M r k i0 i0| = ∑_r 1 = 4 < 6 = 3 + 3!
  have hsum4 : ∑ k : Fin 4, ∑ r : Fin 4, |M r k i0 i0| = 4 := by
    rw [Finset.sum_comm]
    have : ∀ r : Fin 4, ∑ k : Fin 4, |M r k i0 i0| = 1 := fun r => hm.part r i0 i0
    simp [this]
  have hge6 : 6 ≤ ∑ k : Fin 4, ∑ r : Fin 4, |M r k i0 i0| := by
    have hsub : ({k1, k2} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k : Fin 4 => ∑ r : Fin 4, |M r k i0 i0|) hsub
      (fun k _ _ => Finset.sum_nonneg fun r _ => abs_nonneg _)
    rw [Finset.sum_pair hne, hk1, hk2] at hle
    linarith
  linarith

end NonCirculantMult3Obstruction

/- ### Part 5: `3×`-Sharpened Odd-Quotient Free-Action Obstructions -/

section OddQuotientObstructions

private lemma sum_pafG_eq_sq {G : Type*} [AddCommGroup G] [Fintype G] (x : G → ℤ) :
    ∑ s : G, pafG x s = (∑ g : G, x g) ^ 2 := by
  simp only [pafG, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  exact Equiv.sum_comp (Equiv.addLeft g) (fun h => x g * x h)

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
variable {H : Type*} [Group H] [Fintype H] [MulAction H G]

/-- Near-Williamson `NW(G)` (`x0` arbitrary, `x1, x2, x3` symmetric, `∑ PAF = 4|G| δ₀`). -/
structure IsNWG (x0 x1 x2 x3 : G → ℤ) : Prop where
  pm0 : ∀ g, x0 g = 1 ∨ x0 g = -1
  pm1 : ∀ g, x1 g = 1 ∨ x1 g = -1
  pm2 : ∀ g, x2 g = 1 ∨ x2 g = -1
  pm3 : ∀ g, x3 g = 1 ∨ x3 g = -1
  sym1 : ∀ g, x1 (-g) = x1 g
  sym2 : ∀ g, x2 (-g) = x2 g
  sym3 : ∀ g, x3 (-g) = x3 g
  pafSum : ∀ s : G, pafG x0 s + pafG x1 s + pafG x2 s + pafG x3 s =
    if s = 0 then 4 * (Fintype.card G : ℤ) else 0

/-- **Theorem 5a (Odd-Quotient Symmetric Row-Sum Sharpening)**:
Suppose a group `H` of odd order `d` acts on an odd-order finite abelian group `G` by additive
sign-respecting permutations (`h • (-g) = -(h • g)`, `h • 0 = 0`), freely on `G \ {0}`, and
suppose the number of symmetric `⟨-1, H⟩`-orbits `m` satisfies `2 * d * m + 1 = |G|` with **`Odd m`**.
Then every symmetric `H`-invariant `y : G → {±1}` satisfies `|∑ g : G, y g| ≥ 2 * d - 1`! -/
theorem sym_row_sum_bound_of_odd_quotient
    (hGodd : Odd (Fintype.card G))
    (hHodd : Odd (Fintype.card H))
    (hneg : ∀ (h : H) (g : G), h • (-g) = -(h • g))
    (hfix0 : ∀ h : H, h • (0 : G) = 0)
    (hfree : ∀ (h : H) (g : G), g ≠ 0 → h • g = g → h = 1)
    {m : ℕ} (hm_eq : 2 * Fintype.card H * m + 1 = Fintype.card G) (hm_odd : Odd m)
    (y : G → ℤ) (hpm : ∀ g, y g = 1 ∨ y g = -1)
    (hsym : ∀ g, y (-g) = y g) (hinv : ∀ (h : H) (g : G), y (h • g) = y g) :
    (2 * (Fintype.card H : ℤ) - 1) ≤ |∑ g : G, y g| := by
  let S : Finset G := Finset.univ.erase 0
  -- Equivalence relation on G: a ~ b ↔ ∃ h : H, h • a = b ∨ h • a = -b
  let eqv : Setoid G := {
    r := fun a b => ∃ h : H, h • a = b ∨ h • a = -b
    iseqv := {
      refl := fun a => ⟨1, Or.inl (one_smul H a)⟩
      symm := fun {a b} ⟨h, hh⟩ => by
        rcases hh with rfl | h1
        · exact ⟨h⁻¹, Or.inl (inv_smul_smul h a)⟩
        · refine ⟨h⁻¹, Or.inr ?_⟩
          rw [← neg_neg b, ← h1, hneg, inv_smul_smul]
      trans := fun {a b c} ⟨h1, hh1⟩ ⟨h2, hh2⟩ => by
        rcases hh1 with rfl | h1' <;> rcases hh2 with rfl | h2'
        · exact ⟨h2 * h1, Or.inl (mul_smul h2 h1 a)⟩
        · exact ⟨h2 * h1, Or.inr (by rw [mul_smul, h2'])⟩
        · refine ⟨h2 * h1, Or.inr ?_⟩
          rw [mul_smul, h1', hneg]
        · refine ⟨h2 * h1, Or.inl ?_⟩
          rw [mul_smul, h1', hneg, h2', neg_neg]
    }
  }
  let _ : DecidableRel eqv.r := fun a b =>
    Fintype.decidableExistsFintype (p := fun h : H => h • a = b ∨ h • a = -b)
  -- No element of H can map g ≠ 0 to -g (since both |H| and |G| are odd!)
  have hno_neg : ∀ (h : H) (g : G), g ≠ 0 → h • g ≠ -g := by
    intro h g hg heq
    have h2 : (h * h) • g = g := by rw [mul_smul, heq, hneg, heq, neg_neg]
    have hsq1 : h * h = 1 := hfree (h * h) g hg h2
    have hord2 : orderOf h ∣ 2 := orderOf_dvd_of_pow_eq_one (by rw [sq]; exact hsq1)
    have hordH : orderOf h ∣ Fintype.card H := orderOf_dvd_card (x := h)
    have hcop : Nat.Coprime 2 (Fintype.card H) := Nat.coprime_two_left.mpr hHodd
    have hord1 : orderOf h = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord2 hordH)
    have hh1 : h = 1 := orderOf_eq_one_iff.mp hord1
    rw [hh1, one_smul] at heq
    have hadd0 : g + g = (0 : G) + 0 := by
      calc g + g = g + (-g) := by rw [← heq]
        _ = 0 + 0 := by simp
    exact hg (add_self_injective_of_odd' hGodd hadd0)
  -- Each fiber of Quotient.mk eqv in S has cardinality 2 * |H| and constant y-value!
  let Q : Finset (Quotient eqv) := S.image (Quotient.mk eqv)
  have hfib_card_and_sum : ∀ q ∈ Q,
      (S.filter (fun g => Quotient.mk eqv g = q)).card = 2 * Fintype.card H ∧
      ∃ v : ℤ, (v = 1 ∨ v = -1) ∧
        ∑ g ∈ S.filter (fun g => Quotient.mk eqv g = q), y g = (2 * (Fintype.card H : ℤ)) * v := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
    have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
    let posImg : Finset G := Finset.univ.image (fun h : H => h • a)
    let negImg : Finset G := Finset.univ.image (fun h : H => -(h • a))
    have hdisj : Disjoint posImg negImg := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨h1, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨h2, _, h2eq⟩
      have h3 : (h2⁻¹ * h1) • a = -a := by
        rw [mul_smul, ← h2eq, hneg, inv_smul_smul]
      exact hno_neg (h2⁻¹ * h1) a ha0 h3
    have hinj1 : Function.Injective (fun h : H => h • a) := by
      intro h1 h2 heq
      dsimp only at heq
      have h3 : (h2⁻¹ * h1) • a = a := by rw [mul_smul, heq, inv_smul_smul]
      have h4 : h2⁻¹ * h1 = 1 := hfree _ a ha0 h3
      exact (inv_mul_eq_one.mp h4).symm
    have hinj2 : Function.Injective (fun h : H => -(h • a)) :=
      neg_injective.comp hinj1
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
        · refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Quotient.sound ⟨h⁻¹, Or.inl (inv_smul_smul h a)⟩⟩
          intro h0; exact ha0 (by rw [← inv_smul_smul h a, h0, hfix0])
        · refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, Quotient.sound ⟨h⁻¹, Or.inr ?_⟩⟩
          · intro h0
            have h0' : h • a = 0 := neg_eq_zero.mp h0
            exact ha0 (by rw [← inv_smul_smul h a, h0', hfix0])
          · rw [hneg, inv_smul_smul]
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
      · rcases Finset.mem_image.mp h1 with ⟨h, _, rfl⟩
        exact hinv h a
      · rcases Finset.mem_image.mp h2 with ⟨h, _, rfl⟩
        rw [hsym, hinv h a]
    refine ⟨hcard, y a, hpm a, ?_⟩
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, hcard, nsmul_eq_mul]
    push_cast; ring
  -- Card of Q equals m!
  have hQ_card : Q.card = m := by
    have hS_card : S.card = 2 * Fintype.card H * m := by
      have h1 : S.card = Fintype.card G - 1 := by
        simp [S, Finset.card_erase_of_mem (Finset.mem_univ (0 : G))]
      omega
    have hpart := Finset.card_eq_sum_card_fiberwise (f := Quotient.mk eqv) (s := S) (t := Q)
      (fun g hg => Finset.mem_image_of_mem _ hg)
    have hsum_c : ∑ q ∈ Q, (S.filter (fun g => Quotient.mk eqv g = q)).card =
        Q.card * (2 * Fintype.card H) := by
      rw [Finset.sum_congr rfl fun q hq => (hfib_card_and_sum q hq).1, Finset.sum_const, smul_eq_mul]
    have hpos : 0 < 2 * Fintype.card H := by
      have : 0 < Fintype.card H := Fintype.card_pos
      omega
    have heq : Q.card * (2 * Fintype.card H) = m * (2 * Fintype.card H) := by
      linarith
    exact Nat.eq_of_mul_eq_mul_right hpos heq
  -- Sum over S is 2 * |H| * (∑ q ∈ Q, v_q) where ∑ q ∈ Q, v_q is ODD (since Q.card = m is odd!)
  have hS_sum : ∃ c : ℤ, Odd c ∧ ∑ g ∈ S, y g = (2 * (Fintype.card H : ℤ)) * c := by
    let f_val : Quotient eqv → ℤ := fun q =>
      if hq : q ∈ Q then (hfib_card_and_sum q hq).2.choose else 0
    have hf_pm : ∀ q ∈ Q, f_val q = 1 ∨ f_val q = -1 := fun q hq => by
      simp only [f_val, hq, ↓reduceDIte]
      exact (hfib_card_and_sum q hq).2.choose_spec.1
    have hsum_fib : ∑ g ∈ S, y g = (2 * (Fintype.card H : ℤ)) * ∑ q ∈ Q, f_val q := by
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
  have hsplit : ∑ g : G, y g = y 0 + ∑ g ∈ S, y g := by
    exact (Finset.add_sum_erase Finset.univ y (Finset.mem_univ (0 : G))).symm
  rw [hsplit, hS_eq]
  have hd_pos : 1 ≤ (Fintype.card H : ℤ) := by
    have : 0 < Fintype.card H := Fintype.card_pos; omega
  rcases hpm 0 with h0 | h0 <;> rw [h0]
  · by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [abs_of_nonpos (by nlinarith)]; nlinarith
  · by_cases ht : 0 ≤ t
    · rw [abs_of_nonneg (by nlinarith)]; nlinarith
    · rw [abs_of_nonpos (by nlinarith)]; nlinarith

/-- **Theorem 5b (`3×`-Sharpened Odd-Quotient `NW(G)` Obstruction)**:
Whenever an odd-order group `H` (`|H| = d`) acts on odd-order abelian `G` fixing `0` and freely
on `G \ {0}` with **odd** symmetric quotient `m = (|G| - 1) / (2d)`, if `3*(2d - 1)^2 + 1 > 4|G|`,
then NO `H`-invariant Near-Williamson quadruple `NW(G)` exists! -/
theorem no_invariant_nw_of_odd_quotient_bound
    (hGodd : Odd (Fintype.card G)) (hHodd : Odd (Fintype.card H))
    (hneg : ∀ (h : H) (g : G), h • (-g) = -(h • g))
    (hfix0 : ∀ h : H, h • (0 : G) = 0)
    (hfree : ∀ (h : H) (g : G), g ≠ 0 → h • g = g → h = 1)
    {m : ℕ} (hm_eq : 2 * Fintype.card H * m + 1 = Fintype.card G) (hm_odd : Odd m)
    (hbound : 4 * (Fintype.card G : ℤ) < 3 * (2 * (Fintype.card H : ℤ) - 1) ^ 2 + 1)
    (x0 x1 x2 x3 : G → ℤ)
    (hinv1 : ∀ (h : H) (g : G), x1 (h • g) = x1 g)
    (hinv2 : ∀ (h : H) (g : G), x2 (h • g) = x2 g)
    (hinv3 : ∀ (h : H) (g : G), x3 (h • g) = x3 g) :
    ¬ IsNWG x0 x1 x2 x3 := by
  intro hnw
  have hsum4sq : (∑ g : G, x0 g) ^ 2 + (∑ g : G, x1 g) ^ 2 +
      (∑ g : G, x2 g) ^ 2 + (∑ g : G, x3 g) ^ 2 = 4 * (Fintype.card G : ℤ) := by
    rw [← sum_pafG_eq_sq, ← sum_pafG_eq_sq, ← sum_pafG_eq_sq, ← sum_pafG_eq_sq,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hcongr := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) => hnw.pafSum s
    rw [hcongr, Finset.sum_ite_eq' Finset.univ (0 : G), if_pos (Finset.mem_univ 0)]
  -- x0 has odd sum (since |G| is odd and x0(g) = ±1), so (∑ x0)^2 ≥ 1!
  have hx0_odd : (∑ g : G, x0 g) ≠ 0 := by
    have hdvd2 : 2 ∣ (∑ g : G, x0 g) - (Fintype.card G : ℤ) := by
      have h1 : (Fintype.card G : ℤ) = ∑ _g : G, (1 : ℤ) := by simp
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun g _ => ?_
      rcases hnw.pm0 g with h | h <;> simp [h]
    rcases hdvd2 with ⟨t, ht⟩
    rcases hGodd with ⟨u, hu⟩
    omega
  have hs0 : 1 ≤ (∑ g : G, x0 g) ^ 2 := by
    have hcase : ∑ g : G, x0 g ≤ -1 ∨ 1 ≤ ∑ g : G, x0 g := by omega
    rcases hcase with h | h <;> nlinarith
  have hd_nn : 0 ≤ 2 * (Fintype.card H : ℤ) - 1 := by
    have : 0 < Fintype.card H := Fintype.card_pos; omega
  have hb1 := sym_row_sum_bound_of_odd_quotient hGodd hHodd hneg hfix0 hfree hm_eq hm_odd
    x1 hnw.pm1 hnw.sym1 hinv1
  have hb2 := sym_row_sum_bound_of_odd_quotient hGodd hHodd hneg hfix0 hfree hm_eq hm_odd
    x2 hnw.pm2 hnw.sym2 hinv2
  have hb3 := sym_row_sum_bound_of_odd_quotient hGodd hHodd hneg hfix0 hfree hm_eq hm_odd
    x3 hnw.pm3 hnw.sym3 hinv3
  have hs1 : (2 * (Fintype.card H : ℤ) - 1) ^ 2 ≤ (∑ g : G, x1 g) ^ 2 := by
    rw [← sq_abs (∑ g : G, x1 g)]; nlinarith
  have hs2 : (2 * (Fintype.card H : ℤ) - 1) ^ 2 ≤ (∑ g : G, x2 g) ^ 2 := by
    rw [← sq_abs (∑ g : G, x2 g)]; nlinarith
  have hs3 : (2 * (Fintype.card H : ℤ) - 1) ^ 2 ≤ (∑ g : G, x3 g) ^ 2 := by
    rw [← sq_abs (∑ g : G, x3 g)]; nlinarith
  linarith

/-- **Theorem 5c (Odd-Quotient `APropus(G)` Obstruction)**:
Under the same odd-quotient free action hypotheses, if `2*(2d - 1)^2 + 2 > 4|G|`,
then NO `H`-invariant Abelian Asymmetric Propus triple `APropus(G)` exists! -/
theorem no_invariant_apropus_of_odd_quotient_bound
    (hGodd : Odd (Fintype.card G)) (hHodd : Odd (Fintype.card H))
    (hneg : ∀ (h : H) (g : G), h • (-g) = -(h • g))
    (hfix0 : ∀ h : H, h • (0 : G) = 0)
    (hfree : ∀ (h : H) (g : G), g ≠ 0 → h • g = g → h = 1)
    {m : ℕ} (hm_eq : 2 * Fintype.card H * m + 1 = Fintype.card G) (hm_odd : Odd m)
    (hbound : 4 * (Fintype.card G : ℤ) < 2 * (2 * (Fintype.card H : ℤ) - 1) ^ 2 + 2)
    (a b c : G → ℤ)
    (hinva : ∀ (h : H) (g : G), a (h • g) = a g)
    (hinvb : ∀ (h : H) (g : G), b (h • g) = b g) :
    ¬ IsAbelianAsymPropus a b c := by
  intro hap
  have hsum4sq : (∑ g : G, a g) ^ 2 + (∑ g : G, b g) ^ 2 +
      2 * (∑ g : G, c g) ^ 2 = 4 * (Fintype.card G : ℤ) := by
    rw [← sum_pafG_eq_sq, ← sum_pafG_eq_sq, ← sum_pafG_eq_sq,
      ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hcongr := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) => hap.pafSum s
    rw [hcongr, Finset.sum_ite_eq' Finset.univ (0 : G), if_pos (Finset.mem_univ 0)]
  have hc_odd : (∑ g : G, c g) ≠ 0 := by
    have hdvd2 : 2 ∣ (∑ g : G, c g) - (Fintype.card G : ℤ) := by
      have h1 : (Fintype.card G : ℤ) = ∑ _g : G, (1 : ℤ) := by simp
      rw [h1, ← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun g _ => ?_
      rcases hap.pmC g with h | h <;> simp [h]
    rcases hdvd2 with ⟨t, ht⟩
    rcases hGodd with ⟨u, hu⟩
    omega
  have hsc : 1 ≤ (∑ g : G, c g) ^ 2 := by
    have hcase : ∑ g : G, c g ≤ -1 ∨ 1 ≤ ∑ g : G, c g := by omega
    rcases hcase with h | h <;> nlinarith
  have hd_nn : 0 ≤ 2 * (Fintype.card H : ℤ) - 1 := by
    have : 0 < Fintype.card H := Fintype.card_pos; omega
  have hba := sym_row_sum_bound_of_odd_quotient hGodd hHodd hneg hfix0 hfree hm_eq hm_odd
    a hap.pmA hap.symA hinva
  have hbb := sym_row_sum_bound_of_odd_quotient hGodd hHodd hneg hfix0 hfree hm_eq hm_odd
    b hap.pmB hap.symB hinvb
  have hsa : (2 * (Fintype.card H : ℤ) - 1) ^ 2 ≤ (∑ g : G, a g) ^ 2 := by
    rw [← sq_abs (∑ g : G, a g)]; nlinarith
  have hsb : (2 * (Fintype.card H : ℤ) - 1) ^ 2 ≤ (∑ g : G, b g) ^ 2 := by
    rw [← sq_abs (∑ g : G, b g)]; nlinarith
  linarith

end OddQuotientObstructions

end NeonHad
