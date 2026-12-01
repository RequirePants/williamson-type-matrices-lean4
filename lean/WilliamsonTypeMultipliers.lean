import FormalConjectures.Wikipedia.Hadamard

/-!
# Linear-Algebraic Composition & Obstruction Theory for Williamson-Type Multipliers `WT(w) → WT(m·w)`

Independent Neon lane (`N:\Lean\hadamard\neon\`), advancing the general structural theory of
`H2` (`WT(w)`) in `Hadamard.HadamardConjecture.R4`.

This module establishes BOTH sides of the linear-algebraic multiplication frontier for
Williamson-type matrices (zero `sorry`, zero `native_decide`, standard axioms only):

## Part I — Positive General Composition Theorems
1. `NeonHad.wt_double_of_sym_comm_wt`:
   **Turyn Doubling `WT(w) → WT(2w)`**: Any symmetric commuting `WT(w)` yields symmetric commuting
   `WT(2w)` (hence `WT(2^k * w)` for all `k`).
2. `NeonHad.bh4_of_sym_comm_wt`:
   **Universal Quaternary Hadamard Lift `WT(w) → BH(4, 2w)`**: Generalizes the circulant
   Near-Williamson quaternary construction to ANY symmetric commuting `WT(w)` (implemented
   over exact Gaussian integers `ℤ × ℤ`).
3. `NeonHad.bh4_kronecker`, `NeonHad.hadamard_of_bh4`, & `NeonHad.hadamard_eight_mul_of_wt`:
   Kronecker product `BH(4, m) × BH(4, n) → BH(4, m*n)`, Turyn's real lift `BH(4, m) → H(2m)`,
   and the general product theorem **`WT(u) × WT(v) → H(8*u*v)`** (saving a factor of 2 over
   Sylvester doubling `H(16*u*v)`).

## Part II — Universal Obstruction Theorems for Odd Multipliers `WT(w) → WT(m·w)`
4. `NeonHad.hadamard_order_dvd_four`:
   **Hadamard's Classical Divisibility Theorem**: Any real Hadamard matrix of order `n > 2`
   satisfies `4 ∣ n`.
5. `NeonHad.no_two_var_wt_mult_of_odd`:
   **Universal 2-Variable Multiplier Impossibility**: For EVERY odd `m > 1`, NO amicable
   2-variable linear multiplier `(M₀(a,b), M₁(a,b))` of order `m` exists (sharp contrast to `m = 2`).
6. `NeonHad.paf_sym_mod_two`, `NeonHad.sym_abelian_wt_mult_even_nonzero`, &
   `NeonHad.sym_abelian_wt_mult_mod_four_eq_one`:
   **Universal Mod-4 Obstruction for Symmetric Abelian `WT(w) → WT(m·w)` Multipliers**:
   For ANY finite abelian group `G` of odd order `m`, any symmetric `G`-developed 4-variable
   linear multiplier forces even non-origin multiplicities `2 ∣ ∑_r |x_{r,k}(g)|` (`g ≠ 0`),
   exact origin bijection of variables, and **`m % 4 = 1`** — ruling out ALL `m ≡ 3 (mod 4)`
   across every finite abelian group!
7. `NeonHad.no_sym_abelian_wt_mult_five`:
   **Exact Impossibility at `m = 5`**: Proves that even at `m = 5 ≡ 1 (mod 4)`, row-sum
   orthogonality `Qᵀ Q = 5 I₄` and symmetric weight congruences `wt(x_{r,k}) ≡ q_{r,k} (mod 4)`
   force collapse of variable `0` to `{0, a, -a}` / `{a, -a}`, yielding `∑_r paf(x_{r,0})(2a) = 2 ≠ 0`!
-/

set_option linter.style.moduleDocstring false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

open Finset Matrix

namespace NeonHad

/-! ### Core Definitions: Symmetric Commuting `WT(w)`, Integer Hadamard, and `BH(4, n)` -/

/-- A symmetric pairwise-commuting Williamson-type quadruple of order `w`. -/
structure IsSymCommWT {w : ℕ} (A B C D : Matrix (Fin w) (Fin w) ℤ) : Prop where
  pmA : ∀ i j, A i j = 1 ∨ A i j = -1
  pmB : ∀ i j, B i j = 1 ∨ B i j = -1
  pmC : ∀ i j, C i j = 1 ∨ C i j = -1
  pmD : ∀ i j, D i j = 1 ∨ D i j = -1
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

/-- An integer Hadamard matrix of order `n`. -/
def IsIntHadamard {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

private lemma abs_eq_rpow_half {n : ℕ} {x : ℝ} (h : x ^ 2 = (n : ℝ) ^ n) :
    |x| = (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hy : 0 ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h2 : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (n : ℝ) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n := by push_cast; ring
    rw [this, Real.rpow_natCast]
  rw [← abs_of_nonneg hy]
  exact (sq_eq_sq_iff_abs_eq_abs _ _).mp (h.trans h2.symm)

lemma isHadamard_of_int {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (h : IsIntHadamard H) :
    Hadamard.IsHadamard (H.map (Int.cast : ℤ → ℝ)) := by
  let R : Matrix (Fin n) (Fin n) ℝ := H.map (Int.cast : ℤ → ℝ)
  refine ⟨fun i j => ?_, ?_⟩
  · rcases h.1 i j with h1 | h1 <;> simp [R, h1]
  · have hRmul : R * Rᵀ = (n : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      have hij := congrFun (congrFun h.2 i) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] at hij ⊢
      have hcast : ((∑ k : Fin n, H i k * H j k : ℤ) : ℝ) =
          (((n : ℤ) * if i = j then (1 : ℤ) else 0 : ℤ) : ℝ) := congrArg Int.cast hij
      push_cast at hcast
      simpa [R] using hcast
    apply abs_eq_rpow_half
    have hd := congrArg Matrix.det hRmul
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    rw [sq]
    exact hd

/-- Gaussian integer entry `(re, im) ∈ ℤ × ℤ` representing `re + i * im`. -/
abbrev GInt := ℤ × ℤ

def isFourthRoot (x : GInt) : Prop :=
  x = (1, 0) ∨ x = (-1, 0) ∨ x = (0, 1) ∨ x = (0, -1)

/-- A quaternary (Butson) Hadamard matrix `BH(4, n)` represented by real and imaginary parts
`(R, I)` over `ℤ`: every entry `(R i j, I i j) ∈ {±1, ±i}` and `(R + i I)(Rᵀ - i Iᵀ) = n • 1`. -/
structure IsBH4 {n : ℕ} (R I : Matrix (Fin n) (Fin n) ℤ) : Prop where
  entries : ∀ i j, isFourthRoot (R i j, I i j)
  orthRe : R * Rᵀ + I * Iᵀ = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
  orthIm : I * Rᵀ - R * Iᵀ = 0

/-! ### Part I: Positive General Composition Theorems -/

section PositiveCompositions

/-- Helper: `2 × 2` block matrix indexed by `Fin (2 * w)`. -/
private def block2 {w : ℕ} (M00 M01 M10 M11 : Matrix (Fin w) (Fin w) ℤ) :
    Matrix (Fin (2 * w)) (Fin (2 * w)) ℤ :=
  fun i j =>
    if hi : i.val < w then
      if hj : j.val < w then M00 ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else M01 ⟨i.val, hi⟩ ⟨j.val - w, by omega⟩
    else
      if hj : j.val < w then M10 ⟨i.val - w, by omega⟩ ⟨j.val, hj⟩
      else M11 ⟨i.val - w, by omega⟩ ⟨j.val - w, by omega⟩

private lemma sum_fin_two_mul {w : ℕ} (f : Fin (2 * w) → ℤ) :
    ∑ k : Fin (2 * w), f k =
      (∑ k : Fin w, f ⟨k.val, by omega⟩) + (∑ k : Fin w, f ⟨k.val + w, by omega⟩) := by
  let e : Fin w ⊕ Fin w ≃ Fin (2 * w) :=
    { toFun := fun s => match s with
        | Sum.inl a => ⟨a.val, by omega⟩
        | Sum.inr b => ⟨b.val + w, by omega⟩
      invFun := fun k =>
        if hk : k.val < w then Sum.inl ⟨k.val, hk⟩ else Sum.inr ⟨k.val - w, by omega⟩
      left_inv := fun s => by
        cases s with
        | inl a => simp [a.isLt]
        | inr b =>
          have h : ¬ (b.val + w < w) := by omega
          simp [h]
      right_inv := fun k => by
        by_cases hk : k.val < w
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          ext; dsimp; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  rfl

private lemma block2_mul {w : ℕ}
    (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin w) (Fin w) ℤ) :
    block2 A00 A01 A10 A11 * block2 B00 B01 B10 B11 =
      block2 (A00 * B00 + A01 * B10) (A00 * B01 + A01 * B11)
             (A10 * B00 + A11 * B10) (A10 * B01 + A11 * B11) := by
  ext i j
  simp only [Matrix.mul_apply, sum_fin_two_mul, block2]
  by_cases hi : i.val < w <;> by_cases hj : j.val < w
  · simp only [hi, hj, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_; simp [k.isLt]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ¬ (k.val + w < w) := by omega
      simp [hk]
  · simp only [hi, hj, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_; simp [k.isLt]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ¬ (k.val + w < w) := by omega
      simp [hk]
  · simp only [hi, hj, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_; simp [k.isLt]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ¬ (k.val + w < w) := by omega
      simp [hk]
  · simp only [hi, hj, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_; simp [k.isLt]
    · refine Finset.sum_congr rfl fun k _ => ?_
      have hk : ¬ (k.val + w < w) := by omega
      simp [hk]

private lemma block2_transpose {w : ℕ} (M00 M01 M10 M11 : Matrix (Fin w) (Fin w) ℤ) :
    (block2 M00 M01 M10 M11)ᵀ = block2 M00ᵀ M10ᵀ M01ᵀ M11ᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, block2]
  by_cases hi : i.val < w <;> by_cases hj : j.val < w <;> simp [hi, hj]

private lemma block2_add {w : ℕ} (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin w) (Fin w) ℤ) :
    block2 A00 A01 A10 A11 + block2 B00 B01 B10 B11 =
      block2 (A00 + B00) (A01 + B01) (A10 + B10) (A11 + B11) := by
  ext i j
  simp only [Matrix.add_apply, block2]
  by_cases hi : i.val < w <;> by_cases hj : j.val < w <;> simp [hi, hj]

private lemma block2_sub {w : ℕ} (A00 A01 A10 A11 B00 B01 B10 B11 : Matrix (Fin w) (Fin w) ℤ) :
    block2 A00 A01 A10 A11 - block2 B00 B01 B10 B11 =
      block2 (A00 - B00) (A01 - B01) (A10 - B10) (A11 - B11) := by
  ext i j
  simp only [Matrix.sub_apply, block2]
  by_cases hi : i.val < w <;> by_cases hj : j.val < w <;> simp [hi, hj]

private lemma block2_smul_one {w : ℕ} (c : ℤ) :
    block2 (c • (1 : Matrix (Fin w) (Fin w) ℤ)) 0 0 (c • (1 : Matrix (Fin w) (Fin w) ℤ)) =
      c • (1 : Matrix (Fin (2 * w)) (Fin (2 * w)) ℤ) := by
  ext i j
  simp only [block2, Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]
  by_cases hi : i.val < w <;> by_cases hj : j.val < w
  · simp only [hi, hj, ↓reduceDIte]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.val, hi⟩ : Fin w) ≠ ⟨j.val, hj⟩ := by
        intro h; apply hij; ext; exact congrArg (Fin.val : Fin w → ℕ) h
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
    · have hne : (⟨i.val - w, by omega⟩ : Fin w) ≠ ⟨j.val - w, by omega⟩ := by
        intro h; apply hij; ext; have := congrArg Fin.val h; dsimp at this; omega
      simp [hij, hne]

private lemma block2_zero {w : ℕ} :
    block2 (0 : Matrix (Fin w) (Fin w) ℤ) 0 0 0 = (0 : Matrix (Fin (2 * w)) (Fin (2 * w)) ℤ) := by
  ext i j; simp only [block2, Matrix.zero_apply]; split_ifs <;> rfl

/-- **Turyn Doubling `WT(w) → WT(2w)`**:
Any symmetric commuting `WT(w)` quadruple `(A, B, C, D)` yields a symmetric commuting
`WT(2w)` quadruple via `M₀ = [[A, B], [B, A]]`, `M₁ = [[A, -B], [-B, A]]`,
`M₂ = [[C, D], [D, C]]`, `M₃ = [[C, -D], [-D, C]]`. -/
theorem wt_double_of_sym_comm_wt {w : ℕ} {A B C D : Matrix (Fin w) (Fin w) ℤ}
    (h : IsSymCommWT A B C D) :
    IsSymCommWT (block2 A B B A) (block2 A (-B) (-B) A)
                (block2 C D D C) (block2 C (-D) (-D) C) := by
  have hpm : ∀ (X Y : Matrix (Fin w) (Fin w) ℤ),
      (∀ i j, X i j = 1 ∨ X i j = -1) → (∀ i j, Y i j = 1 ∨ Y i j = -1) →
      ∀ i j, block2 X Y Y X i j = 1 ∨ block2 X Y Y X i j = -1 := by
    intro X Y hX hY i j
    simp only [block2]
    split_ifs <;> [exact hX _ _; exact hY _ _; exact hY _ _; exact hX _ _]
  have hpm_neg : ∀ (X : Matrix (Fin w) (Fin w) ℤ),
      (∀ i j, X i j = 1 ∨ X i j = -1) → ∀ i j, (-X) i j = 1 ∨ (-X) i j = -1 := by
    intro X hX i j
    simp only [Matrix.neg_apply]
    rcases hX i j with h1 | h1 <;> [right; left] <;> omega
  refine
    { pmA := hpm A B h.pmA h.pmB
      pmB := hpm A (-B) h.pmA (hpm_neg B h.pmB)
      pmC := hpm C D h.pmC h.pmD
      pmD := hpm C (-D) h.pmC (hpm_neg D h.pmD)
      symA := by rw [block2_transpose, h.symA, h.symB]
      symB := by rw [block2_transpose, h.symA, Matrix.transpose_neg, h.symB]
      symC := by rw [block2_transpose, h.symC, h.symD]
      symD := by rw [block2_transpose, h.symC, Matrix.transpose_neg, h.symD]
      commAB := by
        rw [block2_mul, block2_mul]
        congr 1 <;> simp [Matrix.mul_neg, Matrix.neg_mul, h.commAB, add_comm]
      commAC := by
        rw [block2_mul, block2_mul]
        congr 1 <;> simp [h.commAC, h.commAD, h.commBC, h.commBD, add_comm]
      commAD := by
        rw [block2_mul, block2_mul]
        congr 1 <;> simp [Matrix.mul_neg, Matrix.neg_mul, h.commAC, h.commAD, h.commBC, h.commBD, add_comm]
      commBC := by
        rw [block2_mul, block2_mul]
        congr 1 <;> simp [Matrix.mul_neg, Matrix.neg_mul, h.commAC, h.commAD, h.commBC, h.commBD, add_comm]
      commBD := by
        rw [block2_mul, block2_mul]
        congr 1 <;> simp [Matrix.mul_neg, Matrix.neg_mul, h.commAC, h.commAD, h.commBC, h.commBD, add_comm]
      commCD := by
        rw [block2_mul, block2_mul]
        congr 1 <;> simp [Matrix.mul_neg, Matrix.neg_mul, h.commCD, add_comm]
      sumSq := ?_ }
  rw [block2_mul, block2_mul, block2_mul, block2_mul, block2_add, block2_add, block2_add]
  have hdiag1 :
      (A * A + B * B) + (A * A + (-B) * (-B)) + (C * C + D * D) + (C * C + (-D) * (-D)) =
      (4 * ((2 * w : ℕ) : ℤ)) • (1 : Matrix (Fin w) (Fin w) ℤ) := by
    have h2 : (A * A + B * B) + (A * A + (-B) * (-B)) + (C * C + D * D) + (C * C + (-D) * (-D)) =
        (2 : ℤ) • (A * A + B * B + C * C + D * D) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, smul_eq_mul]; ring
    rw [h2, h.sumSq, smul_smul]; congr 1; push_cast; ring
  have hdiag2 :
      (B * B + A * A) + ((-B) * (-B) + A * A) + (D * D + C * C) + ((-D) * (-D) + C * C) =
      (4 * ((2 * w : ℕ) : ℤ)) • (1 : Matrix (Fin w) (Fin w) ℤ) := by
    have h2 : (B * B + A * A) + ((-B) * (-B) + A * A) + (D * D + C * C) + ((-D) * (-D) + C * C) =
        (2 : ℤ) • (A * A + B * B + C * C + D * D) := by
      ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_mul, Matrix.mul_neg,
        neg_neg, smul_eq_mul]; ring
    rw [h2, h.sumSq, smul_smul]; congr 1; push_cast; ring
  have hoff1 :
      (A * B + B * A) + (A * (-B) + (-B) * A) + (C * D + D * C) + (C * (-D) + (-D) * C) = 0 := by
    ext i j; simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply,
      Matrix.zero_apply]; ring
  have hoff2 :
      (B * A + A * B) + ((-B) * A + A * (-B)) + (D * C + C * D) + ((-D) * C + C * (-D)) = 0 := by
    ext i j; simp only [Matrix.add_apply, Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply,
      Matrix.zero_apply]; ring
  rw [hdiag1, hdiag2, hoff1, hoff2, block2_smul_one]

/-- Exact integer half-sum `(X + Y) / 2` and half-difference `(X - Y) / 2` of two `±1` matrices. -/
private def halfAdd {w : ℕ} (X Y : Matrix (Fin w) (Fin w) ℤ) : Matrix (Fin w) (Fin w) ℤ :=
  fun i j => (X i j + Y i j) / 2

private def halfSub {w : ℕ} (X Y : Matrix (Fin w) (Fin w) ℤ) : Matrix (Fin w) (Fin w) ℤ :=
  fun i j => (X i j - Y i j) / 2

private lemma two_smul_halfAdd {w : ℕ} {X Y : Matrix (Fin w) (Fin w) ℤ}
    (hX : ∀ i j, X i j = 1 ∨ X i j = -1) (hY : ∀ i j, Y i j = 1 ∨ Y i j = -1) :
    (2 : ℤ) • halfAdd X Y = X + Y := by
  ext i j
  simp only [Matrix.smul_apply, halfAdd, Matrix.add_apply, smul_eq_mul]
  rcases hX i j with h1 | h1 <;> rcases hY i j with h2 | h2 <;> simp [h1, h2]

private lemma two_smul_halfSub {w : ℕ} {X Y : Matrix (Fin w) (Fin w) ℤ}
    (hX : ∀ i j, X i j = 1 ∨ X i j = -1) (hY : ∀ i j, Y i j = 1 ∨ Y i j = -1) :
    (2 : ℤ) • halfSub X Y = X - Y := by
  ext i j
  simp only [Matrix.smul_apply, halfSub, Matrix.sub_apply, smul_eq_mul]
  rcases hX i j with h1 | h1 <;> rcases hY i j with h2 | h2 <;> simp [h1, h2]

private lemma half_fourthRoot {w : ℕ} {X Y : Matrix (Fin w) (Fin w) ℤ}
    (hX : ∀ i j, X i j = 1 ∨ X i j = -1) (hY : ∀ i j, Y i j = 1 ∨ Y i j = -1) :
    ∀ i j, isFourthRoot (halfAdd X Y i j, halfSub X Y i j) := by
  intro i j
  simp only [halfAdd, halfSub, isFourthRoot]
  rcases hX i j with h1 | h1 <;> rcases hY i j with h2 | h2 <;> simp [h1, h2]

/-- **Universal Quaternary Hadamard Lift `WT(w) → BH(4, 2w)`**:
Every symmetric commuting `WT(w)` quadruple `(A, B, C, D)` produces a quaternary Hadamard matrix
`BH(4, 2w)` via `X = (A+B)/2 + i(A-B)/2`, `Y = (C+D)/2 + i(C-D)/2`, and `H = [[X, Y], [-Y*, X*]]`! -/
theorem bh4_of_sym_comm_wt {w : ℕ} {A B C D : Matrix (Fin w) (Fin w) ℤ}
    (h : IsSymCommWT A B C D) :
    ∃ (R I : Matrix (Fin (2 * w)) (Fin (2 * w)) ℤ), IsBH4 R I := by
  let Xr := halfAdd A B
  let Xi := halfSub A B
  let Yr := halfAdd C D
  let Yi := halfSub C D
  have hXr2 : (2 : ℤ) • Xr = A + B := two_smul_halfAdd h.pmA h.pmB
  have hXi2 : (2 : ℤ) • Xi = A - B := two_smul_halfSub h.pmA h.pmB
  have hYr2 : (2 : ℤ) • Yr = C + D := two_smul_halfAdd h.pmC h.pmD
  have hYi2 : (2 : ℤ) • Yi = C - D := two_smul_halfSub h.pmC h.pmD
  have cancel4 : ∀ (M N : Matrix (Fin w) (Fin w) ℤ), (4 : ℤ) • M = (4 : ℤ) • N → M = N := by
    intro M N hMN; ext i j
    have hij := congrArg (fun K => K i j) hMN
    simp only [Matrix.smul_apply, smul_eq_mul] at hij
    omega
  have four_smul_eq : ∀ (M : Matrix (Fin w) (Fin w) ℤ),
      (4 : ℤ) • M = (2 : ℤ) • ((2 : ℤ) • M) := fun M => by rw [smul_smul]; norm_num
  have symXr : Xrᵀ = Xr := by
    apply cancel4; rw [← Matrix.transpose_smul, four_smul_eq, hXr2,
      Matrix.transpose_smul, Matrix.transpose_add, h.symA, h.symB]
  have symXi : Xiᵀ = Xi := by
    apply cancel4; rw [← Matrix.transpose_smul, four_smul_eq, hXi2,
      Matrix.transpose_smul, Matrix.transpose_sub, h.symA, h.symB]
  have symYr : Yrᵀ = Yr := by
    apply cancel4; rw [← Matrix.transpose_smul, four_smul_eq, hYr2,
      Matrix.transpose_smul, Matrix.transpose_add, h.symC, h.symD]
  have symYi : Yiᵀ = Yi := by
    apply cancel4; rw [← Matrix.transpose_smul, four_smul_eq, hYi2,
      Matrix.transpose_smul, Matrix.transpose_sub, h.symC, h.symD]
  have mul_scale : ∀ (P Q : Matrix (Fin w) (Fin w) ℤ),
      (4 : ℤ) • (P * Q) = ((2 : ℤ) • P) * ((2 : ℤ) • Q) := by
    intro P Q; rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
  have comm_Xr_Xi : Xr * Xi = Xi * Xr := by
    apply cancel4; rw [mul_scale, mul_scale, hXr2, hXi2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, h.commAB]; abel
  have comm_Yr_Yi : Yr * Yi = Yi * Yr := by
    apply cancel4; rw [mul_scale, mul_scale, hYr2, hYi2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, h.commCD]; abel
  have comm_Xr_Yr : Xr * Yr = Yr * Xr := by
    apply cancel4; rw [mul_scale, mul_scale, hXr2, hYr2]
    simp only [Matrix.add_mul, Matrix.mul_add, h.commAC, h.commAD, h.commBC, h.commBD]; abel
  have comm_Xr_Yi : Xr * Yi = Yi * Xr := by
    apply cancel4; rw [mul_scale, mul_scale, hXr2, hYi2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      h.commAC, h.commAD, h.commBC, h.commBD]; abel
  have comm_Xi_Yr : Xi * Yr = Yr * Xi := by
    apply cancel4; rw [mul_scale, mul_scale, hXi2, hYr2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      h.commAC, h.commAD, h.commBC, h.commBD]; abel
  have comm_Xi_Yi : Xi * Yi = Yi * Xi := by
    apply cancel4; rw [mul_scale, mul_scale, hXi2, hYi2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      h.commAC, h.commAD, h.commBC, h.commBD]; abel
  have hnorm : Xr * Xr + Xi * Xi + Yr * Yr + Yi * Yi =
      ((2 * w : ℕ) : ℤ) • (1 : Matrix (Fin w) (Fin w) ℤ) := by
    apply cancel4
    rw [smul_add, smul_add, smul_add, mul_scale, mul_scale, mul_scale, mul_scale,
      hXr2, hXi2, hYr2, hYi2]
    have h4eq : (A + B) * (A + B) + (A - B) * (A - B) + (C + D) * (C + D) + (C - D) * (C - D) =
        (2 : ℤ) • (A * A + B * B + C * C + D * D) := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, smul_add]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    rw [h4eq, h.sumSq, smul_smul, smul_smul]
    congr 1; push_cast; ring
  refine ⟨block2 Xr Yr (-Yr) Xr, block2 Xi Yi Yi (-Xi), ?_⟩
  refine { entries := ?_, orthRe := ?_, orthIm := ?_ }
  · intro i j
    simp only [block2]
    by_cases hi : i.val < w <;> by_cases hj : j.val < w
    · simp only [hi, hj, ↓reduceDIte]
      exact half_fourthRoot h.pmA h.pmB _ _
    · simp only [hi, hj, ↓reduceDIte]
      exact half_fourthRoot h.pmC h.pmD _ _
    · simp only [hi, hj, ↓reduceDIte, Matrix.neg_apply]
      have hy := half_fourthRoot h.pmC h.pmD ⟨i.val - w, by omega⟩ ⟨j.val, hj⟩
      rcases hy with h1 | h1 | h1 | h1 <;> rcases Prod.mk.inj h1 with ⟨hr, hi'⟩ <;>
        simp [isFourthRoot, Yr, Yi, hr, hi']
    · simp only [hi, hj, ↓reduceDIte, Matrix.neg_apply]
      have hx := half_fourthRoot h.pmA h.pmB ⟨i.val - w, by omega⟩ ⟨j.val - w, by omega⟩
      rcases hx with h1 | h1 | h1 | h1 <;> rcases Prod.mk.inj h1 with ⟨hr, hi'⟩ <;>
        simp [isFourthRoot, Xr, Xi, hr, hi']
  · rw [block2_transpose, block2_transpose, block2_mul, block2_mul, block2_add]
    simp only [Matrix.transpose_neg, symXr, symXi, symYr, symYi]
    have h00 : (Xr * Xr + Yr * Yr) + (Xi * Xi + Yi * Yi) =
        ((2 * w : ℕ) : ℤ) • (1 : Matrix (Fin w) (Fin w) ℤ) := by
      rw [← hnorm]; abel
    have h11 : ((-Yr) * (-Yr) + Xr * Xr) + (Yi * Yi + (-Xi) * (-Xi)) =
        ((2 * w : ℕ) : ℤ) • (1 : Matrix (Fin w) (Fin w) ℤ) := by
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      rw [← hnorm]; abel
    have h01 : (Xr * (-Yr) + Yr * Xr) + (Xi * Yi + Yi * (-Xi)) = 0 := by
      simp only [Matrix.mul_neg, comm_Xr_Yr, comm_Xi_Yi]; abel
    have h10 : ((-Yr) * Xr + Xr * Yr) + (Yi * Xi + (-Xi) * Yi) = 0 := by
      simp only [Matrix.neg_mul, comm_Xr_Yr, comm_Xi_Yi]; abel
    rw [h00, h01, h10, h11, block2_smul_one]
  · rw [block2_transpose, block2_transpose, block2_mul, block2_mul, block2_sub]
    simp only [Matrix.transpose_neg, symXr, symXi, symYr, symYi]
    have h00 : (Xi * Xr + Yi * Yr) - (Xr * Xi + Yr * Yi) = 0 := by
      rw [comm_Xr_Xi, comm_Yr_Yi, sub_self]
    have h11 : (Yi * (-Yr) + (-Xi) * Xr) - ((-Yr) * Yi + Xr * (-Xi)) = 0 := by
      simp only [Matrix.mul_neg, Matrix.neg_mul, comm_Xr_Xi, comm_Yr_Yi]; abel
    have h01 : (Xi * (-Yr) + Yi * Xr) - (Xr * Yi + Yr * (-Xi)) = 0 := by
      simp only [Matrix.mul_neg, comm_Xi_Yr, comm_Xr_Yi]; abel
    have h10 : (Yi * Xr + (-Xi) * Yr) - ((-Yr) * Xi + Xr * Yi) = 0 := by
      simp only [Matrix.neg_mul, comm_Xi_Yr, comm_Xr_Yi]; abel
    rw [h00, h01, h10, h11, block2_zero]

/-- **Turyn's Real Lift `BH(4, n) → H(2n)`**:
Every quaternary Hadamard matrix `BH(4, n)` yields a real Hadamard matrix of order `2n` via
`H = [[R + I, R - I], [R - I, -R - I]]`! -/
theorem hadamard_of_bh4 {n : ℕ} {R I : Matrix (Fin n) (Fin n) ℤ} (h : IsBH4 R I) :
    Hadamard.IsHadamard ((block2 (R + I) (R - I) (R - I) (-R - I)).map (Int.cast : ℤ → ℝ)) := by
  apply isHadamard_of_int
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [block2]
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
  · rw [block2_transpose, block2_mul]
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
        simp only [Matrix.transpose_sub, Matrix.transpose_neg, Matrix.add_mul, Matrix.mul_add,
          Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_neg]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]; ring
      rw [hexp, h.orthIm, smul_zero]
    have h10 : (R - I) * (R + I)ᵀ + (-R - I) * (R - I)ᵀ = 0 := by
      have hexp : (R - I) * (R + I)ᵀ + (-R - I) * (R - I)ᵀ = (-2 : ℤ) • (I * Rᵀ - R * Iᵀ) := by
        simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
          Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul]
        ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
          Matrix.smul_apply, smul_eq_mul]; ring
      rw [hexp, h.orthIm, smul_zero]
    rw [h00, h01, h10, h11, block2_smul_one]

/-- **Kronecker Product of Quaternary Hadamard Matrices `BH(4, m) × BH(4, n) → BH(4, m * n)`**. -/
theorem bh4_kronecker {m n : ℕ}
    {R₁ I₁ : Matrix (Fin m) (Fin m) ℤ} {R₂ I₂ : Matrix (Fin n) (Fin n) ℤ}
    (h₁ : IsBH4 R₁ I₁) (h₂ : IsBH4 R₂ I₂) :
    ∃ (R I : Matrix (Fin (m * n)) (Fin (m * n)) ℤ), IsBH4 R I := by
  let e : Fin m × Fin n ≃ Fin (m * n) := finProdFinEquiv
  let R : Matrix (Fin (m * n)) (Fin (m * n)) ℤ := fun i j =>
    R₁ (e.symm i).1 (e.symm j).1 * R₂ (e.symm i).2 (e.symm j).2 -
    I₁ (e.symm i).1 (e.symm j).1 * I₂ (e.symm i).2 (e.symm j).2
  let I : Matrix (Fin (m * n)) (Fin (m * n)) ℤ := fun i j =>
    R₁ (e.symm i).1 (e.symm j).1 * I₂ (e.symm i).2 (e.symm j).2 +
    I₁ (e.symm i).1 (e.symm j).1 * R₂ (e.symm i).2 (e.symm j).2
  refine ⟨R, I, ⟨?_, ?_, ?_⟩⟩
  · intro i j
    simp only [R, I, isFourthRoot]
    rcases h₁.entries (e.symm i).1 (e.symm j).1 with a | a | a | a <;>
      rcases Prod.mk.inj a with ⟨ar, ai⟩ <;>
      rcases h₂.entries (e.symm i).2 (e.symm j).2 with b | b | b | b <;>
      rcases Prod.mk.inj b with ⟨br, bi⟩ <;> simp [ar, ai, br, bi]
  · ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    rw [← Finset.sum_add_distrib, ← Equiv.sum_comp e]
    dsimp only [R, I]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hfactor : ∀ a : Fin m,
        ∑ b : Fin n,
          ((R₁ (e.symm i).1 a * R₂ (e.symm i).2 b - I₁ (e.symm i).1 a * I₂ (e.symm i).2 b) *
           (R₁ (e.symm j).1 a * R₂ (e.symm j).2 b - I₁ (e.symm j).1 a * I₂ (e.symm j).2 b) +
           (R₁ (e.symm i).1 a * I₂ (e.symm i).2 b + I₁ (e.symm i).1 a * R₂ (e.symm i).2 b) *
           (R₁ (e.symm j).1 a * I₂ (e.symm j).2 b + I₁ (e.symm j).1 a * R₂ (e.symm j).2 b)) =
        (R₁ (e.symm i).1 a * R₁ (e.symm j).1 a + I₁ (e.symm i).1 a * I₁ (e.symm j).1 a) *
          ((R₂ * R₂ᵀ + I₂ * I₂ᵀ) (e.symm i).2 (e.symm j).2) -
        (I₁ (e.symm i).1 a * R₁ (e.symm j).1 a - R₁ (e.symm i).1 a * I₁ (e.symm j).1 a) *
          ((I₂ * R₂ᵀ - R₂ * I₂ᵀ) (e.symm i).2 (e.symm j).2) := by
      intro a
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hfactor, h₂.orthRe, h₂.orthIm, Matrix.zero_apply, mul_zero, sub_zero, ← Finset.sum_mul]
    have hsum1 :
        ∑ a : Fin m, (R₁ (e.symm i).1 a * R₁ (e.symm j).1 a + I₁ (e.symm i).1 a * I₁ (e.symm j).1 a) =
        (R₁ * R₁ᵀ + I₁ * I₁ᵀ) (e.symm i).1 (e.symm j).1 := by
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_add_distrib]
    rw [hsum1, h₁.orthRe]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; simp [Nat.cast_mul]
    · have hp : e.symm i ≠ e.symm j := fun h => hij (e.symm.injective h)
      by_cases h1 : (e.symm i).1 = (e.symm j).1
      · have h2 : (e.symm i).2 ≠ (e.symm j).2 := fun h2 => hp (Prod.ext h1 h2)
        simp [hij, h1, h2]
      · simp [hij, h1]
  · ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
    rw [← Finset.sum_sub_distrib, ← Equiv.sum_comp e]
    dsimp only [R, I]
    simp only [Equiv.symm_apply_apply]
    rw [Fintype.sum_prod_type]
    have hfactor : ∀ a : Fin m,
        ∑ b : Fin n,
          ((R₁ (e.symm i).1 a * I₂ (e.symm i).2 b + I₁ (e.symm i).1 a * R₂ (e.symm i).2 b) *
           (R₁ (e.symm j).1 a * R₂ (e.symm j).2 b - I₁ (e.symm j).1 a * I₂ (e.symm j).2 b) -
           (R₁ (e.symm i).1 a * R₂ (e.symm i).2 b - I₁ (e.symm i).1 a * I₂ (e.symm i).2 b) *
           (R₁ (e.symm j).1 a * I₂ (e.symm j).2 b + I₁ (e.symm j).1 a * R₂ (e.symm j).2 b)) =
        (I₁ (e.symm i).1 a * R₁ (e.symm j).1 a - R₁ (e.symm i).1 a * I₁ (e.symm j).1 a) *
          ((R₂ * R₂ᵀ + I₂ * I₂ᵀ) (e.symm i).2 (e.symm j).2) +
        (R₁ (e.symm i).1 a * R₁ (e.symm j).1 a + I₁ (e.symm i).1 a * I₁ (e.symm j).1 a) *
          ((I₂ * R₂ᵀ - R₂ * I₂ᵀ) (e.symm i).2 (e.symm j).2) := by
      intro a
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hfactor, h₂.orthIm, Matrix.zero_apply, mul_zero, add_zero, ← Finset.sum_mul]
    have hsum1 :
        ∑ a : Fin m, (I₁ (e.symm i).1 a * R₁ (e.symm j).1 a - R₁ (e.symm i).1 a * I₁ (e.symm j).1 a) =
        (I₁ * R₁ᵀ - R₁ * I₁ᵀ) (e.symm i).1 (e.symm j).1 := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_sub_distrib]
    rw [hsum1, h₁.orthIm, Matrix.zero_apply, zero_mul]

/-- **Universal Product Theorem `WT(u) × WT(v) → H(8 * u * v)`**:
Any two symmetric commuting Williamson-type quadruples of orders `u` and `v` yield a real
Hadamard matrix of order `8 * u * v` (saving a factor of 2 over Sylvester `H(16 * u * v)`!). -/
theorem hadamard_eight_mul_of_wt {u v : ℕ}
    {A₁ B₁ C₁ D₁ : Matrix (Fin u) (Fin u) ℤ} {A₂ B₂ C₂ D₂ : Matrix (Fin v) (Fin v) ℤ}
    (h₁ : IsSymCommWT A₁ B₁ C₁ D₁) (h₂ : IsSymCommWT A₂ B₂ C₂ D₂) :
    ∃ H : Matrix (Fin (8 * u * v)) (Fin (8 * u * v)) ℝ, Hadamard.IsHadamard H := by
  rcases bh4_of_sym_comm_wt h₁ with ⟨R₁, I₁, hbh1⟩
  rcases bh4_of_sym_comm_wt h₂ with ⟨R₂, I₂, hbh2⟩
  rcases bh4_kronecker hbh1 hbh2 with ⟨R, I, hbh⟩
  have hreal := hadamard_of_bh4 hbh
  have heq : 2 * (2 * u * (2 * v)) = 8 * u * v := by ring
  exact heq ▸ (⟨_, hreal⟩ : ∃ H : Matrix (Fin (2 * (2 * u * (2 * v)))) (Fin (2 * (2 * u * (2 * v)))) ℝ,
    Hadamard.IsHadamard H)

end PositiveCompositions

/-! ### Part II: Universal Obstruction Theorems for Odd Multipliers `WT(w) → WT(m·w)` -/

section MultiplierObstructions

/-- **Hadamard's Classical Divisibility Theorem (1893)** (over `ℤ`):
Every integer Hadamard matrix of order `n > 2` satisfies `4 ∣ n`. -/
theorem hadamard_order_dvd_four {n : ℕ} (hn : 2 < n)
    (H : Matrix (Fin n) (Fin n) ℤ) (hH : IsIntHadamard H) : 4 ∣ n := by
  let r0 : Fin n := ⟨0, by omega⟩
  let r1 : Fin n := ⟨1, by omega⟩
  let r2 : Fin n := ⟨2, by omega⟩
  have h01 : r0 ≠ r1 := by intro h; have := congrArg Fin.val h; simp [r0, r1] at this
  have h02 : r0 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r0, r2] at this
  have h12 : r1 ≠ r2 := by intro h; have := congrArg Fin.val h; simp [r1, r2] at this
  have hdot : ∀ a b : Fin n, a ≠ b → ∑ k : Fin n, H a k * H b k = 0 := by
    intro a b hab
    have := congrArg (fun M => M a b) hH.2
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hab] using this
  have s01 : ∑ k : Fin n, H r0 k * H r1 k = 0 := hdot r0 r1 h01
  have s02 : ∑ k : Fin n, H r0 k * H r2 k = 0 := hdot r0 r2 h02
  have s12 : ∑ k : Fin n, H r1 k * H r2 k = 0 := hdot r1 r2 h12
  have hsq : ∀ a k, H a k * H a k = 1 := fun a k => by
    rcases hH.1 a k with h | h <;> simp [h]
  have hsum4 : ∑ k : Fin n, (H r0 k * H r1 k + 1) * (H r0 k * H r2 k + 1) = (n : ℤ) := by
    have hexp : ∀ k : Fin n,
        (H r0 k * H r1 k + 1) * (H r0 k * H r2 k + 1) =
        H r1 k * H r2 k + H r0 k * H r1 k + H r0 k * H r2 k + 1 := by
      intro k
      have h0 : H r0 k * H r0 k = 1 := hsq r0 k
      calc (H r0 k * H r1 k + 1) * (H r0 k * H r2 k + 1)
          = (H r0 k * H r0 k) * (H r1 k * H r2 k) + H r0 k * H r1 k + H r0 k * H r2 k + 1 := by ring
        _ = H r1 k * H r2 k + H r0 k * H r1 k + H r0 k * H r2 k + 1 := by rw [h0, one_mul]
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, s12, s01, s02]
    simp
  have hdvd : (4 : ℤ) ∣ ∑ k : Fin n, (H r0 k * H r1 k + 1) * (H r0 k * H r2 k + 1) := by
    refine Finset.dvd_sum fun k _ => ?_
    rcases hH.1 r0 k with h0 | h0 <;> rcases hH.1 r1 k with h1 | h1 <;>
      rcases hH.1 r2 k with h2 | h2 <;> simp [h0, h1, h2]
  rw [hsum4] at hdvd
  exact Int.ofNat_dvd.mp hdvd

/-- **Universal 2-Variable Multiplier Obstruction (`WT(w) → WT(m·w)`)**:
For EVERY odd `m > 1`, NO pair of amicable `m × m` linear multiplier matrices
`M₀(a, b) = a X₀ + b Y₀`, `M₁(a, b) = a X₁ + b Y₁` (with `±1` evaluation at `a = b = 1`,
`M₀ M₁ᵀ = M₁ M₀ᵀ`, and `M₀ M₀ᵀ + M₁ M₁ᵀ = m(a² + b²) I_m`) can exist! -/
theorem no_two_var_wt_mult_of_odd {m : ℕ} (hm_odd : Odd m) (hm_gt1 : 1 < m)
    (H₀ H₁ : Matrix (Fin m) (Fin m) ℤ)
    (hpm0 : ∀ i j, H₀ i j = 1 ∨ H₀ i j = -1)
    (hpm1 : ∀ i j, H₁ i j = 1 ∨ H₁ i j = -1)
    (hamic : H₀ * H₁ᵀ = H₁ * H₀ᵀ) :
    H₀ * H₀ᵀ + H₁ * H₁ᵀ ≠ (2 * (m : ℤ)) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
  intro hsum
  let B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℤ := block2 H₀ H₁ H₁ (-H₀)
  have hB : IsIntHadamard B := by
    refine ⟨?_, ?_⟩
    · intro i j
      simp only [B, block2]
      by_cases hi : i.val < m <;> by_cases hj : j.val < m
      · simp only [hi, hj, ↓reduceDIte]; exact hpm0 _ _
      · simp only [hi, hj, ↓reduceDIte]; exact hpm1 _ _
      · simp only [hi, hj, ↓reduceDIte]; exact hpm1 _ _
      · simp only [hi, hj, ↓reduceDIte, Matrix.neg_apply]
        rcases hpm0 ⟨i.val - m, by omega⟩ ⟨j.val - m, by omega⟩ with h | h <;> [right; left] <;> omega
    · simp only [B]
      rw [block2_transpose, block2_mul, Matrix.transpose_neg]
      have h00 : H₀ * H₀ᵀ + H₁ * H₁ᵀ = ((2 * m : ℕ) : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
        simpa [Nat.cast_mul] using hsum
      have h11 : H₁ * H₁ᵀ + (-H₀) * (-H₀ᵀ) = ((2 * m : ℕ) : ℤ) • (1 : Matrix (Fin m) (Fin m) ℤ) := by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, add_comm]; exact h00
      have h01 : H₀ * H₁ᵀ + H₁ * (-H₀ᵀ) = 0 := by rw [Matrix.mul_neg, hamic, add_neg_cancel]
      have h10 : H₁ * H₀ᵀ + (-H₀) * H₁ᵀ = 0 := by rw [Matrix.neg_mul, ← hamic, add_neg_cancel]
      rw [h00, h01, h10, h11, block2_smul_one]
  have h4 : 4 ∣ 2 * m := hadamard_order_dvd_four (by omega) B hB
  rcases hm_odd with ⟨k, rfl⟩
  omega

section SymAbelianMultiplier

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Periodic autocorrelation of `x : G → ℤ` at shift `s : G`. -/
def pafMult (x : G → ℤ) (s : G) : ℤ := ∑ g : G, x g * x (g + s)

private lemma eq_zero_of_addOrderOf_eq_one {g : G} (h : addOrderOf g = 1) : g = 0 := by
  have h1 := addOrderOf_nsmul_eq_zero g
  rw [h, one_nsmul] at h1
  exact h1

/-- Multiplication by 2 is injective on any finite abelian group of odd order. -/
lemma add_self_injective_of_odd (hodd : Odd (Fintype.card G)) :
    Function.Injective (fun g : G => g + g) := by
  intro a b hab
  have hdiff : (a - b) + (a - b) = 0 := by
    calc (a - b) + (a - b) = (a + a) - (b + b) := by abel
      _ = 0 := sub_eq_zero.mpr hab
  have h2 : 2 • (a - b) = 0 := by rwa [two_nsmul]
  have hord : addOrderOf (a - b) ∣ 2 := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h2
  have hcard : addOrderOf (a - b) ∣ Fintype.card G := addOrderOf_dvd_card
  have hcop : Nat.Coprime 2 (Fintype.card G) := by
    rcases hodd with ⟨k, hk⟩; rw [hk]; exact Nat.coprime_two_left.mpr (by simp)
  have h1 : addOrderOf (a - b) = 1 :=
    Nat.dvd_one.mp (Nat.dvd_gcd hord hcard |>.trans (by rw [hcop.gcd_eq_one]))
  exact sub_eq_zero.mp (eq_zero_of_addOrderOf_eq_one h1)

/-- Helper: if `ι : G → G` is a fixed-point-free involution on `S : Finset G` preserving `f`,
then `2 ∣ ∑ g ∈ S, f g`. -/
private lemma two_dvd_sum_of_fpf_involution {S : Finset G} (ι : G → G) (f : G → ℤ)
    (hι_inv : ∀ g, ι (ι g) = g)
    (hι_mem : ∀ g ∈ S, ι g ∈ S)
    (hι_ne : ∀ g ∈ S, ι g ≠ g)
    (hf_inv : ∀ g, f (ι g) = f g) :
    2 ∣ ∑ g ∈ S, f g := by
  classical
  let eqv : Setoid G :=
    { r := fun a b => b = a ∨ b = ι a
      iseqv :=
        { refl := fun a => Or.inl rfl
          symm := fun {a b} h => by
            rcases h with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (hι_inv a).symm
          trans := fun {a b c} h1 h2 => by
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact Or.inr rfl
            · exact Or.inl (hι_inv a) } }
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
      · exact Or.inl h1.symm
      · exact Or.inr (by rw [h1, hι_inv])
    · rintro (rfl | rfl)
      · exact ⟨ha, rfl⟩
      · exact ⟨hι_mem a ha, Quotient.sound (Or.inr (hι_inv a).symm)⟩
  rw [hfib, Finset.sum_pair hne.symm, hf_inv a]
  exact ⟨f a, by ring⟩

/-- **Exact Symmetric PAF Parity Law**:
On ANY finite abelian group `G` of odd order, for ANY symmetric `x : G → {0, ±1}` (`x (-g) = x g`)
and ANY `s : G`, `pafMult x (s + s) ≡ |x s| (mod 2)`! -/
theorem paf_sym_mod_two (hodd : Odd (Fintype.card G)) (x : G → ℤ)
    (hsym : ∀ g, x (-g) = x g)
    (htern : ∀ g, x g = 0 ∨ x g = 1 ∨ x g = -1)
    (s : G) :
    2 ∣ (pafMult x (s + s) - |x s|) := by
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
      exact add_self_injective_of_odd hodd h2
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
  have hsplit : pafMult x (s + s) - |x s| = ∑ g ∈ Finset.univ.erase (-s), f g := by
    have h := Finset.add_sum_erase Finset.univ f (Finset.mem_univ (-s))
    change ∑ g : G, f g - |x s| = ∑ g ∈ Finset.univ.erase (-s), f g
    rw [← h, hf_fix]; ring
  rw [hsplit]
  refine two_dvd_sum_of_fpf_involution ι f hι_inv ?_ ?_ hf_inv
  · intro g hg
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro hbad
    have : g = -s := by
      have := congrArg ι hbad
      rw [hι_inv, (hι_fix (-s)).mpr rfl] at this
      exact this
    exact (Finset.mem_erase.mp hg).1 this
  · intro g hg heq
    exact (Finset.mem_erase.mp hg).1 ((hι_fix g).mp heq)

private lemma neg_ne_self_of_ne_zero (hodd : Odd (Fintype.card G)) {g : G} (hg : g ≠ 0) :
    -g ≠ g := by
  intro h
  have h2 : g + g = 0 + 0 := by
    calc g + g = g + (-g) := by nth_rw 2 [← h]
      _ = 0 := add_neg_cancel g
      _ = 0 + 0 := (zero_add 0).symm
  exact hg (add_self_injective_of_odd hodd h2)

/-- For any symmetric `x : G → {0, ±1}` on odd-order `G`, `∑ g, |x g| ≡ |x 0| (mod 2)` and
`∑ g, x g ≡ |x 0| (mod 2)`! -/
lemma sym_wt_and_sum_mod_two (hodd : Odd (Fintype.card G)) (x : G → ℤ)
    (hsym : ∀ g, x (-g) = x g) (htern : ∀ g, x g = 0 ∨ x g = 1 ∨ x g = -1) :
    (2 ∣ (∑ g : G, |x g|) - |x 0|) ∧ (2 ∣ (∑ g : G, x g) - |x 0|) := by
  have pair_even : ∀ (f : G → ℤ), (∀ g, f (-g) = f g) →
      2 ∣ ∑ g ∈ Finset.univ.erase (0 : G), f g := fun f hfev =>
    two_dvd_sum_of_fpf_involution Neg.neg f neg_neg
      (fun g hg => Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hg).1, Finset.mem_univ _⟩)
      (fun g hg => neg_ne_self_of_ne_zero hodd (Finset.mem_erase.mp hg).1)
      hfev
  have h1 : 2 ∣ (∑ g : G, |x g|) - |x 0| := by
    have hs := Finset.add_sum_erase Finset.univ (fun g => |x g|) (Finset.mem_univ 0)
    have hsub : (∑ g : G, |x g|) - |x 0| = ∑ g ∈ Finset.univ.erase (0 : G), |x g| := by linarith
    rw [hsub]
    exact pair_even (fun g => |x g|) (fun g => by rw [hsym g])
  have h2 : 2 ∣ (∑ g : G, x g) - |x 0| := by
    have hs := Finset.add_sum_erase Finset.univ x (Finset.mem_univ 0)
    have hsub : (∑ g : G, x g) - |x 0| = (x 0 - |x 0|) + ∑ g ∈ Finset.univ.erase (0 : G), x g := by linarith
    rw [hsub]
    refine dvd_add ?_ (pair_even x hsym)
    rcases htern 0 with h | h | h <;> simp [h]
  exact ⟨h1, h2⟩

/-- For any symmetric `x : G → {0, ±1}` with `x 0 = 0` on odd-order `G`,
`4 ∣ (∑ g, |x g|) - (∑ g, x g)`! -/
lemma sym_wt_sub_sum_mod_four_of_zero (hodd : Odd (Fintype.card G)) (x : G → ℤ)
    (hsym : ∀ g, x (-g) = x g) (htern : ∀ g, x g = 0 ∨ x g = 1 ∨ x g = -1)
    (hx0 : x 0 = 0) :
    4 ∣ (∑ g : G, |x g|) - (∑ g : G, x g) := by
  have hdiff : (∑ g : G, |x g|) - (∑ g : G, x g) =
      2 * ∑ g ∈ Finset.univ.erase (0 : G), ((|x g| - x g) / 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0),
      hx0, abs_zero, sub_self, zero_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rcases htern g with h | h | h <;> simp [h]
  rw [hdiff]
  have h2 : 2 ∣ ∑ g ∈ Finset.univ.erase (0 : G), ((|x g| - x g) / 2) :=
    two_dvd_sum_of_fpf_involution Neg.neg (fun g => (|x g| - x g) / 2) neg_neg
      (fun g hg => Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hg).1, Finset.mem_univ _⟩)
      (fun g hg => neg_ne_self_of_ne_zero hodd (Finset.mem_erase.mp hg).1)
      (fun g => by rw [hsym g])
  rcases h2 with ⟨t, ht⟩
  exact ⟨t, by linarith⟩

/-- A symmetric `G`-developed 4-variable linear multiplier `WT(w) → WT(|G|·w)`:
`x r k g ∈ {0, ±1}` is the coefficient of variable `k` at element `g` in sequence `r`. -/
structure IsSymAbelianWTMult (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : Fin 4 → Fin 4 → G → ℤ) : Prop where
  tern : ∀ r k g, x r k g = 0 ∨ x r k g = 1 ∨ x r k g = -1
  sym : ∀ r k g, x r k (-g) = x r k g
  part : ∀ r g, ∑ k : Fin 4, |x r k g| = 1
  pafDiag : ∀ k s, ∑ r : Fin 4, pafMult (x r k) s = if s = 0 then (Fintype.card G : ℤ) else 0
  pafCross : ∀ k l s, k ≠ l →
    ∑ r : Fin 4, (∑ g : G, (x r k g * x r l (g + s) + x r l g * x r k (g + s))) = 0

/-- **Even Non-Origin Multiplicity Lemma**:
In any symmetric abelian `WT(w) → WT(|G|·w)` multiplier on odd-order `G`, every variable `k`
appears an EVEN number of times at every `g ≠ 0` across the 4 sequences! -/
theorem sym_abelian_wt_mult_even_nonzero (hodd : Odd (Fintype.card G))
    {x : Fin 4 → Fin 4 → G → ℤ} (hm : IsSymAbelianWTMult G x) :
    ∀ (k : Fin 4) (g : G), g ≠ 0 → 2 ∣ ∑ r : Fin 4, |x r k g| := by
  intro k g hg
  have h2g_ne : g + g ≠ 0 := by
    intro h0
    exact hg (add_self_injective_of_odd hodd (h0.trans (zero_add 0).symm))
  have hpaf0 : ∑ r : Fin 4, pafMult (x r k) (g + g) = 0 := by
    simpa [h2g_ne] using hm.pafDiag k (g + g)
  have hdvd : 2 ∣ ∑ r : Fin 4, (pafMult (x r k) (g + g) - |x r k g|) :=
    Finset.dvd_sum fun r _ => paf_sym_mod_two hodd (x r k) (hm.sym r k) (hm.tern r k) g
  rw [Finset.sum_sub_distrib, hpaf0, zero_sub] at hdvd
  exact dvd_neg.mp hdvd

/-- **Universal Mod-4 Obstruction Theorem for Symmetric Abelian `WT(w) → WT(|G|·w)` Multipliers**:
For ANY finite abelian group `G` of odd order, if a symmetric `G`-developed 4-variable linear
multiplier exists, then `|G| % 4 = 1`!
(Permanently rules out ALL `m ≡ 3 (mod 4)`: `3, 7, 11, 15, 19, 23, 27, 31, 35, ...`!) -/
theorem sym_abelian_wt_mult_mod_four_eq_one (hodd : Odd (Fintype.card G))
    {x : Fin 4 → Fin 4 → G → ℤ} (hm : IsSymAbelianWTMult G x) :
    Fintype.card G % 4 = 1 := by
  have hwt_sum : ∀ k : Fin 4, ∑ r : Fin 4, ∑ g : G, |x r k g| = (Fintype.card G : ℤ) := by
    intro k
    have h0 := hm.pafDiag k 0
    simp only [↓reduceIte, pafMult, add_zero] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun g _ => ?_
    rcases hm.tern r k g with h | h | h <;> simp [h]
  have h0_odd : ∀ k : Fin 4, 2 ∣ ((Fintype.card G : ℤ) - ∑ r : Fin 4, |x r k 0|) := by
    intro k
    rw [← hwt_sum k, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun r _ => (sym_wt_and_sum_mod_two hodd (x r k) (hm.sym r k) (hm.tern r k)).1
  have h0_ge1 : ∀ k : Fin 4, 1 ≤ ∑ r : Fin 4, |x r k 0| := by
    intro k
    have hnn : 0 ≤ ∑ r : Fin 4, |x r k 0| := Finset.sum_nonneg fun r _ => abs_nonneg _
    have hd := h0_odd k
    rcases hodd with ⟨m, hm_eq⟩
    by_contra hlt
    have hz : ∑ r : Fin 4, |x r k 0| = 0 := by omega
    rw [hz, sub_zero, hm_eq] at hd
    omega
  have h0_tot : ∑ k : Fin 4, ∑ r : Fin 4, |x r k 0| = 4 := by
    rw [Finset.sum_comm]
    simp only [hm.part, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rfl
  have h0_eq1 : ∀ k : Fin 4, ∑ r : Fin 4, |x r k 0| = 1 := by
    intro k
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 4 => ∑ r : Fin 4, |x r j 0|) (Finset.mem_univ k)
    have hrest : 3 ≤ ∑ j ∈ Finset.univ.erase k, ∑ r : Fin 4, |x r j 0| := by
      calc (3 : ℤ) = ∑ _j ∈ Finset.univ.erase k, (1 : ℤ) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
        _ ≤ ∑ j ∈ Finset.univ.erase k, ∑ r : Fin 4, |x r j 0| :=
            Finset.sum_le_sum fun j _ => h0_ge1 j
    have hk1 := h0_ge1 k
    linarith
  have hsplit0 : (Fintype.card G : ℤ) - 1 = ∑ g ∈ Finset.univ.erase (0 : G), ∑ r : Fin 4, |x r 0 g| := by
    have hw := hwt_sum 0
    rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ 0), h0_eq1 0] at hw
    linarith
  have hhalf_eq : ∑ g ∈ Finset.univ.erase (0 : G), ∑ r : Fin 4, |x r 0 g| =
      2 * ∑ g ∈ Finset.univ.erase (0 : G), ((∑ r : Fin 4, |x r 0 g|) / 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g hg => ?_
    rcases sym_abelian_wt_mult_even_nonzero hodd hm 0 g (Finset.mem_erase.mp hg).1 with ⟨t, ht⟩
    rw [ht]; omega
  have h2half : 2 ∣ ∑ g ∈ Finset.univ.erase (0 : G), ((∑ r : Fin 4, |x r 0 g|) / 2) :=
    two_dvd_sum_of_fpf_involution Neg.neg (fun g => (∑ r : Fin 4, |x r 0 g|) / 2) neg_neg
      (fun g hg => Finset.mem_erase.mpr ⟨neg_ne_zero.mpr (Finset.mem_erase.mp hg).1, Finset.mem_univ _⟩)
      (fun g hg => neg_ne_self_of_ne_zero hodd (Finset.mem_erase.mp hg).1)
      (fun g => by
        congr 1; exact Finset.sum_congr rfl fun r _ => by rw [hm.sym r 0 g])
  rcases h2half with ⟨t, ht⟩
  have heq4 : (Fintype.card G : ℤ) - 1 = 4 * t := by linarith
  omega

/-- **Exact Impossibility at `m = 5`**:
Even though `5 ≡ 1 (mod 4)` passes the mod-4 obstruction, NO symmetric abelian 4-variable linear
multiplier `WT(w) → WT(5w)` exists! -/
theorem no_sym_abelian_wt_mult_five (hcard : Fintype.card G = 5)
    (x : Fin 4 → Fin 4 → G → ℤ) : ¬ IsSymAbelianWTMult G x := by
  intro hm
  have hodd : Odd (Fintype.card G) := ⟨2, by omega⟩
  let Q : Matrix (Fin 4) (Fin 4) ℤ := fun r k => ∑ g : G, x r k g
  have hcol_sq : ∀ k : Fin 4, ∑ r : Fin 4, Q r k ^ 2 = 5 := by
    intro k
    have hsq : ∀ r : Fin 4, Q r k ^ 2 = ∑ s : G, pafMult (x r k) s := by
      intro r
      change (∑ g : G, x r k g) ^ 2 = _
      rw [sq, Finset.sum_mul_sum]
      have hre : ∑ g : G, ∑ h : G, x r k g * x r k h = ∑ g : G, ∑ s : G, x r k g * x r k (g + s) :=
        Finset.sum_congr rfl fun g _ => (Equiv.sum_comp (Equiv.addLeft g) (fun h => x r k g * x r k h)).symm
      rw [hre, Finset.sum_comm]; rfl
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hsum := Finset.sum_congr rfl fun s (_ : s ∈ Finset.univ) => hm.pafDiag k s
    rw [hsum, Finset.sum_ite_eq' Finset.univ (0 : G), if_pos (Finset.mem_univ 0), hcard]
    rfl
  have hwt_sum : ∀ k : Fin 4, ∑ r : Fin 4, ∑ g : G, |x r k g| = 5 := by
    intro k
    have h0 := hm.pafDiag k 0
    simp only [↓reduceIte, pafMult, add_zero, hcard] at h0
    norm_num at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun g _ => ?_
    rcases hm.tern r k g with h | h | h <;> simp [h]
  have h0_eq1 : ∀ k : Fin 4, ∑ r : Fin 4, |x r k 0| = 1 := by
    have h0_ge1 : ∀ k : Fin 4, 1 ≤ ∑ r : Fin 4, |x r k 0| := by
      intro k
      have hnn : 0 ≤ ∑ r : Fin 4, |x r k 0| := Finset.sum_nonneg fun r _ => abs_nonneg _
      have hd : 2 ∣ (5 - ∑ r : Fin 4, |x r k 0|) := by
        rw [← hwt_sum k, ← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun r _ => (sym_wt_and_sum_mod_two hodd (x r k) (hm.sym r k) (hm.tern r k)).1
      by_contra hlt
      have hz : ∑ r : Fin 4, |x r k 0| = 0 := by omega
      rw [hz, sub_zero] at hd; omega
    have h0_tot : ∑ k : Fin 4, ∑ r : Fin 4, |x r k 0| = 4 := by
      rw [Finset.sum_comm]
      simp only [hm.part, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rfl
    intro k
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 4 => ∑ r : Fin 4, |x r j 0|) (Finset.mem_univ k)
    have hrest : 3 ≤ ∑ j ∈ Finset.univ.erase k, ∑ r : Fin 4, |x r j 0| := by
      calc (3 : ℤ) = ∑ _j ∈ Finset.univ.erase k, (1 : ℤ) := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
        _ ≤ ∑ j ∈ Finset.univ.erase k, ∑ r : Fin 4, |x r j 0| :=
            Finset.sum_le_sum fun j _ => h0_ge1 j
    have hk1 := h0_ge1 k
    linarith
  have hex_r0 : ∃ r0 : Fin 4, |x r0 0 0| = 1 ∧ ∀ r : Fin 4, r ≠ r0 → x r 0 0 = 0 := by
    have h1 := h0_eq1 0
    have hex : ∃ r0 : Fin 4, |x r0 0 0| ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ r : Fin 4, |x r 0 0| = 0 := Finset.sum_eq_zero fun r _ => hall r
      omega
    rcases hex with ⟨r0, hr0⟩
    have hr0_1 : |x r0 0 0| = 1 := by rcases hm.tern r0 0 0 with h | h | h <;> simp [h] at hr0 ⊢
    refine ⟨r0, hr0_1, fun r hne => ?_⟩
    have hsplit := Finset.add_sum_erase Finset.univ (fun j : Fin 4 => |x j 0 0|) (Finset.mem_univ r0)
    have hzero : ∑ j ∈ Finset.univ.erase r0, |x j 0 0| = 0 := by linarith
    have hr_abs : |x r 0 0| = 0 := by
      have hle : |x r 0 0| ≤ ∑ j ∈ Finset.univ.erase r0, |x j 0 0| :=
        Finset.single_le_sum (f := fun j : Fin 4 => |x j 0 0|) (fun j _ => abs_nonneg _)
          (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩)
      have hge := abs_nonneg (x r 0 0)
      omega
    exact abs_eq_zero.mp hr_abs
  rcases hex_r0 with ⟨r0, hr0_1, hr0_other⟩
  have hQ_par : ∀ r : Fin 4, 2 ∣ (Q r 0 - |x r 0 0|) := fun r =>
    (sym_wt_and_sum_mod_two hodd (x r 0) (hm.sym r 0) (hm.tern r 0)).2
  have hQ_r0_odd : Q r0 0 % 2 ≠ 0 := by
    have hd := hQ_par r0; rw [hr0_1] at hd; omega
  have hQ_other_even : ∀ r : Fin 4, r ≠ r0 → 2 ∣ Q r 0 := by
    intro r hne
    have hd := hQ_par r; rw [hr0_other r hne, abs_zero, sub_zero] at hd; exact hd
  have hex_r1 : ∃ r1 : Fin 4, r1 ≠ r0 ∧ (Q r1 0 = 2 ∨ Q r1 0 = -2) := by
    have h5 := hcol_sq 0
    have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin 4 => Q r 0 ^ 2) (Finset.mem_univ r0)
    have hr0_sq : Q r0 0 ^ 2 = 1 := by
      have hle : Q r0 0 ^ 2 ≤ 5 := by
        have hnn : 0 ≤ ∑ r ∈ Finset.univ.erase r0, Q r 0 ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith
      have hbd1 : -2 ≤ Q r0 0 := by nlinarith
      have hbd2 : Q r0 0 ≤ 2 := by nlinarith
      have hcases : Q r0 0 = 1 ∨ Q r0 0 = -1 := by omega
      rcases hcases with h | h <;> simp [h]
    have hrest4 : ∑ r ∈ Finset.univ.erase r0, Q r 0 ^ 2 = 4 := by linarith
    by_contra hnone; push Not at hnone
    have hzero : ∀ r ∈ Finset.univ.erase r0, Q r 0 ^ 2 = 0 := by
      intro r hr
      have hne : r ≠ r0 := (Finset.mem_erase.mp hr).1
      rcases hQ_other_even r hne with ⟨t, ht⟩
      have hle : Q r 0 ^ 2 ≤ 4 := by
        have := Finset.single_le_sum (fun j _ => sq_nonneg (Q j 0)) hr
        linarith
      have ht_le : t * t ≤ 1 := by rw [ht] at hle; nlinarith
      have ht1 : -1 ≤ t := by nlinarith
      have ht2 : t ≤ 1 := by nlinarith
      have ht_cases : t = 0 ∨ t = 1 ∨ t = -1 := by omega
      rcases ht_cases with rfl | rfl | rfl
      · simp [ht]
      · exact absurd (by omega : Q r 0 = 2) (hnone r hne).1
      · exact absurd (by omega : Q r 0 = -2) (hnone r hne).2
    rw [Finset.sum_eq_zero hzero] at hrest4
    omega
  rcases hex_r1 with ⟨r1, hr1_ne, hr1_2⟩
  have hwt_other_zero : ∀ r : Fin 4, r ≠ r0 → r ≠ r1 → ∀ g : G, x r 0 g = 0 := by
    have hwt_r0_ge1 : 1 ≤ ∑ g : G, |x r0 0 g| := by
      have := Finset.single_le_sum (fun g _ => abs_nonneg (x r0 0 g)) (Finset.mem_univ (0 : G))
      linarith
    have hwt_r1_ge2 : 2 ≤ ∑ g : G, |x r1 0 g| := by
      have habs : |Q r1 0| ≤ ∑ g : G, |x r1 0 g| := Finset.abs_sum_le_sum_abs _ _
      rcases hr1_2 with h | h <;> rw [h] at habs <;> simp at habs <;> omega
    intro r hr_r0 hr_r1
    have hQ_r_zero : Q r 0 = 0 := by
      have h5 := hcol_sq 0
      have hr0_sq : 1 ≤ Q r0 0 ^ 2 := by
        have hne : Q r0 0 ≠ 0 := fun h => by rw [h] at hQ_r0_odd; omega
        rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      have hr1_sq : Q r1 0 ^ 2 = 4 := by rcases hr1_2 with h | h <;> simp [h]
      have hsum_le : Q r0 0 ^ 2 + Q r1 0 ^ 2 + Q r 0 ^ 2 ≤ ∑ j : Fin 4, Q j 0 ^ 2 := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({r0, r1, r} : Finset (Fin 4)))
          (fun j _ _ => sq_nonneg (Q j 0))
        have h1 : r0 ∉ ({r1, r} : Finset (Fin 4)) := by simp [hr1_ne.symm, hr_r0.symm]
        have h2 : r1 ∉ ({r} : Finset (Fin 4)) := by simp [hr_r1.symm]
        rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hle
        linarith
      have hqsq : Q r 0 ^ 2 = 0 := by nlinarith
      nlinarith
    have h4dvd : 4 ∣ ∑ g : G, |x r 0 g| := by
      have hd := sym_wt_sub_sum_mod_four_of_zero hodd (x r 0) (hm.sym r 0) (hm.tern r 0) (hr0_other r hr_r0)
      change 4 ∣ (∑ g : G, |x r 0 g|) - Q r 0 at hd
      rwa [hQ_r_zero, sub_zero] at hd
    have hwt_le2 : ∑ g : G, |x r 0 g| ≤ 2 := by
      have h5 := hwt_sum 0
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j : Fin 4 => ∑ g : G, |x j 0 g|)
        (Finset.subset_univ ({r0, r1, r} : Finset (Fin 4)))
        (fun j _ _ => Finset.sum_nonneg fun g _ => abs_nonneg (x j 0 g))
      have h1 : r0 ∉ ({r1, r} : Finset (Fin 4)) := by simp [hr1_ne.symm, hr_r0.symm]
      have h2 : r1 ∉ ({r} : Finset (Fin 4)) := by simp [hr_r1.symm]
      rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hle
      linarith
    have hwt_nn : 0 ≤ ∑ g : G, |x r 0 g| := Finset.sum_nonneg fun g _ => abs_nonneg _
    have hwt0 : ∑ g : G, |x r 0 g| = 0 := by omega
    intro g
    have hle := Finset.single_le_sum (fun u _ => abs_nonneg (x r 0 u)) (Finset.mem_univ g)
    have hge := abs_nonneg (x r 0 g)
    exact abs_eq_zero.mp (by omega)
  have hex_a : ∃ a : G, x r1 0 a ≠ 0 := by
    by_contra hall; push Not at hall
    have : Q r1 0 = 0 := Finset.sum_eq_zero fun g _ => hall g
    rcases hr1_2 with h | h <;> omega
  rcases hex_a with ⟨a, ha_nz⟩
  have ha_ne0 : a ≠ 0 := fun h => ha_nz (h ▸ hr0_other r1 hr1_ne)
  have ha_ne_neg : a ≠ -a := (neg_ne_self_of_ne_zero hodd ha_ne0).symm
  have ha_r1_1 : |x r1 0 a| = 1 := by rcases hm.tern r1 0 a with h | h | h <;> simp [h] at ha_nz ⊢
  have ha_r0_1 : |x r0 0 a| = 1 := by
    have hev := sym_abelian_wt_mult_even_nonzero hodd hm 0 a ha_ne0
    have hsum_pair : ∑ r : Fin 4, |x r 0 a| = |x r0 0 a| + |x r1 0 a| := by
      have hsub : ∀ r : Fin 4, r ∉ ({r0, r1} : Finset (Fin 4)) → |x r 0 a| = 0 := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        rw [hwt_other_zero r hr.1 hr.2 a, abs_zero]
      rw [← Finset.sum_subset (Finset.subset_univ {r0, r1}) (fun r _ hr => hsub r hr),
        Finset.sum_pair hr1_ne.symm]
    rw [hsum_pair, ha_r1_1] at hev
    rcases hm.tern r0 0 a with h | h | h <;> simp [h] at hev ⊢
  have hsum2 : (∑ g : G, |x r0 0 g|) + (∑ g : G, |x r1 0 g|) = 5 := by
    have h5 := hwt_sum 0
    have hsub : ∀ r : Fin 4, r ∉ ({r0, r1} : Finset (Fin 4)) → ∑ g : G, |x r 0 g| = 0 := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      exact Finset.sum_eq_zero fun g _ => by rw [hwt_other_zero r hr.1 hr.2 g, abs_zero]
    rw [← Finset.sum_subset (Finset.subset_univ {r0, r1}) (fun r _ hr => hsub r hr),
      Finset.sum_pair hr1_ne.symm] at h5
    exact h5
  have hwt0_ge3 : 3 ≤ ∑ g : G, |x r0 0 g| := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({0, a, -a} : Finset G))
      (fun g _ _ => abs_nonneg (x r0 0 g))
    have h1 : (0 : G) ∉ ({a, -a} : Finset G) := by simp [ha_ne0.symm, (neg_ne_zero.mpr ha_ne0).symm]
    have h2 : a ∉ ({-a} : Finset G) := by simp [ha_ne_neg]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton, hr0_1, hm.sym r0 0 a, ha_r0_1] at hle
    linarith
  have hwt1_ge2 : 2 ≤ ∑ g : G, |x r1 0 g| := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({a, -a} : Finset G))
      (fun g _ _ => abs_nonneg (x r1 0 g))
    rw [Finset.sum_pair ha_ne_neg, hm.sym r1 0 a, ha_r1_1] at hle
    linarith
  have hwt0_eq3 : ∑ g : G, |x r0 0 g| = 3 := by omega
  have hwt1_eq2 : ∑ g : G, |x r1 0 g| = 2 := by omega
  have hsupp_r0 : ∀ g : G, g ≠ 0 → g ≠ a → g ≠ -a → x r0 0 g = 0 := by
    intro g hg0 hga hgna
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({g, 0, a, -a} : Finset G))
      (fun u _ _ => abs_nonneg (x r0 0 u))
    have h0' : g ∉ ({0, a, -a} : Finset G) := by simp [hg0, hga, hgna]
    have h1 : (0 : G) ∉ ({a, -a} : Finset G) := by simp [ha_ne0.symm, (neg_ne_zero.mpr ha_ne0).symm]
    have h2 : a ∉ ({-a} : Finset G) := by simp [ha_ne_neg]
    rw [Finset.sum_insert h0', Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton,
      hr0_1, hm.sym r0 0 a, ha_r0_1, hwt0_eq3] at hle
    have hnn := abs_nonneg (x r0 0 g)
    exact abs_eq_zero.mp (by omega)
  have hsupp_r1 : ∀ g : G, g ≠ a → g ≠ -a → x r1 0 g = 0 := by
    intro g hga hgna
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({g, a, -a} : Finset G))
      (fun u _ _ => abs_nonneg (x r1 0 u))
    have h0' : g ∉ ({a, -a} : Finset G) := by simp [hga, hgna]
    rw [Finset.sum_insert h0', Finset.sum_pair ha_ne_neg, hm.sym r1 0 a, ha_r1_1, hwt1_eq2] at hle
    have hnn := abs_nonneg (x r1 0 g)
    exact abs_eq_zero.mp (by omega)
  have hord5 : addOrderOf a = 5 := by
    have hd : addOrderOf a ∣ 5 := hcard ▸ addOrderOf_dvd_card
    have hne1 : addOrderOf a ≠ 1 := fun h => ha_ne0 (eq_zero_of_addOrderOf_eq_one h)
    have hprime : Nat.Prime 5 := by decide
    rcases (Nat.dvd_prime hprime).mp hd with h1 | h5
    · exact absurd h1 hne1
    · exact h5
  have hnsmul_ne0 : ∀ k : ℕ, 0 < k → k < 5 → k • a ≠ 0 := by
    intro k hk1 hk5 h0
    have hd : 5 ∣ k := hord5 ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
    have := Nat.le_of_dvd hk1 hd
    omega
  have h2a_ne0 : a + a ≠ 0 := by simpa [two_nsmul] using hnsmul_ne0 2 (by omega) (by omega)
  have h2a_nea : a + a ≠ a := fun h => ha_ne0 (by
    calc a = (a + a) - a := by abel
      _ = a - a := by rw [h]
      _ = 0 := sub_self a)
  have h2a_nena : a + a ≠ -a := fun h => hnsmul_ne0 3 (by omega) (by omega) (by
    have : 3 • a = (a + a) + a := by rw [succ_nsmul, two_nsmul]
    rw [this, h, neg_add_cancel])
  have h3a_ne0 : a + (a + a) ≠ 0 := by
    simpa [succ_nsmul, two_nsmul, add_comm] using hnsmul_ne0 3 (by omega) (by omega)
  have h3a_nea : a + (a + a) ≠ a := fun h => h2a_ne0 (by
    calc a + a = a + (a + a) - a := by abel
      _ = a - a := by rw [h]
      _ = 0 := sub_self a)
  have h3a_nena : a + (a + a) ≠ -a := fun h => hnsmul_ne0 4 (by omega) (by omega) (by
    have : 4 • a = (a + (a + a)) + a := by rw [succ_nsmul, succ_nsmul, two_nsmul]; abel
    rw [this, h, neg_add_cancel])
  have hpaf_r0 : pafMult (x r0 0) (a + a) = 1 := by
    unfold pafMult
    have honly : ∀ g : G, g ≠ -a → x r0 0 g * x r0 0 (g + (a + a)) = 0 := by
      intro g hgna
      by_cases hg0 : g = 0
      · rw [hg0, zero_add, hsupp_r0 (a + a) h2a_ne0 h2a_nea h2a_nena, mul_zero]
      · by_cases hga : g = a
        · rw [hga, hsupp_r0 (a + (a + a)) h3a_ne0 h3a_nea h3a_nena, mul_zero]
        · rw [hsupp_r0 g hg0 hga hgna, zero_mul]
    rw [Finset.sum_eq_single (-a) (fun g _ h => honly g h) (fun h => absurd (Finset.mem_univ _) h)]
    have hna : -a + (a + a) = a := by abel
    rw [hna, hm.sym r0 0 a]
    rcases hm.tern r0 0 a with h | h | h <;> simp [h] at ha_r0_1 ⊢
  have hpaf_r1 : pafMult (x r1 0) (a + a) = 1 := by
    unfold pafMult
    have honly : ∀ g : G, g ≠ -a → x r1 0 g * x r1 0 (g + (a + a)) = 0 := by
      intro g hgna
      by_cases hga : g = a
      · rw [hga, hsupp_r1 (a + (a + a)) h3a_nea h3a_nena, mul_zero]
      · rw [hsupp_r1 g hga hgna, zero_mul]
    rw [Finset.sum_eq_single (-a) (fun g _ h => honly g h) (fun h => absurd (Finset.mem_univ _) h)]
    have hna : -a + (a + a) = a := by abel
    rw [hna, hm.sym r1 0 a]
    rcases hm.tern r1 0 a with h | h | h <;> simp [h] at ha_r1_1 ⊢
  have htot := hm.pafDiag 0 (a + a)
  simp only [h2a_ne0, ↓reduceIte] at htot
  have hsub : ∀ r : Fin 4, r ∉ ({r0, r1} : Finset (Fin 4)) → pafMult (x r 0) (a + a) = 0 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact Finset.sum_eq_zero fun g _ => by rw [hwt_other_zero r hr.1 hr.2 g, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ {r0, r1}) (fun r _ hr => hsub r hr),
    Finset.sum_pair hr1_ne.symm, hpaf_r0, hpaf_r1] at htot
  omega

end SymAbelianMultiplier

end MultiplierObstructions

end NeonHad
