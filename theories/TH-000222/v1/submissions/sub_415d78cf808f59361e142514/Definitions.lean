import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Exponential
import ChemLean.Kernel.StatMech

open scoped BigOperators Matrix.Norms.Frobenius

namespace PIMD

/-- Complex square matrices on `Fin d`. -/
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

/-- Finite-dimensional self-adjoint split Hamiltonian `H = T + V`. -/
structure SplitHamiltonian (d : ℕ) where
  T : Mat d
  V : Mat d
  hT : T.IsHermitian
  hV : V.IsHermitian

theorem SplitHamiltonian.isHermitian_add (H : SplitHamiltonian d) : (H.T + H.V).IsHermitian :=
  H.hT.add H.hV

/-- Heat semigroup operator `exp(-t A)` in a finite-dimensional complex matrix algebra. -/
noncomputable def heatOp {d : ℕ} (A : Mat d) (t : ℝ) : Mat d :=
  NormedSpace.exp ((-(t : ℂ)) • A)

/-- Symmetric Trotter splitting kernel `e^{-τT/2} e^{-τV} e^{-τT/2}`. -/
noncomputable def primitiveKernel (H : SplitHamiltonian d) (τ : ℝ) : Mat d :=
  heatOp H.T (τ / 2) * heatOp H.V τ * heatOp H.T (τ / 2)

/-- The `P`-step symmetric Trotter operator. -/
noncomputable def trotterOp (H : SplitHamiltonian d) (β : ℝ) (P : ℕ) : Mat d :=
  (primitiveKernel H (β / P)) ^ P

/-- Finite-dimensional Trotter partition function `Z_P = Tr((... )^P)`. -/
noncomputable def ringPartition (H : SplitHamiltonian d) (β : ℝ) (P : ℕ) : ℂ :=
  (trotterOp H β P).trace

/-- Exact quantum canonical partition function `Tr e^{-β(T+V)}`. -/
noncomputable def quantumPartition (H : SplitHamiltonian d) (β : ℝ) : ℂ :=
  (heatOp (H.T + H.V) β).trace

/-- Ring-polymer bead sum with kernel `K` and `P` beads. -/
noncomputable def beadSum {d : ℕ} (K : Mat d) (P : ℕ) : ℂ :=
  ∑ x : Fin P → Fin d, ∏ j : Fin P, K (x j) (x (finRotate P j))

/-- Ring-polymer partition function assembled from the primitive kernel. -/
noncomputable def ringPolymerPartition (H : SplitHamiltonian d) (β : ℝ) (P : ℕ) : ℂ :=
  beadSum (primitiveKernel H (β / P)) P

lemma isHermitian_diagonal_ofReal {d : ℕ} (w : Fin d → ℝ) :
    (Matrix.diagonal (fun i => (w i : ℂ))).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.conjTranspose_apply, Matrix.diagonal, Complex.conj_ofReal]
  · have h' : j ≠ i := fun hji => h hji.symm
    simp [Matrix.conjTranspose_apply, Matrix.diagonal, h, h']

/-- Diagonal split Hamiltonian with real spectral data `t, v`. -/
noncomputable def diagonalHamiltonian (d : ℕ) (t v : Fin d → ℝ) : SplitHamiltonian d where
  T := Matrix.diagonal (fun i => (t i : ℂ))
  V := Matrix.diagonal (fun i => (v i : ℂ))
  hT := isHermitian_diagonal_ofReal t
  hV := isHermitian_diagonal_ofReal v

/-- Classical spectral ensemble attached to diagonal energies `e_i = t_i + v_i`. -/
noncomputable def spectralEnsemble {d : ℕ} (e : Fin (d + 1) → ℝ) (β : ℝ) (hβ : 0 < β) :
    ChemLean.Kernel.DiscreteEnsemble (Fin (d + 1)) where
  energy := e
  degeneracy := fun _ => 1
  degeneracy_pos := fun _ => zero_lt_one
  beta := β
  beta_pos := hβ
  nonempty := ⟨⟨0, Nat.succ_pos d⟩⟩

/-! ### Generic matrix path combinatorics -/

variable {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of an open path `x : Fin (n+1) → ι` along the matrices `K`. -/
noncomputable def pathWeight (K : Matrix ι ι R) {n : ℕ} (x : Fin (n + 1) → ι) : R :=
  ∏ k : Fin n, K (x (Fin.castSucc k)) (x (Fin.succ k))

/-- Sum of path weights with fixed endpoints `i, j`. -/
noncomputable def pathSum (K : Matrix ι ι R) (n : ℕ) (i j : ι) : R :=
  ∑ x : Fin (n + 1) → ι, if x 0 = i ∧ x (Fin.last n) = j then pathWeight K x else 0

lemma pathSum_zero (K : Matrix ι ι R) (i j : ι) :
    pathSum K 0 i j = (K ^ 0) i j := by
  rw [pow_zero, Matrix.one_apply]
  unfold pathSum
  let e : (Fin 1 → ι) ≃ ι := Equiv.funUnique (Fin 1) ι
  have he : ∀ x : Fin 1 → ι, e x = x 0 := fun x => by simp [e]
  rw [Fintype.sum_equiv e
      (fun x : Fin 1 → ι => if x 0 = i ∧ x (Fin.last 0) = j then pathWeight K x else 0)
      (fun a : ι => if a = i ∧ a = j then (1 : R) else 0)]
  · by_cases h : i = j
    · subst h; simp
    · rw [Finset.sum_eq_zero]
      · simp [h]
      · intro a _
        by_cases hai : a = i
        · subst hai; simp [h]
        · simp [hai]
  · intro x
    rw [he x]
    simp [pathWeight]

lemma snoc_weight (K : Matrix ι ι R) (n : ℕ) (x : Fin (n + 1) → ι) (a : ι) :
    pathWeight K (Fin.snoc x a) = pathWeight K x * K (x (Fin.last n)) a := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

lemma pathSum_succ (K : Matrix ι ι R) (n : ℕ) (i j : ι)
    (ih : ∀ i j, pathSum K n i j = (K ^ n) i j) :
    pathSum K (n + 1) i j = (K ^ (n + 1)) i j := by
  rw [pow_succ, Matrix.mul_apply]
  have h1 : ∑ k : ι, (K ^ n) i k * K k j
      = ∑ k : ι, pathSum K n i k * K k j :=
    Finset.sum_congr rfl fun k _ => by rw [← ih i k]
  rw [h1]
  simp only [pathSum]
  have hR : ∑ k : ι, (∑ x : Fin (n + 1) → ι,
        (if x 0 = i ∧ x (Fin.last n) = k then pathWeight K x else 0)) * K k j
      = ∑ x : Fin (n + 1) → ι,
        (if x 0 = i then pathWeight K x * K (x (Fin.last n)) j else 0) := by
    simp_rw [Finset.sum_mul]
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x 0 = i
    · rw [if_pos hx]
      simp only [hx, true_and]
      rw [Finset.sum_ite_eq]
      simp
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro k _
      simp [hx]
  have hL : ∑ y : Fin (n + 2) → ι,
        (if y 0 = i ∧ y (Fin.last (n + 1)) = j then pathWeight K y else 0)
      = ∑ x : Fin (n + 1) → ι,
        (if x 0 = i then pathWeight K x * K (x (Fin.last n)) j else 0) := by
    let e : (ι × (Fin (n + 1) → ι)) ≃ (Fin (n + 2) → ι) := Fin.snocEquiv (fun _ => ι)
    have he : ∀ (a : ι) (x : Fin (n + 1) → ι), e (a, x) = Fin.snoc x a := by
      intro a x; simp [e]
    have hsum1 : ∑ y : Fin (n + 2) → ι,
          (if y 0 = i ∧ y (Fin.last (n + 1)) = j then pathWeight K y else 0)
        = ∑ p : ι × (Fin (n + 1) → ι),
          (if (e p) 0 = i ∧ (e p) (Fin.last (n + 1)) = j then pathWeight K (e p) else 0) := by
      rw [Fintype.sum_equiv e
        (fun p : ι × (Fin (n + 1) → ι) =>
          if (e p) 0 = i ∧ (e p) (Fin.last (n + 1)) = j then pathWeight K (e p) else 0)
        (fun y : Fin (n + 2) → ι =>
          if y 0 = i ∧ y (Fin.last (n + 1)) = j then pathWeight K y else 0)
        (fun p => rfl)]
    rw [hsum1, Fintype.sum_prod_type]
    simp_rw [he]
    simp_rw [snoc_weight]
    simp only [Fin.snoc_apply_zero, Fin.snoc_last]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x 0 = i
    · rw [if_pos hx]
      simp only [hx, true_and]
      rw [Finset.sum_ite_eq']
      simp
    · rw [if_neg hx]
      apply Finset.sum_eq_zero
      intro a _
      simp [hx]
  rw [hL, hR]

/-- The `(i,j)` entry of `K^n` is the sum over all length-`n` paths. -/
theorem pathSum_eq_pow (K : Matrix ι ι R) (n : ℕ) (i j : ι) :
    pathSum K n i j = (K ^ n) i j := by
  induction n generalizing i j with
  | zero => exact pathSum_zero K i j
  | succ n ih => exact pathSum_succ K n i j (fun i j => ih i j)

lemma bead_prod_split (K : Matrix ι ι R) (n : ℕ) (x : Fin (n + 1) → ι) :
    (∏ j : Fin (n + 1), K (x j) (x (finRotate (n + 1) j)))
      = pathWeight K x * K (x (Fin.last n)) (x 0) := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    have hrot : finRotate (n + 1) (Fin.castSucc k) = Fin.succ k := by
      apply Fin.ext
      simp
    rw [hrot]
  · rw [finRotate_last]

/-- Cyclic ring-polymer bead sum equals the trace of the `(n+1)`-st matrix power. -/
theorem bead_sum_succ (K : Matrix ι ι R) (n : ℕ) :
    (∑ x : Fin (n + 1) → ι, ∏ j : Fin (n + 1), K (x j) (x (finRotate (n + 1) j)))
      = (K ^ (n + 1)).trace := by
  have hInner : ∀ x : Fin (n + 1) → ι,
      (∑ i : ι, ∑ a : ι,
        (if x 0 = i ∧ x (Fin.last n) = a then pathWeight K x * K a i else 0))
        = pathWeight K x * K (x (Fin.last n)) (x 0) := by
    intro x
    rw [Finset.sum_comm]
    calc ∑ a : ι, ∑ i : ι,
          (if x 0 = i ∧ x (Fin.last n) = a then pathWeight K x * K a i else 0)
        = ∑ a : ι, (if x (Fin.last n) = a then pathWeight K x * K a (x 0) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          have hsplit : ∀ i : ι,
              (if x 0 = i ∧ x (Fin.last n) = a then pathWeight K x * K a i else 0)
                = if x 0 = i then
                    (if x (Fin.last n) = a then pathWeight K x * K a i else 0) else 0 := by
            intro i
            by_cases h1 : x 0 = i <;> by_cases h2 : x (Fin.last n) = a <;> simp [h1, h2]
          rw [Finset.sum_congr rfl (fun i _ => hsplit i)]
          rw [Finset.sum_ite_eq]
          simp
      _ = pathWeight K x * K (x (Fin.last n)) (x 0) := by
          rw [Finset.sum_ite_eq]
          simp
  have hExpand :
      (∑ i : ι, ∑ a : ι, pathSum K n i a * K a i)
        = ∑ x : Fin (n + 1) → ι, pathWeight K x * K (x (Fin.last n)) (x 0) := by
    simp only [pathSum]
    simp_rw [Finset.sum_mul]
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, x]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2, x]
      rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun x _ => hInner x)]
  simp_rw [bead_prod_split]
  rw [← hExpand]
  simp_rw [pathSum_eq_pow]
  have hdiag : ∀ i : ι, (∑ a : ι, (K ^ n) i a * K a i) = (K ^ (n + 1)) i i := by
    intro i
    rw [pow_succ, Matrix.mul_apply]
  simp_rw [hdiag]
  rfl

end PIMD
