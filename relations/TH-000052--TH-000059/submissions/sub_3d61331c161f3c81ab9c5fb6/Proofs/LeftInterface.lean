/-
  TH-000052 — Slater Determinant (left endpoint).

  Verbatim interface copy of the accepted formalization.
    theory_no       : TH-000052
    version         : 3
    submission_id   : sub_3f6f66142ce99d9c568fea72
    repo            : theories/TH-000052/v3/submissions/sub_3f6f66142ce99d9c568fea72
    repo_commit     : cf13049f45e0c3c5ab1d55a4f3acad634bec1d18

  Declaration names, signatures and namespaces are preserved exactly; only the
  module layout is adapted to the fixed relation layout (one interface file per
  endpoint) and the `import` lines are hoisted to the top.  Nothing is changed,
  added or weakened.
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.GroupTheory.GroupAction.DomAct.Basic
import ChemLean.Kernel.Symmetry

namespace SD

/-! ## Definitions (source file `Definitions.lean`) -/

def orbitalMatrix {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) (x : Fin N → X) :
    Matrix (Fin N) (Fin N) ℂ := Matrix.of (fun i j => χ j (x i))

noncomputable def wave {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) (x : Fin N → X) : ℂ :=
  ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) * (orbitalMatrix χ x).det

/-! ## Alternation laws (source file `Proofs/Alternation.lean`) -/

section Alternation

variable {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) (x : Fin N → X)

theorem expansion : wave χ x = ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) *
    ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • ∏ j, χ j (x (σ j)) := by
  simp [wave, Matrix.det_apply, Units.smul_def, orbitalMatrix]

theorem permute (σ : Equiv.Perm (Fin N)) :
    wave χ (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * wave χ x := by
  unfold wave
  change _ * ((orbitalMatrix χ x).submatrix σ id).det = _
  rw [Matrix.det_permute, mul_left_comm]

theorem exchange (i j : Fin N) (h : i ≠ j) :
    wave χ (x ∘ Equiv.swap i j) = -wave χ x := by
  simp [permute, Equiv.Perm.sign_swap h]

theorem exclusion (i j : Fin N) (h : i ≠ j) (e : χ i = χ j) : wave χ x = 0 := by
  have hc (k : Fin N) : orbitalMatrix χ x k i = orbitalMatrix χ x k j :=
    congrFun e (x k)
  simp [wave, Matrix.det_zero_of_column_eq h hc]

end Alternation

/-! ## Normalisation (source file `Proofs/Normalization.lean`) -/

open MeasureTheory
open scoped ComplexConjugate

theorem wave_unit_norm {N : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (χ : Fin N → X → ℂ)
    (hI : ∀ i j, Integrable (fun x => conj (χ i x) * χ j x) μ)
    (hO : ∀ i j, (∫ x, conj (χ i x) * χ j x ∂μ) = if i = j then 1 else 0) :
    (∫ x, conj (wave χ x) * wave χ x ∂Measure.pi (fun _ : Fin N => μ)) = 1 := by
  classical
  let ν := Measure.pi (fun _ : Fin N => μ)
  let S := Equiv.Perm (Fin N)
  let s (p : S) : ℂ := ((Equiv.Perm.sign p : ℤ) : ℂ)
  let t (p : S) (x : Fin N → X) := s p * ∏ i, χ (p i) (x i)
  let c : ℂ := ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ)
  have hw (x : Fin N → X) : wave χ x = c * ∑ p : S, t p x := by
    change c * (Matrix.of (fun i j => χ j (x i))).det = _
    rw [← Matrix.det_transpose, Matrix.det_apply']
    rfl
  have ht (p q : S) (x : Fin N → X) :
      conj (t p x) * t q x = (s p * s q) * ∏ i, (conj (χ (p i) (x i)) * χ (q i) (x i)) := by
    simp only [t, map_mul, map_prod, s, map_intCast, Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _
  have hti (p q : S) : Integrable (fun x => conj (t p x) * t q x) ν := by
    simp_rw [ht]
    exact (Integrable.fintype_prod (fun i => hI (p i) (q i))).const_mul _
  have hto (p q : S) : (∫ x, conj (t p x) * t q x ∂ν) = if p = q then 1 else 0 := by
    simp_rw [ht]
    rw [integral_const_mul, integral_fintype_prod_eq_prod
      (fun i x => conj (χ (p i) x) * χ (q i) x)]
    simp_rw [hO]
    by_cases h : p = q
    · subst q
      rcases Int.units_eq_one_or (Equiv.Perm.sign p) with hh | hh <;> simp [s, hh]
    · obtain ⟨i, hi⟩ : ∃ i, p i ≠ q i := by
        by_contra! hn
        exact h (Equiv.ext hn)
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]
  have hexp (x : Fin N → X) : conj (wave χ x) * wave χ x =
      (conj c * c) * ∑ p : S, ∑ q : S, conj (t p x) * t q x := by
    rw [hw, map_mul, map_sum]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ac_rfl
  simp_rw [hexp]
  change (∫ x, (conj c * c) * ∑ p : S, ∑ q : S, conj (t p x) * t q x ∂ν) = _
  rw [integral_const_mul, integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hti p q))]
  simp_rw [integral_finsetSum _ (fun q _ => hti _ q), hto]
  simp [S, Fintype.card_perm, c]
  rw [← mul_inv_rev, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero N)

/-! ## Permutation invariance of the density (source file `Proofs/Symmetry.lean`) -/

theorem density_invariant {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) :
    ChemLean.Kernel.IsInvariantObservable (G := (Equiv.Perm (Fin N))ᵈᵐᵃ)
      (fun x : Fin N → X => Complex.normSq (wave χ x)) := by
  intro g x
  let σ : Equiv.Perm (Fin N) := DomMulAct.mk.symm g
  change Complex.normSq (wave χ (x ∘ σ)) = Complex.normSq (wave χ x)
  rw [permute]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-! ## Non-triviality witness (source file `Proofs/Witness.lean`) -/

theorem nonzero_witness (N : ℕ) :
    wave (fun j i : Fin N => if i = j then 1 else 0) id ≠ 0 := by
  have he : orbitalMatrix (fun j i : Fin N => if i = j then 1 else 0) id = 1 := by
    ext i j
    simp [orbitalMatrix, Matrix.one_apply]
  have hp : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  simp [wave, he, (Real.sqrt_pos.2 hp).ne']

/-! ## Main statement (source file `Statements.lean`) -/

theorem slater_properties {N : ℕ} {X : Type*} (χ : Fin N → X → ℂ) (x : Fin N → X) :
    (wave χ x = ((Real.sqrt (N.factorial : ℝ))⁻¹ : ℝ) *
      ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℤ) • ∏ j, χ j (x (σ j))) ∧
    (∀ i j : Fin N, i ≠ j → wave χ (x ∘ Equiv.swap i j) = -wave χ x) ∧
    (∀ i j : Fin N, i ≠ j → χ i = χ j → wave χ x = 0) :=
  ⟨expansion χ x, exchange χ x, exclusion χ x⟩

end SD
