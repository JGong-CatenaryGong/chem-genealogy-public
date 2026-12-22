import Definitions
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Electron density from the first-order reduced density matrix: statements
(TH-000258, DEN1)

The central result is the trace normalization

`∫ ρ(x) dx = N`

for a normalized spin-suppressed N-electron wavefunction, where `ρ` is the
diagonal of the first-order reduced density matrix.  The proof uses Fubini's
theorem to factor the `N`-fold product integral into an integral over the
distinguished coordinate `x` and the remaining coordinates `y`.  Auxiliary
results identify the diagonal of the 1-RDM with the density, prove its
positivity, and record the role of the prefactor `N`.

中文摘要：本文件证明归一化无自旋 N 电子波函数的电子密度满足
`∫ ρ = N`，即 1-RDM 对角元在全空间的积分等于电子数。证明用 Fubini 定理把
N 重乘积积分分解为对指定坐标 `x` 与其余坐标 `y` 的积分。辅助结果把 1-RDM
的对角元与电子密度联系起来、证明密度非负，并记录前置因子 `N` 的作用。
-/

namespace DEN1

open MeasureTheory
open scoped ComplexOrder ComplexConjugate

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- Fubini's theorem in the form used below: an integral over the `n + 1`
electron coordinates splits into an integral over the first coordinate `x` and
the remaining coordinates `y`. -/
lemma integral_split_cons (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (f : (Fin (n + 1) → X) → ℝ)
    (hf : Integrable f (Measure.pi (fun _ : Fin (n + 1) => μ))) :
    (∫ x : X, ∫ y : Fin n → X, f (Fin.cons x y)
        ∂(Measure.pi (fun _ : Fin n => μ)) ∂μ) =
      ∫ r : Fin (n + 1) → X, f r
        ∂(Measure.pi (fun _ : Fin (n + 1) => μ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => μ))
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  have hint : Integrable (fun p : X × (Fin n → X) => f (e.symm p))
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    hmp.symm.integrable_comp_of_integrable hf
  rw [← hmp.symm.integral_comp' f]
  rw [MeasureTheory.integral_prod _ hint]
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv_apply, Fin.insertNth_zero']

/-- The diagonal of the 1-RDM is the electron density:
`γ₁(x, x) = ρ(x) = (n + 1) ∫ |Ψ(x, y)|² dy`. -/
theorem oneRDM_diag_eq_density
    (μ : Measure X) (n : ℕ) (Ψ : (Fin (n + 1) → X) → ℂ) (x : X) :
    oneRDM μ n Ψ x x = (density μ n Ψ x : ℂ) := by
  unfold oneRDM density
  have hpoint : ∀ y : Fin n → X,
      star (Ψ (Fin.cons x y)) * Ψ (Fin.cons x y) =
        (Complex.normSq (Ψ (Fin.cons x y)) : ℂ) := by
    intro y
    rw [Complex.star_def]
    exact (Complex.normSq_eq_conj_mul_self (z := Ψ (Fin.cons x y))).symm
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  have h2 : (∫ y : Fin n → X,
        (Complex.normSq (Ψ (Fin.cons x y)) : ℂ)
        ∂(Measure.pi (fun _ : Fin n => μ))) =
      ((∫ y : Fin n → X, Complex.normSq (Ψ (Fin.cons x y))
        ∂(Measure.pi (fun _ : Fin n => μ)) : ℝ) : ℂ) :=
    integral_ofReal
  rw [h2]
  push_cast
  ring

/-- The electron density is nonnegative. -/
theorem density_nonneg
    (μ : Measure X) (n : ℕ) (Ψ : (Fin (n + 1) → X) → ℂ) (x : X) :
    0 ≤ density μ n Ψ x := by
  unfold density
  refine mul_nonneg ?_ ?_
  · exact Nat.cast_nonneg _
  · exact integral_nonneg (fun y => Complex.normSq_nonneg _)

/-- The electron density is integrable whenever the wavefunction is
L²-integrable on the full configuration space. -/
theorem integrable_density_of_integrable
    (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 1) → X) → ℂ)
    (hint : Integrable (fun r : Fin (n + 1) → X => Complex.normSq (Ψ r))
      (Measure.pi (fun _ : Fin (n + 1) => μ))) :
    Integrable (density μ n Ψ) μ := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0
  have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => μ))
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
  have hint' : Integrable
      (fun p : X × (Fin n → X) => Complex.normSq (Ψ (e.symm p)))
      (μ.prod (Measure.pi (fun _ : Fin n => μ))) :=
    hmp.symm.integrable_comp_of_integrable hint
  have hleft : Integrable
      (fun x : X => ∫ y : Fin n → X, Complex.normSq (Ψ (e.symm (x, y)))
        ∂(Measure.pi (fun _ : Fin n => μ))) μ :=
    hint'.integral_prod_left
  have hfun : (fun x : X => ∫ y : Fin n → X,
        Complex.normSq (Ψ (e.symm (x, y)))
        ∂(Measure.pi (fun _ : Fin n => μ))) =
      (fun x : X => ∫ y : Fin n → X, Complex.normSq (Ψ (Fin.cons x y))
        ∂(Measure.pi (fun _ : Fin n => μ))) := by
    funext x
    congr 1
    ext y
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv_apply, Fin.insertNth_zero']
  rw [hfun] at hleft
  unfold density
  exact hleft.const_mul ((n + 1 : ℕ) : ℝ)

/-- **Trace normalization of the electron density.**  If the spin-suppressed
`(n + 1)`-electron wavefunction is L²-normalized, then
`∫ ρ(x) dx = n + 1`; the prefactor `n + 1` makes the density integrate to the
electron number. -/
theorem density_integral_eq_electrons
    (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 1) → X) → ℂ)
    (hint : Integrable (fun r : Fin (n + 1) → X => Complex.normSq (Ψ r))
      (Measure.pi (fun _ : Fin (n + 1) => μ)))
    (hnorm : (∫ r : Fin (n + 1) → X, Complex.normSq (Ψ r)
      ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) = 1) :
    (∫ x : X, density μ n Ψ x ∂μ) = ((n + 1 : ℕ) : ℝ) := by
  have hsplit := integral_split_cons μ n
    (fun r : Fin (n + 1) → X => Complex.normSq (Ψ r)) hint
  have hd : (∫ x : X, density μ n Ψ x ∂μ) =
      ((n + 1 : ℕ) : ℝ) *
        (∫ x : X, ∫ y : Fin n → X, Complex.normSq (Ψ (Fin.cons x y))
          ∂(Measure.pi (fun _ : Fin n => μ)) ∂μ) := by
    simp [density, integral_const_mul]
  rw [hd, hsplit, hnorm]
  ring

/-- The trace normalization stated with the bundled normalization predicate
`IsNormalized`. -/
theorem density_integral_eq_electrons_of_normalized
    (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 1) → X) → ℂ)
    (h : IsNormalized μ n Ψ) :
    (∫ x : X, density μ n Ψ x ∂μ) = ((n + 1 : ℕ) : ℝ) :=
  density_integral_eq_electrons μ n Ψ h.1 h.2

/-- **Trace normalization with the scope conditions of the theory card.**
For a normalized and exchange-antisymmetric spin-suppressed `(n + 1)`-electron
wavefunction, the electron density integrates to the electron number.  The
antisymmetry hypothesis is part of the physical scope of the card; the identity
itself follows from normalization alone, as recorded by
`density_integral_eq_electrons`. -/
theorem density_integral_eq_electrons_of_physical
    (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 1) → X) → ℂ)
    (_hanti : IsAntisymmetric Ψ)
    (hint : Integrable (fun r : Fin (n + 1) → X => Complex.normSq (Ψ r))
      (Measure.pi (fun _ : Fin (n + 1) => μ)))
    (hnorm : (∫ r : Fin (n + 1) → X, Complex.normSq (Ψ r)
      ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) = 1) :
    (∫ x : X, density μ n Ψ x ∂μ) = ((n + 1 : ℕ) : ℝ) :=
  density_integral_eq_electrons μ n Ψ hint hnorm

/-- The trace of the 1-RDM itself, as a complex-valued integral:
`∫ γ₁(x, x) dx = n + 1`. -/
theorem oneRDM_diag_trace
    (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 1) → X) → ℂ)
    (hint : Integrable (fun r : Fin (n + 1) → X => Complex.normSq (Ψ r))
      (Measure.pi (fun _ : Fin (n + 1) => μ)))
    (hnorm : (∫ r : Fin (n + 1) → X, Complex.normSq (Ψ r)
      ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) = 1) :
    (∫ x : X, oneRDM μ n Ψ x x ∂μ) = ((n + 1 : ℕ) : ℂ) := by
  simp_rw [oneRDM_diag_eq_density]
  have hcast : (∫ x : X, (density μ n Ψ x : ℂ) ∂μ) =
      ((∫ x : X, density μ n Ψ x ∂μ : ℝ) : ℂ) := integral_ofReal
  rw [hcast, density_integral_eq_electrons μ n Ψ hint hnorm]
  norm_num

/-- Without the electron-number prefactor the diagonal integral integrates to
`1`, not to `n + 1`: this isolates the role of the prefactor `N`. -/
theorem densityWithoutPrefactor_integral_eq_one
    (μ : Measure X) [SigmaFinite μ] (n : ℕ)
    (Ψ : (Fin (n + 1) → X) → ℂ)
    (hint : Integrable (fun r : Fin (n + 1) → X => Complex.normSq (Ψ r))
      (Measure.pi (fun _ : Fin (n + 1) => μ)))
    (hnorm : (∫ r : Fin (n + 1) → X, Complex.normSq (Ψ r)
      ∂(Measure.pi (fun _ : Fin (n + 1) => μ))) = 1) :
    (∫ x : X, densityWithoutPrefactor μ n Ψ x ∂μ) = 1 := by
  have hsplit := integral_split_cons μ n
    (fun r : Fin (n + 1) → X => Complex.normSq (Ψ r)) hint
  have hd : (∫ x : X, densityWithoutPrefactor μ n Ψ x ∂μ) =
      (∫ x : X, ∫ y : Fin n → X, Complex.normSq (Ψ (Fin.cons x y))
        ∂(Measure.pi (fun _ : Fin n => μ)) ∂μ) := by
    rfl
  rw [hd, hsplit, hnorm]

end

end DEN1
