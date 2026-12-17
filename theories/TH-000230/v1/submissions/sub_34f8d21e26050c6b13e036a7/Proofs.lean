import Statements
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.unusedVariables false

/-!
# TIFE — proofs
-/

namespace TIFE

open scoped BigOperators
open MeasureTheory

/-! ## Linear coupling path and the entropy-free case -/

theorem endpoint (EA EB : ℝ) : endpointStatement EA EB := by
  constructor <;> unfold pathEnergy <;> ring

theorem path_derivative (EA EB : ℝ) : pathDerivativeStatement EA EB := by
  intro lam
  unfold pathEnergy pathDerivative
  have h1 : HasDerivAt (fun lam : ℝ => lam * EA) EA lam := by
    simpa using (hasDerivAt_id lam).mul_const EA
  have h2 : HasDerivAt (fun lam : ℝ => (1 - lam) * EB) (-EB) lam := by
    have := ((hasDerivAt_const lam (1 : ℝ)).sub (hasDerivAt_id lam)).mul_const EB
    simpa using this
  exact h1.add h2

theorem ftc (EA EB : ℝ) : ftcStatement EA EB := by
  unfold ftcStatement pathDerivative pathEnergy
  rw [intervalIntegral.integral_const]
  norm_num

/-! ## Partition function, free energy and the ensemble average -/

theorem boltzmannSum_pos {ι : Type*} [Fintype ι] (P : CanonicalPath ι) (lam : ℝ) :
    0 < P.boltzmannSum lam := by
  unfold CanonicalPath.boltzmannSum
  exact Finset.sum_pos (fun q _ => Real.exp_pos _) (Finset.univ_nonempty_iff.mpr P.nonempty)

theorem Q_eq_boltzmannSum {ι : Type*} [Fintype ι] (P : CanonicalPath ι) :
    P.Q = P.boltzmannSum := by
  funext lam
  unfold CanonicalPath.Q CanonicalPath.boltzmannSum
  unfold ChemLean.Kernel.DiscreteEnsemble.partitionFunction
  unfold ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight CanonicalPath.ensemble
  refine Finset.sum_congr rfl (fun q _ => ?_)
  simp

theorem boltzmannWeight_ensemble {ι : Type*} [Fintype ι] (P : CanonicalPath ι) (lam : ℝ)
    (q : ι) :
    (P.ensemble lam).boltzmannWeight q = Real.exp (-(P.beta * P.energy lam q)) := by
  unfold ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight CanonicalPath.ensemble
  simp

theorem partitionFunction_ensemble {ι : Type*} [Fintype ι] (P : CanonicalPath ι) (lam : ℝ) :
    (P.ensemble lam).partitionFunction = P.boltzmannSum lam :=
  congrFun (Q_eq_boltzmannSum P) lam

theorem avg_eq_ensembleAverage {ι : Type*} [Fintype ι] (P : CanonicalPath ι) (lam : ℝ) :
    P.avgdE lam = (P.ensemble lam).ensembleAverage P.dE := by
  unfold CanonicalPath.avgdE CanonicalPath.derivativeSum CanonicalPath.boltzmannSum
  unfold ChemLean.Kernel.DiscreteEnsemble.ensembleAverage ChemLean.Kernel.DiscreteEnsemble.prob
  rw [partitionFunction_ensemble P lam]
  simp only [boltzmannWeight_ensemble P lam]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  unfold CanonicalPath.boltzmannSum
  ring

theorem differentiable_energy {ι : Type*} [Fintype ι] (P : CanonicalPath ι) (q : ι) :
    Differentiable ℝ (fun lam : ℝ => P.energy lam q) :=
  fun x => (path_derivative (P.EA q) (P.EB q) x).differentiableAt

theorem hasDerivAt_boltzmannSum {ι : Type*} [Fintype ι] (P : CanonicalPath ι) (lam : ℝ) :
    HasDerivAt P.boltzmannSum (-(P.beta) * P.derivativeSum lam) lam := by
  have hterm : ∀ q : ι, HasDerivAt (fun l : ℝ => Real.exp (-(P.beta * P.energy l q)))
      (Real.exp (-(P.beta * P.energy lam q)) * (-(P.beta * P.dE q))) lam := by
    intro q
    have h1 : HasDerivAt (fun l : ℝ => P.beta * P.energy l q) (P.beta * P.dE q) lam := by
      have h := (path_derivative (P.EA q) (P.EB q) lam).const_mul P.beta
      convert h using 1
      · ext l; rfl
      · unfold CanonicalPath.dE pathDerivative; rfl
    have h2 : HasDerivAt (fun l : ℝ => -(P.beta * P.energy l q)) (-(P.beta * P.dE q)) lam :=
      h1.neg
    exact h2.exp
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun q l => Real.exp (-(P.beta * P.energy l q)))
    (A' := fun q => Real.exp (-(P.beta * P.energy lam q)) * (-(P.beta * P.dE q)))
    (x := lam) (fun q _ => hterm q)
  convert hsum using 1
  · ext l
    simp [CanonicalPath.boltzmannSum]
  · unfold CanonicalPath.derivativeSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring

theorem freeEnergy_hasDerivAt {ι : Type*} [Fintype ι] (P : CanonicalPath ι) (lam : ℝ) :
    HasDerivAt P.freeEnergy (P.avgdE lam) lam := by
  have hZ := hasDerivAt_boltzmannSum P lam
  have hQderiv : HasDerivAt P.Q (-(P.beta) * P.derivativeSum lam) lam := by
    rw [show P.Q = P.boltzmannSum from Q_eq_boltzmannSum P]
    exact hZ
  have hQne : P.Q lam ≠ 0 := by
    rw [Q_eq_boltzmannSum P]
    exact ne_of_gt (boltzmannSum_pos P lam)
  have hlog := hQderiv.log hQne
  have hfinal := hlog.const_mul (-(1 / P.beta))
  have hval : (-(1 / P.beta)) * ((-(P.beta) * P.derivativeSum lam) / P.Q lam)
      = P.avgdE lam := by
    unfold CanonicalPath.avgdE
    rw [Q_eq_boltzmannSum P]
    have hb : P.beta ≠ 0 := ne_of_gt P.beta_pos
    field_simp
  rw [← hval]
  exact hfinal

theorem hasDerivAt_derivativeSum {ι : Type*} [Fintype ι] (P : CanonicalPath ι) (lam : ℝ) :
    HasDerivAt P.derivativeSum
      (-(P.beta) * ∑ q : ι, Real.exp (-(P.beta * P.energy lam q)) * (P.dE q) ^ 2) lam := by
  have hterm : ∀ q : ι, HasDerivAt (fun l : ℝ => Real.exp (-(P.beta * P.energy l q)) * P.dE q)
      (Real.exp (-(P.beta * P.energy lam q)) * (-(P.beta * P.dE q)) * P.dE q) lam := by
    intro q
    have h1 : HasDerivAt (fun l : ℝ => P.beta * P.energy l q) (P.beta * P.dE q) lam := by
      have h := (path_derivative (P.EA q) (P.EB q) lam).const_mul P.beta
      convert h using 1
      · ext l; rfl
      · unfold CanonicalPath.dE pathDerivative; rfl
    have h2 : HasDerivAt (fun l : ℝ => -(P.beta * P.energy l q)) (-(P.beta * P.dE q)) lam :=
      h1.neg
    exact (h2.exp).mul_const (P.dE q)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun q l => Real.exp (-(P.beta * P.energy l q)) * P.dE q)
    (A' := fun q => Real.exp (-(P.beta * P.energy lam q)) * (-(P.beta * P.dE q)) * P.dE q)
    (x := lam) (fun q _ => hterm q)
  convert hsum using 1
  · ext l; simp [CanonicalPath.derivativeSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    ring

theorem differentiable_boltzmannSum {ι : Type*} [Fintype ι] (P : CanonicalPath ι) :
    Differentiable ℝ P.boltzmannSum :=
  fun x => (hasDerivAt_boltzmannSum P x).differentiableAt

theorem differentiable_derivativeSum {ι : Type*} [Fintype ι] (P : CanonicalPath ι) :
    Differentiable ℝ P.derivativeSum :=
  fun x => (hasDerivAt_derivativeSum P x).differentiableAt

theorem differentiable_avgdE {ι : Type*} [Fintype ι] (P : CanonicalPath ι) :
    Differentiable ℝ P.avgdE := by
  unfold CanonicalPath.avgdE
  refine Differentiable.div (differentiable_derivativeSum P) (differentiable_boltzmannSum P) ?_
  intro lam
  exact ne_of_gt (boltzmannSum_pos P lam)

theorem continuous_avgdE {ι : Type*} [Fintype ι] (P : CanonicalPath ι) :
    Continuous P.avgdE :=
  (differentiable_avgdE P).continuous

theorem ti_formula {ι : Type*} [Fintype ι] (P : CanonicalPath ι) :
    P.freeEnergy 1 - P.freeEnergy 0 = ∫ lam in (0 : ℝ)..1, P.avgdE lam := by
  have hderiv : ∀ lam ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt P.freeEnergy (P.avgdE lam) lam :=
    fun lam _ => freeEnergy_hasDerivAt P lam
  have hint : IntervalIntegrable P.avgdE volume 0 1 :=
    (continuous_avgdE P).intervalIntegrable 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  linarith

/-! ## Finite-`M` sample identity -/

theorem sample_identity {ι : Type*} [Fintype ι] (P : CanonicalPath ι) (M : ℕ)
    (q : Fin M → ι) :
    ∫ lam in (0 : ℝ)..1, P.sampleAvg P.dE q =
      P.sampleAvg (fun x => P.EA x - P.EB x) q := by
  unfold CanonicalPath.sampleAvg CanonicalPath.dE
  rw [intervalIntegral.integral_const]
  norm_num

/-! ## Composite result -/

theorem Result : ResultStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro EA EB
    exact endpoint EA EB
  · intro EA EB
    exact path_derivative EA EB
  · intro EA EB
    exact ftc EA EB
  · intro ι _ P lam
    exact avg_eq_ensembleAverage P lam
  · intro ι _ P lam
    exact freeEnergy_hasDerivAt P lam
  · intro ι _ P
    exact ti_formula P
  · intro ι _ P M q
    exact sample_identity P M q

/-! ## Concrete witness -/

def witnessStatement : Prop :=
  pathEnergy 3 (-1) 1 = 3 ∧
  pathEnergy 3 (-1) 0 = -1 ∧
  pathDerivative 3 (-1) = 4 ∧
  (∫ lam in (0 : ℝ)..1, (4 : ℝ)) = 4 ∧
  (1 : ℝ) / 2 * (3 - (-1)) = 2

theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold pathEnergy; norm_num
  · unfold pathEnergy; norm_num
  · unfold pathDerivative; norm_num
  · rw [intervalIntegral.integral_const]; norm_num
  · norm_num

end TIFE
