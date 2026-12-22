/-
  Proofs for the conditional finite ensemble composition between

    TH-000006  Jarzynski Equality
    TH-000266  Isothermal–Isobaric Enthalpy Response and Fluctuations

  All proofs are discharged from the two accepted interface copies and the
  bridge definitions in `Definitions.lean`.  The right's accepted general
  measure-space theorem `NPT.general_ensemble_response` is specialized to the
  finite two-label work ensemble; the left's accepted `Jarzynski.two_state_equality`
  supplies the value of the finite partition ratio.  No physical NPT enthalpy
  is identified with the work observable.
-/
import Definitions
import Mathlib.Tactic.Ring

namespace ChemRelation

open MeasureTheory

noncomputable section

theorem leftWorkMeasure_isFiniteMeasure : IsFiniteMeasure leftWorkMeasure := by
  unfold leftWorkMeasure
  have : ∀ i : Bool,
      IsFiniteMeasure (ENNReal.ofReal (Jarzynski.initial.prob i) • Measure.dirac i) :=
    fun _ => Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

theorem integral_leftWorkMeasure (f : Bool → ℝ) :
    (∫ i, f i ∂leftWorkMeasure) =
      ∑ i : Bool, Jarzynski.initial.prob i * f i := by
  unfold leftWorkMeasure
  rw [MeasureTheory.integral_sum_dirac
    (c := fun i : Bool => ENNReal.ofReal (Jarzynski.initial.prob i))
    (x := fun i : Bool => i) (f := f) (fun i => ENNReal.ofReal_ne_top)]
  have hreal : ∀ i : Bool,
      (ENNReal.ofReal (Jarzynski.initial.prob i)).toReal = Jarzynski.initial.prob i :=
    fun i => ENNReal.toReal_ofReal (le_of_lt (Jarzynski.initial.prob_pos i))
  simp only [hreal]
  rw [tsum_fintype]
  simp [smul_eq_mul]

theorem nptWeight_work (b : ℝ) (i : Bool) :
    NPT.nptWeight leftWork zeroVolume b 0 i = Real.exp (-(b * leftWork i)) := by
  simp [NPT.nptWeight, NPT.microEnthalpy, zeroVolume]

theorem nptZ_work (b : ℝ) :
    NPT.nptZ leftWorkMeasure leftWork zeroVolume b 0 =
      ∑ i : Bool, Jarzynski.initial.prob i * Real.exp (-(b * leftWork i)) := by
  unfold NPT.nptZ
  rw [integral_leftWorkMeasure]
  simp [nptWeight_work]

theorem nptM1_work (b : ℝ) :
    NPT.nptM1 leftWorkMeasure leftWork zeroVolume b 0 =
      ∑ i : Bool, Jarzynski.initial.prob i * leftWork i * Real.exp (-(b * leftWork i)) := by
  unfold NPT.nptM1
  rw [integral_leftWorkMeasure]
  simp [nptWeight_work, NPT.microEnthalpy, zeroVolume, leftWork, mul_assoc]

theorem nptM2_work (b : ℝ) :
    NPT.nptM2 leftWorkMeasure leftWork zeroVolume b 0 =
      ∑ i : Bool, Jarzynski.initial.prob i * (leftWork i) ^ 2 *
        Real.exp (-(b * leftWork i)) := by
  unfold NPT.nptM2
  rw [integral_leftWorkMeasure]
  simp [nptWeight_work, NPT.microEnthalpy, zeroVolume, leftWork, mul_assoc]

theorem nptZ_work_exp (b : ℝ) :
    NPT.nptZ leftWorkMeasure leftWork zeroVolume b 0 =
      ∑ i : Bool, Jarzynski.initial.prob i * Real.exp (b * (-(leftWork i))) := by
  rw [nptZ_work]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

theorem nptM1_work_exp (b : ℝ) :
    NPT.nptM1 leftWorkMeasure leftWork zeroVolume b 0 =
      ∑ i : Bool, Jarzynski.initial.prob i * leftWork i *
        Real.exp (b * (-(leftWork i))) := by
  rw [nptM1_work]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

theorem nptM2_work_exp (b : ℝ) :
    NPT.nptM2 leftWorkMeasure leftWork zeroVolume b 0 =
      ∑ i : Bool, Jarzynski.initial.prob i * (leftWork i) ^ 2 *
        Real.exp (b * (-(leftWork i))) := by
  rw [nptM2_work]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

theorem nptZ_work_pos (b : ℝ) :
    0 < NPT.nptZ leftWorkMeasure leftWork zeroVolume b 0 := by
  rw [nptZ_work]
  refine Finset.sum_pos (fun i _ => mul_pos (Jarzynski.initial.prob_pos i) (Real.exp_pos _)) ?_
  exact Finset.univ_nonempty_iff.mpr (inferInstance : Nonempty Bool)

/-! ## The finite Boltzmann ensemble is a specialization of the right interface -/

/-- `nptZ` for the finite two-state work ensemble is differentiable at every
    inverse temperature, with derivative `-nptM1`. -/
theorem nptZ_work_hasDerivAt (b : ℝ) :
    HasDerivAt (fun b' => NPT.nptZ leftWorkMeasure leftWork zeroVolume b' 0)
      (-NPT.nptM1 leftWorkMeasure leftWork zeroVolume b 0) b := by
  have hfun : (fun b' : ℝ => NPT.nptZ leftWorkMeasure leftWork zeroVolume b' 0) =
      (fun b' : ℝ => ∑ i : Bool,
        Jarzynski.initial.prob i * Real.exp (b' * (-(leftWork i)))) := by
    funext b'
    rw [nptZ_work_exp]
  rw [hfun]
  have hderiv : HasDerivAt
      (fun b' : ℝ => ∑ i : Bool,
        Jarzynski.initial.prob i * Real.exp (b' * (-(leftWork i))))
      (∑ i : Bool,
        Jarzynski.initial.prob i * (-(leftWork i)) *
          Real.exp (b * (-(leftWork i)))) b := by
    refine HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun (i : Bool) (b' : ℝ) =>
        Jarzynski.initial.prob i * Real.exp (b' * (-(leftWork i))))
      (A' := fun (i : Bool) => Jarzynski.initial.prob i * (-(leftWork i)) *
        Real.exp (b * (-(leftWork i)))) ?_
    intro i _
    have hlin : HasDerivAt (fun b' : ℝ => b' * (-(leftWork i))) (-(leftWork i)) b :=
      hasDerivAt_mul_const (x := b) (c := -(leftWork i))
    have hexp : HasDerivAt (fun b' : ℝ => Real.exp (b' * (-(leftWork i))))
        (Real.exp (b * (-(leftWork i))) * (-(leftWork i))) b := hlin.exp
    have h := hexp.const_mul (Jarzynski.initial.prob i)
    convert h using 1
    ring
  convert hderiv using 1
  rw [nptM1_work]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have harg : b * (-(leftWork i)) = -(b * leftWork i) := by ring
  rw [harg]
  ring

/-- `nptM1` for the finite two-state work ensemble is differentiable at every
    inverse temperature, with derivative `-nptM2`. -/
theorem nptM1_work_hasDerivAt (b : ℝ) :
    HasDerivAt (fun b' => NPT.nptM1 leftWorkMeasure leftWork zeroVolume b' 0)
      (-NPT.nptM2 leftWorkMeasure leftWork zeroVolume b 0) b := by
  have hfun : (fun b' : ℝ => NPT.nptM1 leftWorkMeasure leftWork zeroVolume b' 0) =
      (fun b' : ℝ => ∑ i : Bool, Jarzynski.initial.prob i * leftWork i *
        Real.exp (b' * (-(leftWork i)))) := by
    funext b'
    rw [nptM1_work_exp]
  rw [hfun]
  have hderiv : HasDerivAt
      (fun b' : ℝ => ∑ i : Bool, Jarzynski.initial.prob i * leftWork i *
        Real.exp (b' * (-(leftWork i))))
      (∑ i : Bool, Jarzynski.initial.prob i * leftWork i * (-(leftWork i)) *
        Real.exp (b * (-(leftWork i)))) b := by
    refine HasDerivAt.fun_sum (u := Finset.univ)
      (A := fun (i : Bool) (b' : ℝ) => Jarzynski.initial.prob i * leftWork i *
        Real.exp (b' * (-(leftWork i))))
      (A' := fun (i : Bool) => Jarzynski.initial.prob i * leftWork i *
        (-(leftWork i)) * Real.exp (b * (-(leftWork i)))) ?_
    intro i _
    have hlin : HasDerivAt (fun b' : ℝ => b' * (-(leftWork i))) (-(leftWork i)) b :=
      hasDerivAt_mul_const (x := b) (c := -(leftWork i))
    have hexp : HasDerivAt (fun b' : ℝ => Real.exp (b' * (-(leftWork i))))
        (Real.exp (b * (-(leftWork i))) * (-(leftWork i))) b := hlin.exp
    have h := hexp.const_mul (Jarzynski.initial.prob i * leftWork i)
    convert h using 1
    ring
  convert hderiv using 1
  rw [nptM2_work]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have harg : b * (-(leftWork i)) = -(b * leftWork i) := by ring
  rw [harg]
  ring

/-- The three integrability hypotheses of the right general ensemble response
    are automatic on the finite two-label space. -/
theorem leftWorkMeasure_integrals :
    Integrable (NPT.nptWeight leftWork zeroVolume 1 0) leftWorkMeasure ∧
    Integrable (fun i => NPT.microEnthalpy 0 (zeroVolume i) (leftWork i) *
      NPT.nptWeight leftWork zeroVolume 1 0 i) leftWorkMeasure ∧
    Integrable (fun i => (NPT.microEnthalpy 0 (zeroVolume i) (leftWork i)) ^ 2 *
      NPT.nptWeight leftWork zeroVolume 1 0 i) leftWorkMeasure := by
  have : IsFiniteMeasure leftWorkMeasure := leftWorkMeasure_isFiniteMeasure
  exact ⟨Integrable.of_finite, Integrable.of_finite, Integrable.of_finite⟩

/-- **Bridge premise B2 (discharged).**  The right accepted theorem
    `NPT.general_ensemble_response`, instantiated at the finite work ensemble
    `(Bool, leftWorkMeasure, leftWork, zeroVolume)` and `β = 1`, `p = 0`,
    yields the mean-enthalpy, variance, and nonnegativity identities for the
    work observable. -/
theorem workResponse_holds :
    NPT.nptMeanH leftWorkMeasure leftWork zeroVolume 1 0 =
      -deriv (NPT.nptLogZ leftWorkMeasure leftWork zeroVolume 0) 1 ∧
    NPT.nptVarH leftWorkMeasure leftWork zeroVolume 1 0 =
      deriv (deriv (NPT.nptLogZ leftWorkMeasure leftWork zeroVolume 0)) 1 ∧
    0 ≤ NPT.nptVarH leftWorkMeasure leftWork zeroVolume 1 0 := by
  rcases leftWorkMeasure_integrals with ⟨h0, h1, h2⟩
  exact NPT.general_ensemble_response
    (μ := leftWorkMeasure) (E := leftWork) (V := zeroVolume)
    (β := 1) (p := 0) (s := Set.univ)
    (by simp) isOpen_univ
    (fun b _ => nptZ_work_pos b)
    (fun b _ => nptZ_work_hasDerivAt b)
    (by simpa using nptM1_work_hasDerivAt 1)
    h0 h1 h2

/-- The left exponential-work average equals the right finite Boltzmann
    partition function at `β = 1`, `p = 0`. -/
theorem nptZ_work_at_one :
    NPT.nptZ leftWorkMeasure leftWork zeroVolume 1 0 = Jarzynski.expWork := by
  rw [nptZ_work]
  unfold Jarzynski.expWork ChemLean.Kernel.DiscreteEnsemble.ensembleAverage
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  congr 1
  simp [leftWork, Jarzynski.initial, Jarzynski.ensemble]

/-- The right finite log-partition function equals minus the left reduced
    free-energy difference. -/
theorem nptLogZ_work_at_one :
    NPT.nptLogZ leftWorkMeasure leftWork zeroVolume 0 1 = -Jarzynski.deltaF := by
  rw [NPT.nptLogZ, nptZ_work_at_one]
  have h2 : Real.exp (-Jarzynski.deltaF) = Jarzynski.expWork := by
    have h := Jarzynski.two_state_equality.1
    simpa [Jarzynski.initial, Jarzynski.ensemble] using h
  have hlog : -Jarzynski.deltaF = Real.log Jarzynski.expWork := by
    have := congrArg Real.log h2
    simpa using this
  exact hlog.symm

/-- Bridge B1 holds: both transfer identities are proved. -/
theorem finiteWorkBridge_holds : finiteWorkBridge :=
  ⟨nptZ_work_at_one, nptLogZ_work_at_one⟩

/-- Bridge B2 holds: the right response theorem specializes to the finite work
    ensemble. -/
theorem workResponseStatement_holds : workResponseStatement :=
  workResponse_holds

/-- The composed finite relation holds. -/
theorem resultProof : ResultStatement := by
  unfold ResultStatement workLogPartition tiltedWorkMean tiltedWorkVariance
  refine ⟨Jarzynski.two_state_equality, nptZ_work_at_one, ?_, ?_, ?_, ?_⟩
  · exact nptLogZ_work_at_one.symm
  · exact workResponse_holds.1
  · exact workResponse_holds.2.1
  · exact workResponse_holds.2.2


/-- Explicit value of the left initial mean work. -/
theorem leftInitialMeanWork_eq :
    leftInitialMeanWork = (2 - Real.exp (-1)) / (1 + Real.exp (-1)) := by
  unfold leftInitialMeanWork ChemLean.Kernel.DiscreteEnsemble.ensembleAverage
  rw [Fintype.sum_bool]
  simp [Jarzynski.work, Jarzynski.initial, Jarzynski.ensemble,
    ChemLean.Kernel.DiscreteEnsemble.prob, ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight,
    ChemLean.Kernel.DiscreteEnsemble.partitionFunction]
  field_simp
  ring

/-- Explicit value of the mean work under the tilted distribution. -/
theorem tiltedWorkMean_eq :
    tiltedWorkMean = (2 * Real.exp (-2) - 1) / (1 + Real.exp (-2)) := by
  unfold tiltedWorkMean NPT.nptMeanH
  rw [nptM1_work, nptZ_work]
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp [leftWork, Jarzynski.work, Jarzynski.initial, Jarzynski.ensemble,
    ChemLean.Kernel.DiscreteEnsemble.prob, ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight,
    ChemLean.Kernel.DiscreteEnsemble.partitionFunction]
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have h3 : Real.exp 1 = (Real.exp (-1))⁻¹ := by
    have hneg := Real.exp_neg (1 : ℝ)
    rw [hneg, inv_inv]
  rw [h3, h2]
  field_simp
  ring

/-- Explicit value of the variance of the work under the tilted distribution. -/
theorem tiltedWorkVariance_eq :
    tiltedWorkVariance = 9 * Real.exp (-2) / (1 + Real.exp (-2)) ^ 2 := by
  unfold tiltedWorkVariance NPT.nptVarH NPT.nptSecondMomentH NPT.nptMeanH
  rw [nptM2_work, nptM1_work, nptZ_work]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp [leftWork, Jarzynski.work, Jarzynski.initial, Jarzynski.ensemble,
    ChemLean.Kernel.DiscreteEnsemble.prob, ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight,
    ChemLean.Kernel.DiscreteEnsemble.partitionFunction]
  have h1 : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by
    rw [sq, ← Real.exp_add]; norm_num
  have h3 : Real.exp 1 = (Real.exp (-1))⁻¹ := by
    have hneg := Real.exp_neg (1 : ℝ)
    rw [hneg, inv_inv]
  rw [h3, h2]
  field_simp
  ring

/-- The tilted work variance is strictly positive. -/
theorem tiltedWorkVariance_pos : 0 < tiltedWorkVariance := by
  rw [tiltedWorkVariance_eq]
  positivity

/-- The finite response mean is the mean under the tilted distribution, and it
    differs from the left initial equilibrium mean work.  This is a compatibility
    boundary: the composed identities are not a result-equivalence claim about
    the left initial moments. -/
theorem leftInitialMeanWork_ne_tiltedWorkMean :
    leftInitialMeanWork ≠ tiltedWorkMean := by
  rw [leftInitialMeanWork_eq, tiltedWorkMean_eq]
  have hdiff :
      (2 - Real.exp (-1)) / (1 + Real.exp (-1)) -
        (2 * Real.exp (-2) - 1) / (1 + Real.exp (-2)) =
      3 * (1 - Real.exp (-3)) /
        ((1 + Real.exp (-1)) * (1 + Real.exp (-2))) := by
    have h2 : Real.exp (-2) = (Real.exp (-1)) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    have h3 : Real.exp (-3) = (Real.exp (-1)) ^ 3 := by
      rw [show (-3 : ℝ) = (-1) + (-2) by norm_num, Real.exp_add, h2]
      ring
    rw [h3, h2]
    field_simp
    ring
  have hpos :
      0 < 3 * (1 - Real.exp (-3)) /
        ((1 + Real.exp (-1)) * (1 + Real.exp (-2))) := by
    have hlt : Real.exp (-3) < 1 := by
      rw [Real.exp_lt_one_iff]
      norm_num
    have hpos1 : 0 < 1 - Real.exp (-3) := sub_pos.mpr hlt
    have hd1 : 0 < 1 + Real.exp (-1) := by positivity
    have hd2 : 0 < 1 + Real.exp (-2) := by positivity
    positivity
  intro h
  have hzero :
      (2 - Real.exp (-1)) / (1 + Real.exp (-1)) -
        (2 * Real.exp (-2) - 1) / (1 + Real.exp (-2)) = 0 := by
    rw [h, sub_self]
  rw [hdiff] at hzero
  linarith

end

end ChemRelation
