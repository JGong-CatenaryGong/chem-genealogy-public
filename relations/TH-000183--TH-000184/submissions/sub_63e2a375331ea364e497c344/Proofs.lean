import Statements

set_option linter.unusedVariables false

/-!
# ChemRelation — proofs
-/

namespace ChemRelation

open Filter
open scoped Topology

/-! ## Reuse of the Lindemann steady-state rate law -/

theorem steadyState_rate (mech : LINDEMANN.LindemannMechanism) (A : ℝ) (M : ℝ) (hM : 0 < M) :
    LINDEMANN.productRate mech A M = lindRate mech M * A :=
  LINDEMANN.productRate_eq_effectiveRateCoefficient mech A hM

theorem rate_pos (mech : LINDEMANN.LindemannMechanism) (M : ℝ) (hM : 0 < M) :
    0 < lindRate mech M :=
  LINDEMANN.effectiveRateCoefficient_pos mech hM

theorem rate_lt_highPressure (mech : LINDEMANN.LindemannMechanism) (M : ℝ) (hM : 0 < M) :
    lindRate mech M < highPressureRate mech := by
  set a : ℝ := mech.k1 * mech.k2 * M
  set b : ℝ := mech.km1 * M
  set c : ℝ := mech.k2
  have ha : 0 < a := by
    rw [show a = mech.k1 * mech.k2 * M from rfl]
    exact mul_pos (mul_pos mech.k1_pos mech.k2_pos) hM
  have hb : 0 < b := by
    rw [show b = mech.km1 * M from rfl]
    exact mul_pos mech.km1_pos hM
  have hc : 0 < c := mech.k2_pos
  have hbc : b + c = mech.km1 * M + mech.k2 := by
    rw [show b = mech.km1 * M from rfl, show c = mech.k2 from rfl]
  have hgoal : lindRate mech M = a / (b + c) := by
    unfold lindRate LINDEMANN.effectiveRateCoefficient
    rw [show a = mech.k1 * mech.k2 * M from rfl, hbc]
  have hh : highPressureRate mech = a / b := by
    unfold highPressureRate
    rw [show a = mech.k1 * mech.k2 * M from rfl, show b = mech.km1 * M from rfl]
    field_simp [mech.km1_pos.ne', hM.ne']
  rw [hgoal, hh, lt_div_iff₀ hb]
  have h1 : a / (b + c) * b = a * b / (b + c) := by ring
  rw [h1, div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos ha hc]

/-! ## Composition with the first-order integrated law -/

theorem consumption_ode (mech : LINDEMANN.LindemannMechanism) (M : ℝ) (hM : 0 < M) (C0 : ℝ) :
    (∀ t : ℝ, HasDerivAt (fun t => lindConc mech M C0 t)
      (-(LINDEMANN.productRate mech (lindConc mech M C0 t) M)) t) ∧
    lindConc mech M C0 0 = C0 := by
  constructor
  · intro t
    have hd : HasDerivAt (fun t : ℝ => lindConc mech M C0 t)
        (-(lindRate mech M * lindConc mech M C0 t)) t :=
      FIRSTORDER.conc_hasDerivAt C0 (lindRate mech M) t
    rw [steadyState_rate mech (lindConc mech M C0 t) M hM]
    exact hd
  · unfold lindConc FIRSTORDER.conc
    simp

theorem lindemann_unique (mech : LINDEMANN.LindemannMechanism) (M : ℝ) (hM : 0 < M)
    (f : ℝ → ℝ) (C0 : ℝ)
    (hf : ∀ t : ℝ, HasDerivAt f (-(LINDEMANN.productRate mech (f t) M)) t)
    (hf0 : f 0 = C0) :
    ∀ t : ℝ, f t = lindConc mech M C0 t := by
  have hf' : ∀ t : ℝ, HasDerivAt f (-(lindRate mech M * f t)) t := by
    intro s
    have h := hf s
    rw [steadyState_rate mech (f s) M hM] at h
    exact h
  intro t
  exact FIRSTORDER.uniqueness f hf' hf0 t

theorem halfLife_shift (mech : LINDEMANN.LindemannMechanism) (M : ℝ) (hM : 0 < M)
    (C0 : ℝ) (hC0 : C0 ≠ 0) (t0 : ℝ) :
    lindConc mech M C0 (t0 + lindHalfLife mech M) = lindConc mech M C0 t0 / 2 :=
  FIRSTORDER.half_life_shift (rate_pos mech M hM) hC0 t0

/-! ## High-pressure limit of the first-order half-life -/

theorem halfLife_limit (mech : LINDEMANN.LindemannMechanism) :
    Tendsto (fun M : ℝ => lindHalfLife mech M) atTop
      (𝓝 (FIRSTORDER.halfLife (highPressureRate mech))) := by
  have hk : Tendsto (fun M : ℝ => LINDEMANN.effectiveRateCoefficient mech M) atTop
      (𝓝 (highPressureRate mech)) :=
    LINDEMANN.effectiveRateCoefficient_highPressure mech
  have hkne : highPressureRate mech ≠ 0 :=
    ne_of_gt (LINDEMANN.highPressureLimit_pos mech)
  have hdiv : Tendsto
      (fun M : ℝ => Real.log 2 / LINDEMANN.effectiveRateCoefficient mech M) atTop
      (𝓝 (Real.log 2 / highPressureRate mech)) :=
    (tendsto_const_nhds (x := Real.log 2)).div hk hkne
  have h1 : (fun M : ℝ => lindHalfLife mech M)
      = fun M : ℝ => Real.log 2 / LINDEMANN.effectiveRateCoefficient mech M := by
    funext M
    unfold lindHalfLife lindRate FIRSTORDER.halfLife
      ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife
    rfl
  have h2 : FIRSTORDER.halfLife (highPressureRate mech) = Real.log 2 / highPressureRate mech := rfl
  rw [h1, h2]
  exact hdiv

/-! ## The effective coefficient is not constant in `[M]` -/

theorem rate_not_constant (mech : LINDEMANN.LindemannMechanism) :
    ∃ M1 M2 : ℝ, 0 < M1 ∧ M1 < M2 ∧ lindRate mech M1 < lindRate mech M2 := by
  refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
  have hmono := LINDEMANN.effectiveRateCoefficient_strictMonoOn mech
  exact hmono (show (1 : ℝ) ∈ Set.Ioi 0 from by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 from by norm_num) (by norm_num)

/-! ## Composite result -/

theorem Result : ResultStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro mech A M hM
    exact steadyState_rate mech A M hM
  · intro mech M hM
    exact rate_pos mech M hM
  · intro mech M hM
    exact rate_lt_highPressure mech M hM
  · intro mech M hM C0
    exact consumption_ode mech M hM C0
  · intro mech M hM f C0 hf hf0
    exact lindemann_unique mech M hM f C0 hf hf0
  · intro mech M hM C0 hC0 t0
    exact halfLife_shift mech M hM C0 hC0 t0
  · intro mech
    exact halfLife_limit mech
  · intro mech
    exact rate_not_constant mech

/-! ## Concrete witness on the benchmark mechanism -/

theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact LINDEMANN.benchmark_effectiveRateCoefficient_one
  · unfold highPressureRate LINDEMANN.benchmarkMechanism
    norm_num
  · unfold lindConc FIRSTORDER.conc
    simp
  · have h := halfLife_shift LINDEMANN.benchmarkMechanism 1 (by norm_num) 4 (by norm_num) 0
    rw [h]
    unfold lindConc FIRSTORDER.conc
    norm_num

end ChemRelation
