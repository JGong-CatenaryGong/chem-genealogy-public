/-
  ChemLean relation task — proofs.

  Main declaration: `ChemRelation.Result`, proved at the end of this file.

  Every proof below is closed: no `sorry`, no `admit`, no project-specific
  axiom, no `native_decide`, no `unsafe`.  The only non-derived inputs are the
  two accepted interfaces (`Proofs/LeftInterface.lean`,
  `Proofs/RightInterface.lean`), whose declarations are copied verbatim, and the
  bridge premises `ParallelDipoles` / `SharedRelaxation`, which are carried as
  explicit hypotheses of every composition theorem (never as axioms).
-/
import Statements

namespace ChemRelation

/-! ### The left sum rule is exactly its canonical-commutator premise -/

/-- (L) Pointwise form of `CanonicalEquivalence`.  The direction `⇐` is the
    left card's own theorem `TRK.trk_sum_rule`; the direction `⇒` is the
    algebra of `TRK.trkSum_eq` plus `mₑ ≠ 0`. -/
theorem canonicalEquivalencePointwise (M : TwoLevelEmitter)
    (hme : M.me ≠ 0) (hh : M.hbarSq ≠ 0) :
    totalStrength M = 1 ↔ TRK.CanonicalCommutator M.me M.hbarSq M.E M.x 0 := by
  constructor
  · intro h
    have h1 : 2 * M.me * TRK.dipoleWeight M.E M.x 0 / M.hbarSq = 1 := by
      simpa only [totalStrength, TRK.trkSum_eq] using h
    have h2 : 2 * M.me * TRK.dipoleWeight M.E M.x 0 = M.hbarSq := by
      have h1' := h1
      field_simp at h1'
      linarith
    show TRK.doubleCommutatorDiag M.E M.x 0 = M.hbarSq / M.me
    unfold TRK.doubleCommutatorDiag
    rw [eq_div_iff hme]
    linarith
  · intro hc
    have h := TRK.trk_sum_rule (me := M.me) (hbarSq := M.hbarSq) M.E M.x 0 hme hh hc
    simpa only [totalStrength] using h

/-- (L) The sum rule is exactly the canonical double-commutator hypothesis in the
    finite two-level model. -/
theorem canonicalEquivalence : CanonicalEquivalence := canonicalEquivalencePointwise

/-! ### The single line carries the whole strength -/

/-- (L) In the two-level model the `k = 0` term of the oscillator-strength sum
    vanishes identically, so the total strength is the strength of the single
    `0 → 1` line. -/
theorem sumKernel_two_level (M : TwoLevelEmitter) :
    TRK.dipoleWeight M.E M.x 0 = (M.E 1 - M.E 0) * M.x 1 0 ^ 2 := by
  unfold TRK.dipoleWeight
  rw [Fin.sum_univ_two]
  simp

/-- (L) `trkSum` and the single-line strength differ by the vanishing `k = 0`
    term. -/
theorem totalStrength_eq_lineStrength (M : TwoLevelEmitter) :
    totalStrength M = 2 * M.me * TRK.dipoleWeight M.E M.x 0 / M.hbarSq
      ∧ lineStrength M = 2 * M.me * TRK.dipoleWeight M.E M.x 0 / M.hbarSq := by
  constructor
  · show TRK.trkSum M.me M.hbarSq M.E M.x 0 = _
    rw [TRK.trkSum_eq]
  · unfold lineStrength TRK.oscillatorStrength
    rw [sumKernel_two_level M]

/-- (L) Saturation puts the whole strength on the single line.  The `k = 0`
    summand of `∑ₖ f k 0` is zero because `E 0 - E 0 = 0`. -/
theorem lineSaturatesPointwise (M : TwoLevelEmitter) (h : Saturated M) :
    totalStrength M = 1 ∧ lineStrength M = 1 := by
  have h1 : totalStrength M = 1 := by
    show TRK.trkSum M.me M.hbarSq M.E M.x 0 = 1
    exact TRK.Card.card_trk_sum_rule (me := M.me) (hbarSq := M.hbarSq)
      (E := M.E) (x := M.x) (n := 0) h.1 h.2.1 h.2.2
  have h2 : lineStrength M = 1 := by
    rw [(totalStrength_eq_lineStrength M).2, ← (totalStrength_eq_lineStrength M).1]
    exact h1
  exact ⟨h1, h2⟩

/-- (L) Global form of `LineSaturates`. -/
theorem lineSaturates : LineSaturates := lineSaturatesPointwise

/-! ### The right-hand orientation input at `β = 0` -/

/-- (R) `r₀(0) = 2/5`: parallel absorption and emission dipoles give the maximal
    fundamental anisotropy. -/
theorem r0_zero : ANISO.r0 0 = 2 / 5 := by
  unfold ANISO.r0
  norm_num

/-- (R) `r₀(π/2) = −1/5`: orthogonal dipoles give the minimal value. -/
theorem r0_perp : ANISO.r0 (Real.pi / 2) = -(1 / 5) := by
  unfold ANISO.r0
  rw [Real.cos_pi_div_two]
  norm_num

/-- (R) `r₀` is a function of the orientation alone; the parallel case fixes
    `r₀ = 2/5`. -/
theorem fundamentalAnisotropy_parallel (M : TwoLevelEmitter) (h : ParallelDipoles M) :
    fundamentalAnisotropy M = 2 / 5 := by
  unfold fundamentalAnisotropy
  rw [h]
  exact r0_zero

/-! ### Conditional composition -/

/-- (L, R) **Conditional composition**.  On one and the same two-level emitter,
    the left sum rule and the right Perrin law hold simultaneously once the
    dipoles are parallel (BP1) and the relaxation data are shared and physical
    (BP2). -/
theorem composedPrediction : ComposedPrediction := by
  intro M hsat hpar htime
  obtain ⟨htau, htheta, hI0⟩ := htime
  obtain ⟨h1, h2⟩ := lineSaturatesPointwise M hsat
  have hr0 : fundamentalAnisotropy M = 2 / 5 := fundamentalAnisotropy_parallel M hpar
  have hr0' : ANISO.r0 M.beta = 2 / 5 := hr0
  have han : steadyAnisotropy M = (2 / 5) / (1 + M.tau / M.theta) := by
    unfold steadyAnisotropy
    rw [ANISO.steady_perrin M.I0 M.tau (ANISO.r0 M.beta) M.theta htau htheta hI0]
    rw [hr0']
    have ht : 0 < M.tau + M.theta := by positivity
    have hd : 0 < 1 + M.tau / M.theta := by positivity
    field_simp
    ring
  exact ⟨h1, h2, hr0, han⟩

/-- (L, R) The composed anisotropy never exceeds `2/5`: rotational diffusion can
    only depolarise. -/
theorem composedBound : ComposedBound := by
  intro M hsat hpar htime
  obtain ⟨-, -, -, han⟩ := composedPrediction M hsat hpar htime
  obtain ⟨htau, htheta, hI0⟩ := htime
  rw [han]
  have hd : 0 < 1 + M.tau / M.theta := by positivity
  constructor
  · exact div_pos (by norm_num) hd
  · rw [div_le_iff₀ hd]
    have hr : 0 < M.tau / M.theta := by positivity
    nlinarith

/-- (L, R) Rigid-emitter regime limit: `θ → ∞` drives the composed anisotropy to
    `r₀ = 2/5`.  The proof rewrites to the closed Perrin form on the eventually
    positive half-line and evaluates the elementary limit
    `(2/5) θ/(τ+θ) → 2/5`. -/
theorem rigidLimit : RigidLimit := by
  intro M hsat hpar hI0 htau
  have hr0 : fundamentalAnisotropy M = 2 / 5 := fundamentalAnisotropy_parallel M hpar
  have hfun : (fun theta : ℝ => steadyAnisotropyAt M theta)
      =ᶠ[Filter.atTop] fun theta : ℝ => (2 / 5) * theta / (M.tau + theta) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with theta htheta
    unfold steadyAnisotropyAt
    rw [ANISO.steady_perrin M.I0 M.tau (ANISO.r0 M.beta) theta htau htheta hI0]
    unfold fundamentalAnisotropy at hr0
    rw [hr0]
  have h1 : Filter.Tendsto (fun theta : ℝ => M.tau / theta) Filter.atTop (nhds 0) := by
    have := (tendsto_const_nhds (x := M.tau) (f := Filter.atTop)).mul
      tendsto_inv_atTop_zero
    simpa [div_eq_mul_inv] using this
  have h2 : Filter.Tendsto (fun theta : ℝ => 1 + M.tau / theta) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)) (f := Filter.atTop)).add h1
  have h3 : Filter.Tendsto (fun theta : ℝ => (1 + M.tau / theta)⁻¹)
      Filter.atTop (nhds (1 : ℝ)) := by
    simpa using h2.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have h4 : Filter.Tendsto (fun theta : ℝ => (2 / 5) * (1 + M.tau / theta)⁻¹)
      Filter.atTop (nhds ((2 / 5) * 1)) :=
    (tendsto_const_nhds (x := (2 / 5 : ℝ)) (f := Filter.atTop)).mul h3
  have h5 : Filter.Tendsto (fun theta : ℝ => (2 / 5) * theta / (M.tau + theta))
      Filter.atTop (nhds (2 / 5)) := by
    rw [show (2 / 5 : ℝ) * 1 = 2 / 5 from mul_one _] at h4
    refine Filter.Tendsto.congr' ?_ h4
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with theta htheta
    field_simp
    ring
  exact Filter.Tendsto.congr' hfun.symm h5

/-! ### The bridge is not removable: independence in both directions -/

/-- The composite witness emitter is saturated. -/
theorem saturatedWitness : Saturated wEmitter := by
  refine ⟨by norm_num [wEmitter], by norm_num [wEmitter], ?_⟩
  show TRK.CanonicalCommutator 1 8 wE wX 0
  unfold TRK.CanonicalCommutator TRK.doubleCommutatorDiag TRK.dipoleWeight
  rw [Fin.sum_univ_two]
  simp [wE, wX]
  norm_num

/-- The truncated emitter (diagonal-only position matrix) has zero total strength:
    no off-diagonal contribution, no sum rule. -/
theorem truncatedStrengthZero : totalStrength wEmitterTruncated = 0 := by
  show TRK.trkSum 1 8 wE wZero 0 = 0
  unfold TRK.trkSum TRK.oscillatorStrength
  rw [Fin.sum_univ_two]
  simp [wE, wZero]

/-- (Bridge BP1, magnitude part — discharged) Hermiticity of the position matrix
    makes absorption and emission share one and the same real matrix element:
    `x 1 0 = x 0 1`.  This is all the left interface says about the orientation
    of the shared dipole; the angular identification `β = 0`
    (`ChemRelation.ParallelDipoles`) is the residual bridge assumption. -/
theorem sharedTransitionElement (M : TwoLevelEmitter) (h : HermitianData M) :
    M.x 1 0 = M.x 0 1 :=
  (h 1 0).symm

/-- The witness emitter's position matrix is hermitian, so it discharges the
    matrix-element part of BP1. -/
theorem hermitianWitness : HermitianData wEmitter := by
  intro k n
  fin_cases k <;> fin_cases n <;> simp [wEmitter, wX]

/-- The witness emitter satisfies BP2 (`τ = 1 > 0`, `θ = 4 > 0`, `I₀ = 1 ≠ 0`). -/
theorem sharedTimesWitness : SharedRelaxation wEmitter :=
  ⟨by norm_num [wEmitter], by norm_num [wEmitter], by norm_num [wEmitter]⟩

/-- (Bridge necessity) The left law does not determine the right one. -/
theorem bridgeNecessary : BridgeNecessary := by
  have hsat : Saturated wEmitter := saturatedWitness
  have h1 : totalStrength wEmitter = 1 := (lineSaturatesPointwise wEmitter hsat).1
  have h2 : totalStrength wEmitterPerp = 1 := by
    have heq : totalStrength wEmitterPerp = totalStrength wEmitter := rfl
    rw [heq, h1]
  have h3 : fundamentalAnisotropy wEmitter = 2 / 5 := by
    unfold fundamentalAnisotropy
    exact r0_zero
  have h4 : fundamentalAnisotropy wEmitterPerp = -(1 / 5) := by
    unfold fundamentalAnisotropy
    exact r0_perp
  refine ⟨?_, h1, h2, ?_⟩
  · refine ⟨rfl, rfl, rfl, rfl⟩
  · rw [h3, h4]
    norm_num

/-- (Reverse independence) The right law does not determine the left one. -/
theorem anisotropyBlindToSumRule : AnisotropyBlindToSumRule := by
  have hsat : Saturated wEmitter := saturatedWitness
  have h1 : totalStrength wEmitter = 1 := (lineSaturatesPointwise wEmitter hsat).1
  have h2 : totalStrength wEmitterTruncated = 0 := truncatedStrengthZero
  have h3 : fundamentalAnisotropy wEmitter = fundamentalAnisotropy wEmitterTruncated := rfl
  refine ⟨?_, h3, h1, h2, by norm_num⟩
  · refine ⟨rfl, rfl, rfl, rfl⟩

/-! ### The concrete non-empty witness -/

/-- The composite emitter realises both packages' canonical numerical witnesses
    at once. -/
theorem combinedWitness : CombinedWitness := by
  have hsat : Saturated wEmitter := saturatedWitness
  have hherm : HermitianData wEmitter := hermitianWitness
  have hpar : ParallelDipoles wEmitter := rfl
  have htime : SharedRelaxation wEmitter := sharedTimesWitness
  obtain ⟨h1, h2⟩ := lineSaturatesPointwise wEmitter hsat
  have h3 : fundamentalAnisotropy wEmitter = 2 / 5 := by
    unfold fundamentalAnisotropy
    exact r0_zero
  have h4 : steadyAnisotropy wEmitter = 8 / 25 := by
    obtain ⟨-, -, -, han⟩ := composedPrediction wEmitter hsat hpar htime
    rw [han]
    norm_num [wEmitter]
  exact ⟨hsat, hherm, hpar, htime, h1, h2, h3, h4, by norm_num⟩

/-! ### Main declaration -/

/-- **Primary declaration** of the relation task: the conjunction of the left
    canonical equivalence, the left single-line saturation, the conditional
    composition, its bound, the rigid limit, the two independence statements and
    the concrete witness. -/
theorem Result : ResultStatement :=
  ⟨canonicalEquivalence, lineSaturates, composedPrediction, composedBound,
    rigidLimit, bridgeNecessary, anisotropyBlindToSumRule, combinedWitness⟩

end ChemRelation
