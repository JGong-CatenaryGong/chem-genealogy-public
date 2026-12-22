/-
  Public statements, concrete witnesses and compatibility boundaries for the
  relation package TH-000001 (v3) × TH-000259 (v1).

  Primary declaration: `ChemRelation.Result`.
  Relation kind: `conditionalComposition` with an explicit bridge pair (B1, B2)
  and a shared pair-counting structure.

  The composition never compares an energy, an adiabatic gap or a
  nonadiabaticity with a pair density.  It combines, in one joint clamped-nuclei
  model, the transported `BO` single-surface domain with the `PDEN2`
  pair-density normalization, and it identifies the number of ordered state
  pairs that the single-surface hypothesis has to control with the value of the
  pair-density double integral.
-/
import Proofs
import Mathlib.Tactic.NormNum

namespace ChemRelation

noncomputable section

open MeasureTheory

/-- **Primary relation declaration.**  Under the explicit bridges B1 and B2 and
the `BO` single-surface hypothesis at `(ε, tol)`, the relaxed single-surface
domain holds at `(ε', tol')` (`BO.domain_mono`), the electron pair density of the
clamped-nuclei wavefunction is normalized to `N(N-1)` at every geometry
(`PDEN2.pairDensity_integral_eq`), and the ordered state pairs constrained at each
geometry are counted by `PDEN2.orderedPairCount`, so that their number equals the
value of the pair-density double integral. -/
theorem Result {G X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (n : ℕ) (M : BO.Model G (Fin (n + 2))) (n0 : Fin (n + 2)) {ε tol ε' tol' : ℝ}
    (Ψ : G → (Fin (n + 2) → X) → ℂ)
    (hB1 : wavefunctionBridge μ n Ψ) (hB2 : relevanceBridge M)
    (h : BO.SingleSurface M n0 ε tol) (hp : 0 < ε') (hg : ε' ≤ ε) (ht : tol ≤ tol') :
    wavefunctionBridge μ n Ψ ∧ relevanceBridge M ∧
      ResultStatement μ n M n0 ε' tol' Ψ :=
  ⟨hB1, hB2, result μ n M n0 Ψ hB1 hB2 h hp hg ht⟩

/-! ## Concrete non-empty witness -/

/-- A two-state clamped-nuclei model on two nuclear geometries.  State `0` is the
lowest state; the gap to state `1` is `4` at both geometries, so state `0` lies in
the single-surface domain with `ε = 4` and `tol = 1/8`. -/
def witnessModel : BO.Model (Fin 2) (Fin 2) where
  energy := fun _ s => ⟨if s = 0 then 0 else 4⟩
  repulsion := fun _ => ⟨1⟩
  couplingMagnitude := fun _ _ _ => ⟨1⟩
  mass := ⟨1⟩
  hbar := ⟨1⟩
  relevant := fun _ n m => m ≠ n

/-- The clamped-nuclei wavefunction family of the witness: the accepted
normalized antisymmetric two-electron wavefunction `PDEN2.witnessPsi` on
`Fin 4` with counting measure at every geometry. -/
def witnessFamily : Fin 2 → (Fin 2 → Fin 4) → ℂ := fun _ => PDEN2.witnessPsi

/-- B1 holds for the witness family by the accepted `PDEN2` witness lemmas. -/
lemma witness_wavefunctionBridge :
    wavefunctionBridge (Measure.count : Measure (Fin 4)) 0 witnessFamily :=
  fun _ => ⟨PDEN2.witnessPsi_antisymmetric, PDEN2.witnessPsi_measurable,
    PDEN2.witnessPsi_normalized⟩

/-- B2 holds for the witness model: relevance is exactly `m ≠ n`. -/
lemma witness_relevanceBridge : relevanceBridge witnessModel := fun _ _ _ => Iff.rfl

/-- The adiabatic gap of the witness model from state `0` to any other state. -/
lemma witness_gap (R m : Fin 2) (hne : m ≠ 0) :
    (BO.gap witnessModel R 0 m).val = 4 := by
  rw [BO.gap_eq]
  have hE : (witnessModel.energy R m).val = 4 := by
    show (if m = 0 then (0 : ℝ) else 4) = 4
    simp [hne]
  have hE0 : (witnessModel.energy R 0).val = 0 := by
    show (if (0 : Fin 2) = 0 then (0 : ℝ) else 4) = 0
    simp
  rw [hE, hE0]
  norm_num

/-- The nonadiabaticity of the witness model from state `0` to any other state. -/
lemma witness_eta (R m : Fin 2) (hne : m ≠ 0) :
    BO.eta witnessModel R 0 m = 1 / 8 := by
  rw [BO.eta, witness_gap R m hne]
  show ((1 : ℝ) ^ 2 / (2 * 1)) * (1 : ℝ) ^ 2 / 4 = 1 / 8
  norm_num

/-- State `0` of the witness model lies in the single-surface domain at
`ε = 4`, `tol = 1/8`. -/
theorem witness_singleSurface : BO.SingleSurface witnessModel 0 4 (1 / 8) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro R m _ hne
  rw [witness_gap R m hne, witness_eta R m hne]
  exact ⟨le_rfl, le_rfl⟩

/-- **Non-empty concrete instance of `ChemRelation.Result`.**  Here `G = Fin 2`,
`X = Fin 4` with counting measure, `n = 0` (two electrons), the truncated
manifold has `N = 2` states, `(ε, tol) = (4, 1/8)` and `(ε', tol') = (2, 1)`.
Both bridges are discharged by the accepted endpoint declarations. -/
theorem witness_Result :
    wavefunctionBridge (Measure.count : Measure (Fin 4)) 0 witnessFamily ∧
    relevanceBridge witnessModel ∧
    ResultStatement (Measure.count : Measure (Fin 4)) 0 witnessModel 0 2 1 witnessFamily :=
  Result (Measure.count : Measure (Fin 4)) 0 witnessModel 0 witnessFamily
    witness_wavefunctionBridge witness_relevanceBridge witness_singleSurface
    (by norm_num) (by norm_num) (by norm_num)

/-- Explicit values of the witness: the pair-density double integral is `2`, the
number of constrained ordered state pairs is `2`, each state carries `1`
constraint, and `orderedPairCount 2 = 2`. -/
theorem witness_concrete_values :
    pairDensityIntegral (Measure.count : Measure (Fin 4)) 0 (witnessFamily 0) = 2 ∧
    (constrainedPairs witnessModel 0).card = 2 ∧
    (constrainedStates witnessModel 0 0).card = 1 ∧
    PDEN2.orderedPairCount 2 = 2 := by
  refine ⟨PDEN2.witnessPsi_pairDensity_integral, ?_, ?_, by norm_num [PDEN2.orderedPairCount]⟩
  · rw [constrainedPairs_card witnessModel 0 witness_relevanceBridge]
    norm_num [PDEN2.orderedPairCount]
  · rw [constrainedStates_card witnessModel 0 0 witness_relevanceBridge]

/-! ## Compatibility boundary: the pair-density normalization is insensitive to
the single-surface regime -/

/-- A two-state clamped-nuclei model with an exact crossing at geometry `1`: the
two electronic energies coincide there, so the adiabatic gap vanishes. -/
def crossingModel : BO.Model (Fin 2) (Fin 2) where
  energy := fun R s => ⟨if s = 0 then 0 else if R = 0 then 2 else 0⟩
  repulsion := fun _ => ⟨1⟩
  couplingMagnitude := fun _ _ _ => ⟨1⟩
  mass := ⟨1⟩
  hbar := ⟨1⟩
  relevant := fun _ n m => m ≠ n

/-- The gap of the crossing model vanishes at geometry `1`. -/
lemma crossing_gap_zero : (BO.gap crossingModel 1 0 1).val = 0 := by
  rw [BO.gap_eq]
  show (if (1 : Fin 2) = 0 then (0 : ℝ) else if (1 : Fin 2) = 0 then 2 else 0) -
      (if (0 : Fin 2) = 0 then (0 : ℝ) else if (1 : Fin 2) = 0 then 2 else 0) = 0
  norm_num

/-- No single-surface domain can contain state `0` of the crossing model
(`BO.crossing_excludes`). -/
theorem crossing_not_singleSurface (ε tol : ℝ) :
    ¬ BO.SingleSurface crossingModel 0 ε tol := by
  intro h
  refine BO.crossing_excludes (M := crossingModel) (n := 0) (m := 1) 1 ?_ ?_ crossing_gap_zero h
  · show (1 : Fin 2) ≠ 0
    decide
  · show (1 : Fin 2) ≠ 0
    decide

/-- **Regime insensitivity.**  The `PDEN2` normalization still holds at every
geometry of the crossing model, including the geometry where the `BO` single-
surface hypothesis is impossible.  The right-hand identity is therefore
independent of the left-hand regime condition. -/
theorem crossing_insensitive (ε tol : ℝ) :
    ¬ BO.SingleSurface crossingModel 0 ε tol ∧
    (∀ R : Fin 2, pairDensityIntegral (Measure.count : Measure (Fin 4)) 0 (witnessFamily R)
      = (PDEN2.orderedPairCount 2 : ℝ)) :=
  ⟨crossing_not_singleSurface ε tol,
    fun R => pairDensity_normalized_at (Measure.count : Measure (Fin 4)) 0 witnessFamily
      witness_wavefunctionBridge R⟩

/-- Concrete crossing values: at the crossing geometry the pair-density double
integral is `2` while no single-surface domain exists. -/
theorem crossing_concrete_values :
    ¬ BO.SingleSurface crossingModel 0 4 (1 / 8) ∧
    pairDensityIntegral (Measure.count : Measure (Fin 4)) 0 (witnessFamily 1) = 2 :=
  ⟨crossing_not_singleSurface 4 (1 / 8), PDEN2.witnessPsi_pairDensity_integral⟩

/-! ## Excluded bridge-free implications -/

/-- **Excluded bridge-free left-to-right implication.**  The single-surface
hypothesis alone does not give the pair-density normalization: the zero
wavefunction family is a counterexample, since its pair-density double integral
is `0` and never `N(N-1)`. -/
theorem not_bridgeFree_leftToRight :
    ¬ BridgeFreeLeftToRight (Measure.count : Measure (Fin 4)) 0 witnessModel 0 4 (1 / 8)
        (fun (_ : Fin 2) (_ : Fin 2 → Fin 4) => (0 : ℂ)) := by
  intro h
  have h0 : pairDensityIntegral (Measure.count : Measure (Fin 4)) 0
      ((fun (_ : Fin 2) (_ : Fin 2 → Fin 4) => (0 : ℂ)) 0)
      = (PDEN2.orderedPairCount 2 : ℝ) := h witness_singleSurface 0
  have hz : pairDensityIntegral (Measure.count : Measure (Fin 4)) 0
      ((fun (_ : Fin 2) (_ : Fin 2 → Fin 4) => (0 : ℂ)) 0) = 0 :=
    pairDensityIntegral_zero (Measure.count : Measure (Fin 4)) 0
  linarith [orderedPairCount_cast_pos 0]

/-- **Excluded bridge-free right-to-left implication.**  The pair-density
normalization at every geometry does not give the single-surface hypothesis: the
crossing model with the accepted normalized witness wavefunction is a
counterexample for every `(ε, tol)`. -/
theorem not_bridgeFree_rightToLeft (ε tol : ℝ) :
    ¬ BridgeFreeRightToLeft (Measure.count : Measure (Fin 4)) 0 crossingModel 0 ε tol
        witnessFamily := by
  intro h
  exact crossing_not_singleSurface ε tol
    (h (fun R => pairDensity_normalized_at (Measure.count : Measure (Fin 4)) 0 witnessFamily
      witness_wavefunctionBridge R))

end

end ChemRelation
