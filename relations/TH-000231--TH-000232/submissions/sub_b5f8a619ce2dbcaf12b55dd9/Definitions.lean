/-
  Relation artifact — bridge definitions and symbol mapping.

  Task: formal relation between

  * TH-000231, Measurement-Corrected Operational Definition of
    Aggregation-Induced Emission (left, namespace `AIEOBS`), version 1,
    submission `sub_23acdcba703224aaa40d37ef`; and
  * TH-000232, Photon-Counting Quantum Yield of a Single Prompt Emitting
    State (right, namespace `PHOTONQY`), version 1, submission
    `sub_f0e9b14af6e063dd9a1c63b4`.

  The bridge identifies the left theory's primitive corrected photoluminescence
  quantum yield `AIEOBS.MeasurementModel.Phi s` with the right theory's
  photon-counting quantum yield `PHOTONQY.quantumYield` of a single homogeneous
  prompt emitting state.  This is not derivable from either theory alone: the
  left card takes `Phi s` as a positive primitive below one, while the right
  card computes its quantum yield from a kinetic rate model.  The equality is
  therefore retained as an explicit hypothesis in `RateRealization`, and no
  claim is made about the left measurement fields `B`, `g`, `I` or about the
  aggregation mechanism.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- **Bridge data for one state.**  A single homogeneous prompt emitting state
in the sense of TH-000232: initial excited-state population `N0`, radiative
rate `kr` and total nonradiative rate `knr`, with the right theory's
positivity hypotheses `N0 > 0`, `kr > 0` and `knr ≥ 0` carried explicitly. -/
structure PromptState where
  N0 : ℝ
  kr : ℝ
  knr : ℝ
  N0_pos : 0 < N0
  kr_pos : 0 < kr
  knr_nonneg : 0 ≤ knr

namespace PromptState

/-- The right theory's photon-counting quantum yield for this state:
`Φ = N_γ / N_0`. -/
noncomputable def yield (p : PromptState) : ℝ :=
  PHOTONQY.quantumYield p.N0 p.kr p.knr

/-- The right theory's lifetime `τ = (kr + knr)⁻¹`. -/
noncomputable def lifetime (p : PromptState) : ℝ :=
  PHOTONQY.lifetime p.kr p.knr

/-- The rate-ratio form of the yield, `kr / (kr + knr)`, which the right
theory proves equal to `yield` (see `PromptState.yield_eq_rateRatio`). -/
noncomputable def rateRatio (p : PromptState) : ℝ :=
  p.kr / (p.kr + p.knr)

/-- The right theory's `kr·τ` form of the yield. -/
noncomputable def rateMulLifetime (p : PromptState) : ℝ :=
  p.kr * p.lifetime

end PromptState

/-- **Bridge B1 (symbol identification and kinetic realization).**  For every
left acquisition state `s ∈ {ref, agg}` there is a right-theory single prompt
emitting state `state s`, and the left corrected quantum yield `M.Phi s`
equals that state's photon-counting yield `(state s).yield`.

The field `yield_eq` is an explicit hypothesis of the bridge, not a theorem of
either theory: the left card supplies `Phi` as primitive data while the right
card derives its yield from rates. -/
structure RateRealization (M : AIEOBS.MeasurementModel) where
  state : AIEOBS.State → PromptState
  yield_eq : ∀ s, M.Phi s = (state s).yield

/-- Transport a rate realization along an equality of the left corrected
yields.  This records that the right theory sees only `Phi`, not the left
measurement fields `B`, `g`, `I`. -/
noncomputable def RateRealization.transport {M M' : AIEOBS.MeasurementModel}
    (R : RateRealization M) (hPhi : ∀ s, M'.Phi s = M.Phi s) :
    RateRealization M' where
  state := R.state
  yield_eq := fun s => by
    rw [hPhi s]
    exact R.yield_eq s

/-- **Bridge B2 (count normalization, optional).**  The left absorbed-excitation
photon count `B s` equals the right initial excited-state population `N0` of
the realizing prompt state.  This is the standard linear one-photon-excitation
normalization (one absorbed photon prepares one initially excited state); it is
not a theorem of either card and is kept as an explicit hypothesis.  It is not
required by `ChemRelation.Result`, but together with B1 it makes the left
observed signal literally the right photon count weighted by the measurement
factor. -/
structure CountBridge (M : AIEOBS.MeasurementModel) (R : RateRealization M) where
  B_eq_N0 : ∀ s, M.B s = (R.state s).N0

end ChemRelation
