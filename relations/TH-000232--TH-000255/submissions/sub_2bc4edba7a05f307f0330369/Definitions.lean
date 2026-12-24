import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# TH-000232 × TH-000255: bridge definitions

Candidate space:

* left theory `TH-000232` (`PHOTONQY.*`): one homogeneous prompt emitting state
  with population `N(t) = N0 * exp(-(kr + knr) * t)`, `N0 > 0`, `kr > 0`,
  `knr ≥ 0`, total decay rate `λ = kr + knr > 0`, lifetime `τ = λ⁻¹`, and
  photon-counting quantum yield `Φ = kr / λ = kr * τ`;
* right theory `TH-000255` (`AIEHET.*`): a finite heterogeneous local-decay
  model `M : DecayModel ι` with `w_i > 0`, `∑ w_i = 1`, `λ_i ≥ 0`, normalized
  emission `I(t) = ∑ w_i exp(-λ_i t)` and curvature invariant
  `I''(0) I(0) - (I'(0))² = Var_w(λ) ≥ 0` (strict iff two rates differ).

The bridge premises below are all stated inside the two accepted interfaces;
their status (discharged / convention / explicit_hypothesis / excluded) is
determined in `Proofs.lean`.
-/

namespace ChemRelation

open scoped BigOperators

/-- The singleton-environment right model induced by valid left parameters:
    `ι = Unit`, `w = 1`, `λ = kr + knr = PHOTONQY.totalRate kr knr`. -/
def singletonModel {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 ≤ knr) :
    AIEHET.DecayModel Unit where
  w := fun _ => 1
  w_pos := by intro i; norm_num
  w_sum := by simp
  rate := fun _ => PHOTONQY.totalRate kr knr
  rate_nonneg := by
    intro i
    exact le_of_lt (PHOTONQY.totalRate_pos hkr hknr)

/-- **Bridge premise B1 (convention).** Normalized decay-trace identification:
    the left normalized population `N(t)/N0` (with `N(0) = N0 > 0`) is the
    right normalized emission `I(t)` (with `I(0) = 1`), and the left total rate
    `kr + knr` is the right local rate `λ`; time in seconds and rates in s⁻¹. -/
def bridgePremise_normalization : Prop :=
  ∀ (N0 kr knr : ℝ), 0 < N0 → 0 < kr → 0 ≤ knr →
    ∃ (M : AIEHET.DecayModel Unit),
      AIEHET.emission M 0 = 1 ∧
      (∀ t : ℝ, AIEHET.emission M t = PHOTONQY.population N0 kr knr t / N0) ∧
      AIEHET.meanRate M = PHOTONQY.totalRate kr knr

/-- **Bridge premise B2 (discharged).** Homogeneous embedding: under the
    singleton identification the right curvature invariant vanishes, the left
    lifetime is the reciprocal of the right mean rate, and the left
    photon-counting quantum yield equals `kr / meanRate M`. -/
def bridgePremise_homogeneousEmbedding : Prop :=
  ∀ (N0 kr knr : ℝ), 0 < N0 → 0 < kr → 0 ≤ knr →
    ∃ (M : AIEHET.DecayModel Unit),
      AIEHET.curvatureInvariant M = 0 ∧
      PHOTONQY.lifetime kr knr = (AIEHET.meanRate M)⁻¹ ∧
      PHOTONQY.quantumYield N0 kr knr = kr / AIEHET.meanRate M

/-- **Bridge premise B3 (explicit hypothesis for the reverse direction).**
    Every right model with vanishing curvature invariant and strictly positive
    mean rate is reproduced by a left single-state model with `kr > 0`,
    `knr ≥ 0`. The condition `0 < meanRate M` is an explicit additional
    hypothesis, since the right model also allows the zero-rate homogeneous
    case `λ_i = 0` which the left model (`kr > 0`) cannot represent. -/
def bridgePremise_reverseHomogeneous : Prop :=
  ∀ {ι : Type} [Fintype ι] (M : AIEHET.DecayModel ι),
    AIEHET.curvatureInvariant M = 0 → 0 < AIEHET.meanRate M →
    ∃ (kr knr : ℝ), 0 < kr ∧ 0 ≤ knr ∧
      PHOTONQY.totalRate kr knr = AIEHET.meanRate M ∧
      (∀ t : ℝ, AIEHET.emission M t = PHOTONQY.population 1 kr knr t)

/-- **Bridge premise B4 (excluded candidate).** A right model with strictly
    positive curvature invariant can be reproduced by a left single-state
    normalized population. Refuted by the right's `witnessHeterogeneous`. -/
def bridgePremise_heterogeneousCollapsesToSingle : Prop :=
  ∀ {ι : Type} [Fintype ι] (M : AIEHET.DecayModel ι),
    0 < AIEHET.curvatureInvariant M →
    ∃ (N0 kr knr : ℝ), 0 < N0 ∧ 0 < kr ∧ 0 ≤ knr ∧
      ∀ t : ℝ, AIEHET.emission M t = PHOTONQY.population N0 kr knr t / N0

/-- **Bridge premise B5 (excluded candidate).** Every local environment allows
    a radiative / nonradiative split `λ_i = kr_i + knr_i` with `kr_i > 0`,
    `knr_i ≥ 0`, so that the right emission trace decomposes into left
    single-state population factors. Refuted by any right model with a
    zero-rate environment (such as `AIEHET.witnessHeterogeneous`). -/
def bridgePremise_localRadiativeSplit : Prop :=
  ∀ {ι : Type} [Fintype ι] (M : AIEHET.DecayModel ι),
    ∃ (kr : ι → ℝ),
      (∀ i, 0 < kr i) ∧
      (∀ i, 0 ≤ M.rate i - kr i) ∧
      (∀ t : ℝ, AIEHET.emission M t =
        ∑ i : ι, M.w i * PHOTONQY.population 1 (kr i) (M.rate i - kr i) t)

end ChemRelation
