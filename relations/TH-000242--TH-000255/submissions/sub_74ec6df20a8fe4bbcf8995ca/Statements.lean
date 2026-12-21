import Definitions

/-!
# ChemRelation — statements

The relation is a `distinguishability` result with a degenerate embedding:
the ESIPT normal-state survival is exactly the homogeneous one-environment
AIEHET trace, whose curvature variance is zero, while the tautomer radiative
transient normalized by its photon count starts at zero and cannot equal any
AIEHET normalized emission trace (which starts at one).
-/

noncomputable section

namespace ChemRelation

open ESIPT AIEHET

/-- The normal-state ESIPT survival is a homogeneous one-environment AIEHET
trace with rate `Γ = k_N + k_PT`. -/
def normalEmbeddingStatement : Prop :=
  ∀ (p : ESIPT.Params) (N0 : ℝ), N0 ≠ 0 → ∀ t : ℝ,
    AIEHET.emission (normalModel p) t = ESIPT.normalPop p N0 t / N0

/-- The normal-state homogeneous trace has zero curvature variance and is not
strictly heterogeneous. -/
def normalCurvatureZeroStatement : Prop :=
  ∀ p : ESIPT.Params,
    AIEHET.curvatureInvariant (normalModel p) = 0 ∧
      ¬ 0 < AIEHET.curvatureInvariant (normalModel p)

/-- The normalized tautomer radiative trace is zero at `t = 0`. -/
def tautomerNormalizationZeroStatement : Prop :=
  ∀ (p : ESIPT.Params) (N0 k_r : ℝ), 0 < N0 → 0 < k_r →
    normalizedTautomerEmission p N0 k_r 0 = 0

/-- The normalized tautomer trace is a signed difference of two exponentials. -/
def tautomerSignedExpansionStatement : Prop :=
  ∀ (p : ESIPT.Params) (N0 k_r : ℝ), 0 < N0 → 0 < k_r → ESIPT.Γ p ≠ p.k_T →
    ∀ t : ℝ,
      normalizedTautomerEmission p N0 k_r t =
        (k_r * N0 * p.k_PT / (ESIPT.Γ p - p.k_T) /
            ESIPT.photonCount p N0 k_r) *
          (Real.exp (-(p.k_T * t)) - Real.exp (-(ESIPT.Γ p * t)))

/-- No normalized AIEHET positive-mixture emission equals the normalized ESIPT
tautomer radiative trace. -/
def tautomerNoPositiveMixtureStatement : Prop :=
  ∀ (p : ESIPT.Params) (N0 k_r : ℝ), 0 < N0 → 0 < k_r →
    ∀ {ι : Type} [Fintype ι] (M : AIEHET.DecayModel ι),
      normalizedTautomerEmission p N0 k_r ≠ AIEHET.emission M

/-- Composite relation result. -/
def ResultStatement : Prop :=
  normalEmbeddingStatement ∧ normalCurvatureZeroStatement ∧
    tautomerNormalizationZeroStatement ∧ tautomerSignedExpansionStatement ∧
    tautomerNoPositiveMixtureStatement

/-- Concrete witness at ESIPT `witnessParams`, `N0=1`, `k_r=1/2`: the normal
trace is a normalized homogeneous AIEHET emission with zero curvature variance,
the tautomer photon count is `1/4`, its normalized trace is zero at `t=0`, and
it cannot equal the normal homogeneous emission. -/
def witnessStatement : Prop :=
  AIEHET.emission (normalModel ESIPT.witnessParams) 0 = 1 ∧
  AIEHET.curvatureInvariant (normalModel ESIPT.witnessParams) = 0 ∧
  ¬ 0 < AIEHET.curvatureInvariant (normalModel ESIPT.witnessParams) ∧
  ESIPT.photonCount ESIPT.witnessParams 1 (1 / 2) = 1 / 4 ∧
  normalizedTautomerEmission ESIPT.witnessParams 1 (1 / 2) 0 = 0 ∧
  normalizedTautomerEmission ESIPT.witnessParams 1 (1 / 2) ≠
    AIEHET.emission (normalModel ESIPT.witnessParams)

end ChemRelation
