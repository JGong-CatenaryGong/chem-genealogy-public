/-
  Bridge definitions and candidate-space bookkeeping for the relation
  exploration between

    TH-000220  Vibrational Second-Order Perturbation Theory and Resonant Denominators
    TH-000236  Non-CI Vibronic Relaxation and Franck-Condon-Weighted Nonradiative Rates

  The only scalar shared by the two accepted interfaces is an energy: the left
  VPT2 model supplies vibrational level differences
  `G(v_final) - G(v_initial)`, while the right golden-rule model takes a single
  real energy gap `deltaE` at which its nonnegative broadened densities are
  evaluated.  The explicit candidate bridge B1 identifies these two scalars.

  No force constant, anharmonicity constant, resonance denominator, population,
  overlap, broadening function or rate is identified across the two interfaces.
  In particular, the right interface contains no map from VPT2 data to its
  populations, overlaps or densities, and the left interface contains no rate,
  electronic coupling or Franck-Condon weight.  The definitions below therefore
  only record the candidate scalar bridge and the formal independence checks;
  they do not assert a substantive chemical equivalence.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

noncomputable section

set_option linter.unusedVariables false

/-- Convention record for the comparison.  The left side is in cm⁻¹ and the
    right rate side is in s⁻¹; the candidate bridge is only an energy
    identification and performs no numerical or unit conversion. -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol :=
    "G(v), ω_r, χ_rs, φ, Regular; ΔE, W, k_nr, γ, V, p, θ, F, Φ"
  unit :=
    "left: cm⁻¹ for ω, φ, χ, G and ΔE; right: s⁻¹ for rates, with γ absorbing unit conventions; ΔE an energy"
  reference :=
    "candidate energy-gap bridge only; no thermodynamic reference state and no identification of rates or force constants"

/-- Left VPT2 transition energy between two vibrational levels. -/
def leftTransitionEnergy {N : ℕ} (M : VPT2.VPT2Model N)
    (vInit vFinal : Fin N → ℕ) : ℝ :=
  VPT2.vpt2Energy M vFinal - VPT2.vpt2Energy M vInit

/-- Right golden-rule energy gap. -/
def rightEnergyGap {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : NCVR.GoldenRuleEnvironment ι κ) : ℝ :=
  E.density.deltaE

/-- Explicit candidate bridge B1: the right-hand energy gap is identified with
    a left-hand VPT2 transition energy.  This is a parameter identification,
    not a consequence of either accepted artifact. -/
def GapIdentification {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : VPT2.VPT2Model N) (E : NCVR.GoldenRuleEnvironment ι κ)
    (vInit vFinal : Fin N → ℕ) : Prop :=
  rightEnergyGap E = leftTransitionEnergy M vInit vFinal

/-- A candidate bridge record carrying the VPT2 model, the golden-rule
    environment, the two vibrational levels and the explicit gap equality. -/
structure GapBridge (N : ℕ) (ι κ : Type*) [Fintype ι] [Fintype κ] where
  M : VPT2.VPT2Model N
  E : NCVR.GoldenRuleEnvironment ι κ
  vInit : Fin N → ℕ
  vFinal : Fin N → ℕ
  gap_eq : rightEnergyGap E = leftTransitionEnergy M vInit vFinal

/-- The candidate bridge together with the main applicability hypotheses of
    both sides: left `Regular` and right `γ > 0`, `V ≠ 0`, `W > 0`. -/
def bridgePremise {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B : GapBridge N ι κ) : Prop :=
  VPT2.Regular B.M ∧
  0 < B.E.gamma ∧
  B.E.coupling ≠ 0 ∧
  0 < NCVR.fcWeightedDensity B.E.density

/-- A one-mode VPT2 model with vanishing harmonic wavenumber.  It is used to
    witness that the right-side positivity theorems do not require the left-side
    regularity condition. -/
def nonregularOneMode : VPT2.VPT2Model 1 where
  omega _ := 0
  phi3 _ _ _ := 0
  phi4 _ _ _ _ := 0
  Be _ := 0
  zeta _ _ _ := 0
  G0 := 0
  phi3_swap := by intro r s t; rfl
  phi4_rrss_swap := by intro r s; rfl
  zeta_swap := by intro τ r s; rfl

/-- Concrete zero-density golden-rule environment (`γ = 1`, `V = 1`, `F = 0`).
    It witnesses that a `Regular` VPT2 model need not be accompanied by a
    positive golden-rule rate. -/
def witnessZeroEnv : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1) where
  gamma := 1
  coupling := 1
  density := NCVR.witnessZeroDensity

/-- Diagnostic proposition packaged by `ChemRelation.Result`:

    1. the explicit energy-gap bridge B1 is satisfiable together with both
       sides' main hypotheses;
    2. the right-side positivity theorems do not require left-side `Regular`
       (a non-regular VPT2 model can accompany a positive golden-rule rate);
    3. left-side `Regular` does not force right-side strict positivity;
    4. the right-side rate is not determined by VPT2 data alone;
    5. the left-side zero-point energy is not determined by right-side data alone.

    These are compatibility and independence facts, not a substantive
    equivalence or implication between the two theories. -/
def ResultStatement : Prop :=
  (∃ B : GapBridge 1 (Fin 1) (Fin 1), bridgePremise B) ∧
  (∃ (M : VPT2.VPT2Model 1) (E : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1)),
      ¬ VPT2.Regular M ∧ 0 < NCVR.environmentRate E) ∧
  (∃ (M : VPT2.VPT2Model 1) (E : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1)),
      VPT2.Regular M ∧ NCVR.environmentRate E = 0) ∧
  (∀ (M : VPT2.VPT2Model 1),
      ∃ E₁ E₂ : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1),
        NCVR.environmentRate E₁ ≠ NCVR.environmentRate E₂) ∧
  (∀ (E : NCVR.GoldenRuleEnvironment (Fin 1) (Fin 1)),
      ∃ M₁ M₂ : VPT2.VPT2Model 1,
        VPT2.zeroPointEnergy M₁ ≠ VPT2.zeroPointEnergy M₂)

end

end ChemRelation
