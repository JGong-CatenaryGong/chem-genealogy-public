import Definitions

/-!
# ChemRelation — statements
-/

namespace ChemRelation

open scoped BigOperators

/-- Abstract shared fact: a two-channel balanced exchange admits a linear invariant
`P₁ + P₂`. -/
def commonInvariantStatement : Prop :=
  ∀ (P1 P2 R : MANLEY.Profile),
    twoChannelBalance P1 P2 R → ∀ a b : ℝ, P1 a + P2 a = P1 b + P2 b

/-- RABI instance: `P_e` and `P_g = 1 − P_e` satisfy the two-channel balance with
exchange rate `rabiExchangeRate`, and `P_e + P_g ≡ 1`. -/
def rabiBalanceStatement : Prop :=
  ∀ (Delta Omega : ℝ),
    twoChannelBalance (fun t => RABI.excitedProbability Delta Omega t)
      (fun t => groundProbability Delta Omega t)
      (fun t => rabiExchangeRate Delta Omega t) ∧
    (∀ t : ℝ, RABI.excitedProbability Delta Omega t + groundProbability Delta Omega t = 1)

/-- MANLEY instance: the coupled-wave relations make the three invariant
combinations stationary at every `z`. -/
def manleyBalanceStatement : Prop :=
  ∀ (P1 P2 P3 R : MANLEY.Profile), MANLEY.coupledWaveRelations P1 P2 P3 R →
    ∀ z : ℝ, HasDerivAt (MANLEY.invSumF P1 P3) 0 z ∧
      HasDerivAt (MANLEY.invSumF P2 P3) 0 z ∧
      HasDerivAt (MANLEY.invDiffF P1 P2) 0 z

/-- MANLEY invariants are constant along propagation. -/
def manleyInvariantStatement : Prop :=
  ∀ (P1 P2 P3 R : MANLEY.Profile), MANLEY.coupledWaveRelations P1 P2 P3 R →
    ∀ a b : ℝ, MANLEY.invSumF P1 P3 a = MANLEY.invSumF P1 P3 b ∧
      MANLEY.invSumF P2 P3 a = MANLEY.invSumF P2 P3 b ∧
      MANLEY.invDiffF P1 P2 a = MANLEY.invDiffF P1 P2 b

/-- MANLEY total-intensity conservation requires frequency matching `ω₃ = ω₁ + ω₂`. -/
def manleyEnergyStatement : Prop :=
  ∀ (hbar w1 w2 w3 : ℝ) (P1 P2 P3 R : MANLEY.Profile),
    MANLEY.coupledWaveRelations P1 P2 P3 R → w3 = w1 + w2 → hbar ≠ 0 →
    ∀ a b : ℝ,
      MANLEY.totalIntensity hbar w1 w2 w3 P1 P2 P3 a =
        MANLEY.totalIntensity hbar w1 w2 w3 P1 P2 P3 b

/-- RABI transfer bound and resonant full inversion. -/
def rabiTransferBoundStatement : Prop :=
  (∀ (Delta Omega : ℝ), 0 < Delta ^ 2 + Omega ^ 2 → RABI.transferAmplitude Delta Omega ≤ 1) ∧
  (∀ (Omega : ℝ), 0 < Omega → RABI.excitedProbability 0 Omega (Real.pi / Omega) = 1)

/-- RABI periodicity of the excited-state probability. -/
def rabiPeriodStatement : Prop :=
  ∀ (Delta Omega t : ℝ), RABI.generalizedRabiFrequency Delta Omega ≠ 0 →
    RABI.excitedProbability Delta Omega
        (t + 2 * Real.pi / RABI.generalizedRabiFrequency Delta Omega) =
      RABI.excitedProbability Delta Omega t

/-- The invariants are nontrivial: the individual components really change.
On the RABI side the resonant excited probability runs from `0` to `1`; on the
MANLEY side the test profiles `z ↦ z`, `z ↦ z`, `z ↦ −z` satisfy the coupled-wave
relations with constant slope `1`, their combination `Φ₁ + Φ₃` is constant while the
first profile changes. -/
def nontrivialExchangeStatement : Prop :=
  RABI.excitedProbability 0 1 Real.pi = 1 ∧
  RABI.excitedProbability 0 1 0 = 0 ∧
  MANLEY.coupledWaveRelations (fun z : ℝ => z) (fun z : ℝ => z) (fun z : ℝ => -z)
      (fun _ => 1) ∧
  (∀ a b : ℝ, MANLEY.invSumF (fun z : ℝ => z) (fun z : ℝ => -z) a =
    MANLEY.invSumF (fun z : ℝ => z) (fun z : ℝ => -z) b) ∧
  (0 : ℝ) ≠ 1

/-- Composite relation result. -/
def ResultStatement : Prop :=
  commonInvariantStatement ∧ rabiBalanceStatement ∧ manleyBalanceStatement ∧
  manleyInvariantStatement ∧ manleyEnergyStatement ∧ rabiTransferBoundStatement ∧
  rabiPeriodStatement ∧ nontrivialExchangeStatement

/-- Non-empty concrete witness. -/
def witnessStatement : Prop :=
  (∀ t : ℝ, RABI.excitedProbability 0 1 t + groundProbability 0 1 t = 1) ∧
  RABI.excitedProbability 0 1 0 = 0 ∧
  RABI.excitedProbability 0 1 Real.pi = 1 ∧
  RABI.transferAmplitude 0 1 = 1 ∧
  (∀ a b : ℝ, MANLEY.invSumF (fun z : ℝ => z) (fun z : ℝ => -z) a =
    MANLEY.invSumF (fun z : ℝ => z) (fun z : ℝ => -z) b)

end ChemRelation
