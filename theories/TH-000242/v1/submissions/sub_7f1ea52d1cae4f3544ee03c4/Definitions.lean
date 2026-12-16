import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# ESIPT two-state population network: definitions (TH-000242)

This file defines the irreversible two-state excited-state intramolecular
proton-transfer (ESIPT) population network used in the theory card.  `N(t)`
is the normal-form excited-state population, `T(t)` the tautomer excited-state
population, and `k_N`, `k_PT`, `k_T` are the normal-state loss, irreversible
proton-transfer, and tautomer-loss first-order rate constants, respectively.
All rates are positive.  The integrated tautomer branch yield is
`ESIPT.branchYield p = k_PT / (k_N + k_PT)`.  The tautomer radiative rate
`k_r` (the card's `k_{T,r}`) is supplied explicitly to the photon-count
definition, with the physical bounds stated in the theorems that use it.

Units: populations are treated as dimensionless real amounts (the initial
normal population is `N0`); the first-order rate constants carry units of
inverse time (`s⁻¹`).  The shared kernel `QuantityConvention` from
`ChemLean.Kernel.Units` records this convention.
-/

namespace ESIPT

open ChemLean.Kernel

noncomputable section

/-- Positive first-order rate constants of the irreversible two-state ESIPT
network.  `k_N` is the normal-state loss rate, `k_PT` the irreversible
proton-transfer rate, and `k_T` the tautomer loss rate. -/
structure Params where
  k_N : ℝ
  k_PT : ℝ
  k_T : ℝ
  hN : 0 < k_N
  hPT : 0 < k_PT
  hT : 0 < k_T

/-- Total first-order loss rate of the normal excited state,
\[
\Gamma = k_N + k_{PT}.
\] -/
def Γ (p : Params) : ℝ := p.k_N + p.k_PT

/-- Integrated tautomer branch yield, `Y_T = k_PT / (k_N + k_PT)`. -/
def branchYield (p : Params) : ℝ := p.k_PT / Γ p

/-- Normal-form excited-state population at time `t`,
`N(t) = N0 * exp(-(k_N + k_PT) * t)`. -/
def normalPop (p : Params) (N0 t : ℝ) : ℝ :=
  N0 * Real.exp (-(Γ p * t))

/-- Tautomer excited-state population at time `t` for `Γ ≠ k_T`,
`T(t) = N0 * k_PT * (exp(-k_T t) - exp(-Γ t)) / (Γ - k_T)`.  The
definition uses Lean's totalized division; the theorem statements using it
carry the explicit hypothesis `Γ ≠ k_T`. -/
def tautomerPop (p : Params) (N0 t : ℝ) : ℝ :=
  N0 * p.k_PT * (Real.exp (-(p.k_T * t)) - Real.exp (-(Γ p * t))) / (Γ p - p.k_T)

/-- Total tautomer emitted-photon count from the card,
`N_{γ,T} = (k_r / k_T) * N0 * Y_T`, where `k_r` is the tautomer radiative
rate (the card's `k_{T,r}`). -/
def photonCount (p : Params) (N0 k_r : ℝ) : ℝ :=
  (k_r / p.k_T) * N0 * branchYield p

/-- Units and population convention, reusing the kernel convention record. -/
def networkConvention : QuantityConvention where
  symbol := "N(t), T(t); k_N, k_PT, k_T; k_r"
  unit := "dimensionless population; s⁻¹ for rates"
  reference := "irreversible two-state excited-state population network"

/-- Unpacking lemma for the positivity assumptions carried by `Params`. -/
theorem Params.rate_pos (p : Params) : 0 < p.k_N ∧ 0 < p.k_PT ∧ 0 < p.k_T :=
  ⟨p.hN, p.hPT, p.hT⟩

/-- `Γ` is positive for every parameter record. -/
theorem Γ_pos (p : Params) : 0 < Γ p :=
  add_pos p.hN p.hPT

/-- The branch yield is strictly positive. -/
theorem branchYield_pos (p : Params) : 0 < branchYield p :=
  div_pos p.hPT (Γ_pos p)

/-- The branch yield is strictly less than one, because the normal-state loss
channel is present. -/
theorem branchYield_lt_one (p : Params) : branchYield p < 1 := by
  unfold branchYield Γ
  rw [div_lt_one (add_pos p.hN p.hPT)]
  linarith [p.hN]

/-- The branch yield is the normal-loss complement: `1 - Y_T = k_N / Γ`. -/
theorem branchYield_compl (p : Params) :
    1 - branchYield p = p.k_N / Γ p := by
  have hΓ : Γ p ≠ 0 := ne_of_gt (Γ_pos p)
  unfold branchYield
  field_simp [hΓ]
  unfold Γ
  ring

end

end ESIPT
