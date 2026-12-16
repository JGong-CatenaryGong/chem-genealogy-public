/-
  Definitions for TH-000236 (NCVR): Non-CI Vibronic Relaxation and
  Franck–Condon-Weighted Nonradiative Rates.

  Weak-coupling golden-rule model:
    k_nr = γ |V|² W,
    W = ∑_{μ,ν} p_μ |θ_{μν}|² F_{μν}(ΔE),
  with finite vibronic index sets, populations p_μ ≥ 0, vibrational overlaps
  θ_{μν}, and nonnegative broadened final-state densities F_{μν}.
  The model structure carries no conical-intersection coordinate or trajectory.
-/
import ChemLean.Kernel.Units
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

noncomputable section

open scoped BigOperators

namespace NCVR

/-- Squared modulus for a real-valued amplitude or overlap: `absSq x = x^2`. -/
def absSq (x : ℝ) : ℝ := x ^ 2

/-- Static data of the weak-coupling golden-rule vibronic model.

    `population i` is the initial vibronic population `p_i ≥ 0`, `overlap i j`
    is the vibrational overlap `θ_{ij}`, and `density i j deltaE` is the
    nonnegative broadened final-state density `F_{ij}(ΔE)` evaluated at the
    energy gap `deltaE`. The structure contains no conical-intersection
    coordinate, coupling or trajectory datum. -/
structure VibronicDensity (ι κ : Type*) [Fintype ι] [Fintype κ] where
  deltaE : ℝ
  population : ι → ℝ
  population_nonneg : ∀ i, 0 ≤ population i
  overlap : ι → κ → ℝ
  density : ι → κ → ℝ → ℝ
  density_nonneg_at : ∀ i j, 0 ≤ density i j deltaE

/-- Franck–Condon-weighted final-state density
    `W = ∑_{μ,ν} p_μ |θ_{μν}|² F_{μν}(ΔE)`. -/
noncomputable def fcWeightedDensity {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : VibronicDensity ι κ) : ℝ :=
  ∑ i : ι, ∑ j : κ,
    M.population i * absSq (M.overlap i j) * M.density i j M.deltaE

/-- Weak-coupling golden-rule nonradiative rate `k_nr = γ |V|² W`. -/
def nonradiativeRate (gamma V W : ℝ) : ℝ :=
  gamma * absSq V * W

/-- Fluorescence quantum yield of competing radiative and nonradiative
    channels, `Φ = k_r / (k_r + k_nr)`. -/
noncomputable def quantumYield (kr knr : ℝ) : ℝ :=
  kr / (kr + knr)

/-- A golden-rule environment packages the stated prefactor `gamma`, the
    electronic coupling `V`, and a Franck–Condon density model. -/
structure GoldenRuleEnvironment (ι κ : Type*) [Fintype ι] [Fintype κ] where
  gamma : ℝ
  coupling : ℝ
  density : VibronicDensity ι κ

/-- Nonradiative rate of a golden-rule environment:
    `environmentRate E = gamma |V|² W`. -/
noncomputable def environmentRate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : GoldenRuleEnvironment ι κ) : ℝ :=
  nonradiativeRate E.gamma E.coupling (fcWeightedDensity E.density)

/-- Quantum yield of a golden-rule environment for a shared radiative rate
    `kr`: `environmentYield E kr = k_r / (k_r + k_nr)`. -/
noncomputable def environmentYield {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : GoldenRuleEnvironment ι κ) (kr : ℝ) : ℝ :=
  quantumYield kr (environmentRate E)

/-- Unit and reference-state convention for the weak-coupling non-CI vibronic
    relaxation model. -/
def ncvrConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "k_nr, γ, V, W, θ, p, F, ΔE, k_r, Φ"
  unit := "coherent units: rates k_nr and k_r in s⁻¹; γ is the stated constant prefactor absorbing ℏ and unit conventions; θ and p dimensionless; ΔE an energy; F(ΔE) a nonnegative broadened density of final vibronic states per unit energy"
  reference := "weak-coupling golden-rule vibronic model with no conical-intersection coordinate or trajectory; no thermodynamic reference state"

end NCVR
