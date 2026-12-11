import Definitions

/-!
# Statements

This file records the propositions that are proved in `Proofs.lean`.  The
human-facing theorem names used in the manifest live in `Proofs.lean`; these
`Prop`-valued definitions make the logical shape of each statement explicit.
-/

noncomputable section

open Filter MeasureTheory intervalIntegral
open scoped Topology

namespace HENRY

/-- Henry's law in the mole-fraction volatility convention: for every positive
`H_v`, the exact linear pressure `H_v x_B` has ratio `H_v` in the dilute limit. -/
def henryLawStatement : Prop :=
  ∀ Hv : ℝ, 0 < Hv →
    Tendsto (fun x : ℝ => henryPressure Hv x / x) (𝓝[>] 0) (𝓝 Hv)

/-- Any `HenryModel` has its stated dilute ratio limit. -/
def henryModelStatement : Prop :=
  ∀ H : HenryModel,
    Tendsto (fun x : ℝ => H.partialPressure x / x) (𝓝[>] 0) (𝓝 H.Hv)

/-- The pressure integral form of the osmotic relation following from equal
solvent chemical potentials across the membrane. -/
def osmoticIntegralStatement : Prop :=
  ∀ M : OsmoticModel,
    (∫ q in M.p..M.p + M.Pi, M.Vm q) =
      -M.R * M.T * Real.log (1 - M.x)

/-- The constant-molar-volume (van 't Hoff) form. -/
def osmoticConstVolumeStatement : Prop :=
  ∀ (M : OsmoticModel) (V : ℝ), IsConstantMolarVolume M V →
    M.Pi * V = -M.R * M.T * Real.log (1 - M.x)

/-- Positivity of the osmotic pressure for a nondegenerate solute fraction. -/
def osmoticPressurePosStatement : Prop :=
  ∀ (M : OsmoticModel) (V : ℝ), IsConstantMolarVolume M V →
    0 < M.x → 0 < M.Pi

/-- The dilute-solution limit: the ratio of the logarithmic osmotic pressure to
the van 't Hoff first-order expression `c R T` tends to one. -/
def osmoticDiluteLimitStatement : Prop :=
  ∀ (V R T : ℝ), 0 < V → 0 < R → 0 < T →
    Tendsto
      (fun x : ℝ =>
        (-R * T * Real.log (1 - x) / V) / ((x / V) * R * T))
      (𝓝[>] 0) (𝓝 1)

end HENRY
