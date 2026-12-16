import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — First-order kinetics (TH-000183) vs Lindemann mechanism (TH-000184)

The left endpoint gives the integrated first-order law
`C(t) = C₀ e^{−kt}`, its uniqueness, the half-life `t_{1/2} = ln 2 / k` and the
half-life shift law for a time-independent rate constant `k > 0`.

The right endpoint gives the steady-state Lindemann product rate
`v = k_uni([M]) [A]` with `k_uni([M]) = k₁k₂[M]/(k₋₁[M]+k₂) > 0`, and the
high-pressure limit `k_uni([M]) → k∞ = k₁k₂/k₋₁` as `[M] → ∞`.

This file supplies the bridge objects: the Lindemann rate coefficient at fixed
collision-partner concentration `[M]` (`lindRate`), the resulting first-order
half-life (`lindHalfLife`), the high-pressure rate constant (`highPressureRate`)
and the reactant trajectory `lindConc` (the first-order exponential with rate
constant `lindRate`).
-/

namespace ChemRelation

open Filter
open scoped Topology

/-- First-order rate constant delivered by the Lindemann steady state at fixed
collision-partner concentration `[M]`: `k_uni([M])`. -/
noncomputable def lindRate (mech : LINDEMANN.LindemannMechanism) (M : ℝ) : ℝ :=
  LINDEMANN.effectiveRateCoefficient mech M

/-- First-order half-life at fixed `[M]`: `t_{1/2} = ln 2 / k_uni([M])`
(reusing `FIRSTORDER.halfLife`, hence the kernel convention). -/
noncomputable def lindHalfLife (mech : LINDEMANN.LindemannMechanism) (M : ℝ) : ℝ :=
  FIRSTORDER.halfLife (lindRate mech M)

/-- High-pressure first-order rate constant `k∞ = k₁ k₂ / k₋₁`. -/
noncomputable def highPressureRate (mech : LINDEMANN.LindemannMechanism) : ℝ :=
  mech.k1 * mech.k2 / mech.km1

/-- Lindemann reactant trajectory at fixed `[M]`, defined as the first-order
exponential solution with rate constant `k_uni([M])`. -/
noncomputable def lindConc (mech : LINDEMANN.LindemannMechanism) (M C0 t : ℝ) : ℝ :=
  FIRSTORDER.conc C0 (lindRate mech M) t

end ChemRelation
