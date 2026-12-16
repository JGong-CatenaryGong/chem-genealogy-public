/-
# Stokes–Einstein mobility relation for a spherical particle

**Theory `TH-000192` (`STOKESE`).**  For an isolated rigid sphere of
hydrodynamic radius `a > 0` in a Newtonian fluid of dynamic viscosity
`η > 0` (in `Pa s`), creeping no-slip flow gives the drag magnitude

`F_d = 6 π η a v`   [N]

at speed `v`.  Hence the translational mobility is

`μ_mob = v / F_d = (6 π η a)⁻¹`   [s kg⁻¹].

At absolute temperature `T > 0`, the classical Einstein relation gives

`D = k_B T μ_mob = k_B T / (6 π η a)`   [m² s⁻¹],

with `k_B > 0` Boltzmann's constant taken from the shared kernel record
`ChemLean.Kernel.PhysicalConstants`.  In the overdamped long-time regime, free
three-dimensional diffusion consequently has

`⟨|X_t − X_0|²⟩ = 6 D t = k_B T t / (π η a)`   [m²].

The theory proves the full equation chain (`stokes_mobility_relation`,
`stokes_einstein_relation`), the equivalent product characterization
`D · (6 π η a) = k_B T` (`stokes_einstein_diffusivity_iff`), and the
proportionality laws: `D` is directly proportional to `T` with constant
`k_B/(6 π η a)` and inversely proportional to `η a` with constant
`k_B T/(6 π)` (`stokes_einstein_scaling_laws`), together with strict
monotonicity in `T` and antitonicity in `η a`.  Kernel `Dimension` identities
in `Proofs/Dimensions.lean` check the SI dimensions `Pa s`, `s kg⁻¹`,
`m² s⁻¹`, and `m²`.

## Model assumptions (from the theory card)

The relation assumes a dilute suspension, continuum low-Reynolds-number Stokes
flow, a no-slip spherical boundary, and the diffusive rather than ballistic time
regime.  Slip boundary conditions, confinement, non-Newtonian response, particle
interactions, rotational diffusion, and transient fluid inertia require modified
coefficients or other dynamical models; they are outside this formalization.

Primary declaration: `ChemLean.STOKESE.stokes_einstein_relation`.
-/
import Statements

namespace ChemLean.STOKESE

open ChemLean.Kernel

noncomputable section

/-- **Assembled Stokes–Einstein theorem.**  For any admissible model `M`,
speed `v > 0`, and time `t > 0`:

* `v / F_d = μ_mob = (6 π η a)⁻¹`;
* `D = k_B T/(6 π η a)` and `D · (6 π η a) = k_B T`;
* `⟨|X_t − X_0|²⟩ = 6 D t = k_B T t/(π η a)`;
* `D` is directly proportional to `T` and inversely proportional to `η a`. -/
theorem main (M : System) {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    v / dragForce M.a M.eta v = mobility M.a M.eta ∧
      diffusivity M.kB M.T M.a M.eta = einsteinDiffusivity M.kB M.T M.a M.eta ∧
      diffusivity M.kB M.T M.a M.eta * stokesCoefficient M.a M.eta = M.kB * M.T ∧
      meanSquaredDisplacement (diffusivity M.kB M.T M.a M.eta) t =
        einsteinMsd M.kB M.T M.a M.eta t ∧
      DirectlyProportionalInTemperature M.kB M.a M.eta ∧
      InverselyProportionalInEtaA M.kB M.T := by
  have hmob := mobility_eq_speed_div_drag M.ha M.heta (ne_of_gt hv)
  have hrel := stokes_einstein_relation M ht
  exact ⟨hmob, hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2⟩

end

end ChemLean.STOKESE