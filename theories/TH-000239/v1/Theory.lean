import Definitions
import Statements
import Proofs

/-!
# Dynamic Excimer Formation and Delayed Long-Wavelength Emission (TH-000239)

This artifact formalizes the irreversible two-state dynamic-excimer population
model. With excited monomer `N_M(t)`, excimer `N_D(t)`, constant ground-state
monomer concentration `[M]`, effective formation rate `kfM = k_f[M]`, monomer
loss `kM`, excimer loss `kD`, and `Γ = kM + kfM`, the model equations are

  `N_M' = -(kM + kfM) N_M`,   `N_D' = kfM N_M - kD N_D`,
  `N_M(0) = N_0`,              `N_D(0) = 0`.

Main declarations:

* `EXCIMERKIN.excimer_solution_nondegenerate`: for `Γ ≠ kD`, any solution is
  `N_M(t) = N_0 exp(-Γ t)` and
  `N_D(t) = N_0 kfM (exp(-kD t) - exp(-Γ t))/(Γ - kD)`.
* `EXCIMERKIN.excimer_solution_degenerate`: for `Γ = kD`, any solution is
  `N_M(t) = N_0 exp(-Γ t)` and `N_D(t) = N_0 kfM t exp(-Γ t)`.
* `EXCIMERKIN.excimer_unique_maximum`: when `N_0, kM, kfM, kD > 0` and
  `Γ ≠ kD`, `N_D` has a unique global maximum at
  `t_max = ln(Γ/kD)/(Γ - kD) > 0` with vanishing derivative there.
* `EXCIMERKIN.excimer_delayed_onset_nondegenerate` and
  `EXCIMERKIN.excimer_delayed_onset_degenerate`: `N_D(0) = 0` and
  `N_D'(0) = N_0 kfM`, establishing delayed formation rather than prompt
  initial population.
* `EXCIMERKIN.dynamic_excimer_kinetics`: bundled primary theorem covering both
  the nondegenerate and degenerate cases, existence and uniqueness of
  solutions, the unique maximum, and delayed onset.

The formalization is restricted to the card's irreversible reduced model;
reverse dissociation, diffusion transients, spectral overlap, and prompt dimer
emission are outside its scope.
-/
