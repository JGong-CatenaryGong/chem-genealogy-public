import Definitions
import Statements
import Proofs

/-!
# Excited-State Intramolecular Proton Transfer Population and Isotope-Dependent Yield (TH-000242)

This theory formalizes an irreversible two-state excited-state
intramolecular proton-transfer (ESIPT) population network.  The normal
excited-state population `N` and tautomer population `T` satisfy

$$
\dot N = -(k_N + k_{PT}) N,\qquad
\dot T = k_{PT} N - k_T T,
$$

with `N(0) = N0 > 0`, `T(0) = 0`, and positive first-order rates
`k_N, k_{PT}, k_T`.  The integrated tautomer branch yield is
`Y_T = k_{PT}/(k_N + k_{PT})`.  When `Γ = k_N + k_{PT} ≠ k_T`, the
tautomer population is

$$
T(t) = \frac{N_0 k_{PT}}{Γ - k_T}\left(e^{-k_T t} - e^{-Γ t}\right),
$$

which starts at zero, is strictly positive at positive times, has a
positive initial formation rate, and decays to zero as `t → ∞`.  If the
tautomer radiative rate is `k_r` with `0 ≤ k_r ≤ k_T`, the total
emitted-photon count is `N_{γ,T} = (k_r/k_T) N_0 Y_T`, obtained as the
time integral of the radiative flux `k_r T(t)`.  For two isotopologues
sharing `k_N` and `k_T`, `k_{PT,H} > k_{PT,D}` implies
`Y_{T,H} > Y_{T,D}`.

Main declarations: `ESIPT.integrated_yield_and_photon_count`,
`ESIPT.isotope_branchYield`, `ESIPT.population_ode`,
`ESIPT.tautomerPop_formation_then_decay`,
`ESIPT.branchYield_pos`, `ESIPT.branchYield_lt_one`.

Scope: irreversible proton transfer only.  Reverse proton transfer,
ground-state equilibria, multiple tautomers, and aggregation-induced
changes to `k_N` or `k_T` are outside this formalization and would
require additional premises.
-/
