import Definitions
import Statements
import Proofs

/-!
# Sommerfeld Free-Electron Fermi Sphere and Density of States
(TH-000272, SOMMERFELD)

This artifact formalizes the zero-temperature, three-dimensional, spin-1/2
free-electron gas of the theory card.  The one-electron dispersion is
`ε(k) = ℏ^2 |k|^2/(2m)` (`Sommerfeld.dispersion`), the zero-temperature
occupation is `2` for `|k| ≤ k_F` and `0` outside
(`Sommerfeld.groundStateOccupation`), and the thermodynamic-limit density is
`n = k_F^3/(3π^2)` (`Sommerfeld.numberDensityFromFermiWavevector`).  The Fermi
energy is `E_F = ℏ^2 k_F^2/(2m) = ℏ^2 (3π^2 n)^(2/3)/(2m)`
(`Sommerfeld.fermiEnergy`, `Sommerfeld.fermiEnergyOfDensity`), and the density
of states per unit volume including both spins is

`g(ε) = (1/(2π^2)) (2m/ℏ^2)^(3/2) √ε` for `ε ≥ 0`, `g(ε) = 0` for `ε < 0`

(`Sommerfeld.densityOfStates`).

The main theorem `Sommerfeld.main_sommerfeld` proves the conjunction of the
continuum spin-degenerate state counting per unit volume, the two Fermi-energy
forms, the integral normalization `∫_0^{E_F} g(ε)dε = n`, and the
Fermi-surface identity `g(E_F) = 3n/(2E_F)`.  The square-root density of
states is also obtained by counting the continuum `k`-space states inside the
sphere `|k| ≤ √(2mε)/ℏ`
(`Sommerfeld.stateDensityUpToEnergy_eq_integratedDensityOfStates`), and its
antiderivative has derivative `g` on `ε ≥ 0`
(`Sommerfeld.hasDerivAt_integratedDensityOfStatesFormula`).  The density-form
Fermi wavevector satisfies `(fermiWavevector n)^3 = 3π^2 n`
(`Sommerfeld.fermiWavevector_pow_three`).  The Fermi sphere is proved to be
exactly the energy shell `ε(k) ≤ E_F`
(`Sommerfeld.inFermiSphere_iff_dispersion_le`), and the Fermi energy is the
free-particle energy on the Fermi sphere
(`Sommerfeld.dispersion_eq_fermiEnergy_iff`).

The artifact is restricted to the card's continuum thermodynamic-limit,
noninteracting, quadratic-dispersion, spin-1/2 free-electron model.  It does
not formalize finite-size shell effects, lattice periodicity, electron
interactions, magnetic fields, or finite-temperature corrections, and it does
not concern the finite-temperature chemical-potential expansion.  The
positivity assumptions `m > 0`, `ℏ > 0`, and `k_F > 0` used by the main
theorem are explicit hypotheses; the unit convention is recorded by
`Sommerfeld.sommerfeldConvention`.

中文摘要：本工件形式化理论卡中零温三维自旋 1/2 自由电子气：单电子色散
`ε(k)=ℏ^2|k|^2/(2m)`、零温占据（Fermi 球内双重占据）、热力学极限密度
`n=k_F^3/(3π^2)`、Fermi 能 `E_F=ℏ^2k_F^2/(2m)=ℏ^2(3π^2n)^(2/3)/(2m)`，
以及包含两种自旋的单位体积态密度 `g(ε)`。主定理
`Sommerfeld.main_sommerfeld` 证明态计数、Fermi 能两种形式、积分归一化
`∫_0^{E_F}g(ε)dε=n` 与 `g(E_F)=3n/(2E_F)`。工件不涉及有限尺寸壳层效应、
晶格周期性、电子相互作用、磁场或有限温修正，也不涉及有限温化学势展开。
-/
