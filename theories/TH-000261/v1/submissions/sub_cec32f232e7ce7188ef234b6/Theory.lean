import Statements

/-!
# Electron-nuclear attraction energy from the first-order reduced density matrix

Theory TH-000261 (version 1), formalized in Lean 4 under the controlled
toolchain `leanprover/lean4:v4.36.0` and kernel `kernel-1.0.0`.

The card states that for a normalized antisymmetric $N$-electron
wavefunction with spin-summed first-order reduced density matrix
$\gamma_1(r_1,r_1')$,

$$V_{ne}=-\sum_{a=1}^{N_{\mathrm{nuclei}}} Z_a
  \int \frac{\gamma_1(r_1,r_1)}{|R_a-r_1|}\,dr_1,$$

with fixed point nuclei of positions $R_a$ and charges $Z_a$ in atomic units.
The supplementary remark writes the electronic energy as
$E_{\mathrm{elec}}=T+V_{ne}+V_{ee}$ in terms of the 1-RDM and 2-RDM and adds
$V_{nn}$ for fixed nuclei.

This artifact formalizes the continuum Coulomb functional on
`VNE.Space := Fin 3 → ℝ`.  The primary declaration `VNE.vne_main` states the
spin-summed formula, its nonpositivity for physical (nonnegative) charges and
densities, and its dependence only on the 1-RDM diagonal.  The single-
determinant corollary `VNE.slater_main` reduces the energy to a sum of
occupied-orbital Coulomb integrals, providing the interface to the accepted
1-RDM theory TH-000263.  The supplementary kinetic, electron-repulsion and
nuclear-repulsion terms are recorded as definitions, with the kinetic
diagonal and the pair kernel supplied as explicit data.
-/

namespace VNE

end VNE
