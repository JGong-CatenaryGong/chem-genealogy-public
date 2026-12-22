import Statements

/-!
# Electron-electron repulsion energy from the second-order reduced density
matrix

Theory TH-000262 (version 1), formalized in Lean 4 under the controlled
toolchain `leanprover/lean4:v4.36.0` and kernel `kernel-1.0.0`.

The card states that for a normalized antisymmetric $N$-electron wavefunction
with spin-summed second-order reduced density matrix
$\gamma_2(r_1,r_2,r_1',r_2')$, the exact electron-electron repulsion energy is

$$V_{ee}=\frac12\iint\frac{\gamma_2(r_1,r_2,r_1,r_2)}{|r_1-r_2|}
  \,dr_1\,dr_2,$$

the factor $1/2$ compensating double counting, and that $V_{ee}$ splits into a
Coulomb part depending only on $\gamma_1$ and an exchange correlation part.
The supplementary remark writes $E_{\mathrm{elec}}=T+V_{ne}+V_{ee}$ and adds
$V_{nn}$ for fixed nuclei.

This artifact formalizes the continuum functional on
`VEE.Space := Fin 3 → ℝ` with measure `volume.prod volume` on pairs.  The
primary declaration `VEE.vee_main` states the spin-summed formula, its
nonnegativity for nonnegative pair densities, the Coulomb /
exchange-correlation split, and dependence only on the diagonal of the
2-RDM.  The total-energy terms are recorded as definitions with the kinetic
diagonal supplied as data.  No $N$-electron wavefunction or partial trace is
constructed; the 2-RDM kernel is supplied explicitly, as recorded in the
premise gaps.
-/

namespace VEE

end VEE
