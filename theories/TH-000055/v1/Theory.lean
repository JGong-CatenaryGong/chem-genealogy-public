/-
  Theory TH-000055 — Hückel Molecular-Orbital Theory (HMO)
  Root module of the formalization artifact.

  Theory Card (statement_en):
  For the π electrons of a planar conjugated hydrocarbon, Hückel theory
  solves the LCAO secular equations with the approximations
  $$H_{ii} = \alpha,\qquad H_{ij} = \beta\ (i,j\ \text{bonded}),\qquad
    H_{ij} = 0\ \text{otherwise},\qquad S_{ij} = \delta_{ij},$$
  so the π energies follow from
  $$\det\left(H_{ij} - E\,\delta_{ij}\right) = 0.$$
  For a three-carbon chain the determinant with entries $\alpha - E$ and
  $\beta$ gives
  $$E = \alpha + \sqrt{2}\beta,\qquad E = \alpha,\qquad E = \alpha - \sqrt{2}\beta.$$
  The total π energy is the sum over occupied orbitals, and the delocalization
  energy is measured relative to localized ethylene-like π bonds.

  Modules:
  * `Definitions` — zero-overlap overlap matrix, Hückel Hamiltonian
    $H_{ii} = \alpha$, $H_{ij} = \beta$ on bonds, the secular determinant,
    the LCAO secular equations $(H - E\,\mathbf{1})c = 0$, the
    three-carbon-chain model with its coefficient vectors, total π energy,
    occupation and the localized ethylene-like reference energy.
  * `Statements` — the equivalence between the vanishing secular determinant
    and a nontrivial LCAO solution; the reported secular determinant and
    three-carbon-chain spectrum (unconditional); the orbital ordering under
    $\beta < 0$; the total π energy and delocalization energy; and the
    required non-triviality checks.
  * `Proofs.Chain3Analysis` — derived consistency checks: explicit matrix
    form, explicit eigenvector solutions of the LCAO equations, the reported
    energies satisfy the secular equation, sum and product of the orbital
    energies match the trace and determinant, and the delocalization energy
    is negative for the standard convention $\beta < 0$.

  Scope notes: the card states no sign convention for $\beta$ and no explicit
  orbital-filling rule; these are not smuggled into the main spectrum theorem.
  The conditional filling/ordering and sign results carry explicit hypotheses
  and are documented in report.json (premise_gap). No physical bridging
  premises are invented.

  Toolchain: leanprover/lean4:v4.17.0, mathlib v4.17.0.
-/
import Mathlib
import Definitions
import Statements
import Proofs
