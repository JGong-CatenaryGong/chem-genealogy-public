/-
Entry module for TH-000061, "Slater–Condon Rules" (Slater–Condon 规则).

Layers:
* `Definitions` — occupation-number determinants in canonical increasing
  orbital order, the ladder monomials `oneStep`/`twoStep` with their fermionic
  phases, the matrix-element functional `me`/`mePhased`, the excitation
  determinants `exc1`/`exc2`, the antisymmetrized integral `wbar`, and the
  kernel convention record.
* `Statements` — the elementary support lemmas: which basis determinants a
  one- or two-body monomial can reach, and the resulting orbital-removal
  identities.
* `Proofs` — the four Slater–Condon rules (diagonal, one substitution, two
  substitutions, vanishing for three or more), the antisymmetry lemmas for the
  ladder phases, and the bundled main theorem `SCOND.slater_condon`.

The model is the occupation-number (second-quantized) matrix-element calculus
over an orthonormal spin-orbital set with a fixed orbital order and phase
convention; it does not model spatial integrals, basis truncation or
correlation effects.
-/
import Definitions
import Statements
import Proofs
