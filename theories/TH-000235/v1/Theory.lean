import Definitions
import Statements
import Proofs

/-!
# Conical-Intersection Seam Accessibility in a Compact Confined Domain (TH-000235)

Let `Q` be a topological space and `D ⊆ Q` a compact confined domain.  For
continuous coefficient functions `a, b, d : Q → ℝ`, the artifact defines the
real symmetric two-level Hamiltonian

  `H(q) = [[a q, b q], [b q, d q]]`,

the adiabatic gap `ΔE(q) = sqrt((a q - d q)^2 + 4 (b q)^2)`, and the
conical-intersection seam `C = {q | a q = d q ∧ b q = 0}`.  The main results
are:

* `C = {q | ΔE(q) = 0}` (`CISEAM.seam_eq_zeroSet`);
* `D ∩ C = ∅` iff `ΔE` is pointwise strictly positive on `D`
  (`CISEAM.seam_disjoint_iff_gap_pos`);
* if `D ∩ C = ∅`, compactness of `D` and continuity of `ΔE` give a uniform
  `ε > 0` with `ε ≤ ΔE(q)` for every `q ∈ D`
  (`CISEAM.exists_pos_gap_of_seam_disjoint`);
* no continuous path contained in `D` can meet `C` when `D ∩ C = ∅`
  (`CISEAM.no_path_reaches_seam`);
* if `D ∩ C ≠ ∅`, a zero-gap point inside `D` is accessible
  (`CISEAM.exists_zero_gap_of_inter_nonempty`);
* the two alternatives form a dichotomy for every compact `D`
  (`CISEAM.seam_accessibility_dichotomy`).

This is a static two-level seam-accessibility statement.  It does not derive
nonadiabatic couplings, trajectory flux, nonradiative rates, or the effect of
aggregation on `D`; no such bridge is assumed.
-/
