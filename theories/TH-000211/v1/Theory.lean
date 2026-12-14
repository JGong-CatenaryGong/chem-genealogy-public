/-
  ChemLean — Landé spin–orbit interval rule (TH-000211).

  朗德自旋–轨道能级间隔规则。

  Landé's interval rule states that within one Russell–Saunders term the separation of
  adjacent fine-structure levels is proportional to the larger total angular momentum:

      E_{J} - E_{J-1} = A J.

  The card derives it from the first-order spin–orbit perturbation
  $H_{SO}=A\,\mathbf L\cdot\mathbf S$ in the coupled angular-momentum basis
  $\mathbf J=\mathbf L+\mathbf S$, using
  $2\,\mathbf L\cdot\mathbf S=J^2-L^2-S^2$, which yields
  $$E_J=E_0+\frac A2\left[J(J+1)-L(L+1)-S(S+1)\right].$$

  Model (`Definitions.lean`): a `ChemLean.Lande.TermData` is one Russell–Saunders term
  with fixed $L,S\ge 0$; the allowed total angular momenta are
  $J_n=|L-S|+n$ with `AllowedLevel` ($J_n\le L+S$). The spin–orbit coefficient `A` and
  the unperturbed term energy `E0` are real numbers in joules, and levels are
  `ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.energy`, so all energies carry the
  SI energy dimension. The first-order level is also packaged as the shared kernel
  record `ChemLean.Kernel.PerturbationInterface` with vanishing second-order term.

  Main results (`Statements.lean`):

  * `ChemLean.Lande.lande_interval_rule` — primary theorem: for every adjacent allowed
    pair with $J_{n+1}>|L-S|$, $E_{J_{n+1}}-E_{J_n}=A\,J_{n+1}$; the real-`J` form
    $E_J-E_{J-1}=A\,J$ is `lande_interval_rule_real`;
  * `lande_second_difference` — consecutive splittings differ by `A`;
  * `lande_interval_ratio`, `lande_intervals_proportional` — splittings are proportional
    to the larger $J$;
  * `lande_splitting_recovers_A` — an adjacent splitting determines `A`;
  * `lande_interval_pos_iff`, `lande_monotone_of_pos`, `lande_antitone_of_neg`,
    `lande_order_reversal` — the sign of `A` fixes the sign of the splittings and
    reverses the level order when `A` changes sign;
  * `lande_level_difference` — level differences are independent of $L,S,E_0$;
  * `lande_E0_shift`, `lande_interval_linear_in_A` — shift and scaling behaviour;
  * `lande_allowed_iff` — the allowed ladder is $J=|L-S|,\dots,L+S$;
  * `lande_spin_orbit_energy_from_operator` — scalar bridge from
    $2\,\mathbf L\cdot\mathbf S=J^2-L^2-S^2$ to the energy formula;
  * `lande_levelEnergy_eq_first_order` — agreement with the kernel perturbation record.

  Operator identity (`Proofs/Operator.lean`): `ChemLean.Lande.OpTriple.two_dot_eq` and
  `ChemLean.Lande.CoupledTriples.two_dot_eq` prove
  $2\,\mathbf L\cdot\mathbf S=J^2-L^2-S^2$ in an associative ring for two componentwise
  commuting angular-momentum triples.

  Concrete non-triviality checks (`Proofs/Examples.lean`): carbon $^3P$ levels and
  splittings; a half-integer-spin term; negative and zero coupling; a quadratic
  correction that breaks proportionality; a non-diagonal commuting matrix witness for
  the operator identity and a non-commuting matrix counter-model showing that the
  commutation hypothesis is necessary.

  Theory Card: TH-000211 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Statements
import Proofs

/-! ### Audit of the main declarations -/

#print axioms ChemLean.Lande.lande_interval_rule
#print axioms ChemLean.Lande.lande_interval_rule_real
#print axioms ChemLean.Lande.lande_second_difference
#print axioms ChemLean.Lande.lande_interval_ratio
#print axioms ChemLean.Lande.lande_intervals_proportional
#print axioms ChemLean.Lande.lande_splitting_recovers_A
#print axioms ChemLean.Lande.lande_order_reversal
#print axioms ChemLean.Lande.lande_level_difference
#print axioms ChemLean.Lande.lande_spin_orbit_energy_from_operator
#print axioms ChemLean.Lande.OpTriple.two_dot_eq
#print axioms ChemLean.Lande.CoupledTriples.two_dot_eq
#print axioms ChemLean.Lande.Examples.matrix_witness
#print axioms ChemLean.Lande.Examples.cross_comm_needed
