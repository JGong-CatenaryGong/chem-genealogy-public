/-
  ChemRelation — bridge definitions for the relation probe between

  * TH-000108 v3 "Legendre Transformation of Thermodynamic Potentials"
    (热力学势的 Legendre 变换, namespace `Legendre`), and
  * TH-000114 v3 "Gibbs Phase Rule" (Gibbs 相律, namespace `GibbsPhaseRule`).

  ## Relation design / 关系设计

  The accepted left artifact models a thermodynamic state as a differentiable
  one-parameter process satisfying the first law, and proves
  $dG=-S\,dT+V\,dp+\sum_i\mu_i\,dn_i$ (`Legendre.Process.hasDerivAt_G`).
  The accepted right artifact is a pure integer counting model of multiphase
  equilibrium: it takes as a counting premise that chemical-potential equality
  supplies $C(P-1)$ independent constraints (`chemicalConstraints_eq`) and
  derives $F=C-P+2$ (`GibbsPhaseRule.gibbs_phase_rule`).

  Neither artifact models the other side's objects.  This module therefore
  introduces an *explicit* bridge `PhaseBridge` that reads one right-hand
  `NonReactingEquilibrium` as a finite family of left-hand processes, one per
  phase, with a common temperature and pressure and matching component and
  phase counts.  Under this bridge the chemical-potential equality premise of
  the phase rule becomes a statement about the left-hand Gibbs differential,
  and the composition theorem in `Statements.lean` proves that the right-hand
  chemical constraints are exactly the first-order stationarity conditions of
  the left-hand total Gibbs energy under component-conserving transfers.

  The bridge is a comparison device, not a physical identification: every
  bridge field is an explicit hypothesis, and the integer counting equations
  of the right artifact are retained unchanged as premises (this artifact does
  not derive the phase rule from the Legendre formalism).

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ChemRelation

open scoped BigOperators

/-- A signed component transfer between phases is *conserving* when, for every
species, the signed changes over all phases sum to zero.  This is the bridge
image of the right artifact's composition variables: it keeps the total amount
of every species fixed. -/
def ConservedTransfer {ι : Type*} [Fintype ι] {m : ℕ} (ξ : ι → Fin m → ℝ) : Prop :=
  ∀ i, ∑ a, ξ a i = 0

/-- Bridge between the right-hand nonreacting equilibrium counting model `M`
and a family of left-hand thermodynamic processes, one process per phase.

The fields are explicit comparison premises:

* `phase : ι → Legendre.Process M.components` identifies each phase with a
  left-hand process on the same component index type `Fin M.components`;
* `t` is the common reference parameter;
* `commonT` and `commonP` say that all phases have the same temperature and
  pressure at `t` — the thermal and mechanical equilibrium premises that the
  right artifact counts as `P-1` constraints each;
* `card_phases` aligns the phase index type with the right-hand phase count
  `M.phases`.

No field identifies a chemical potential with a right-hand integer, and no
field asserts the phase rule: the integer counting model of the right side is
kept as an independent premise. -/
structure PhaseBridge (M : GibbsPhaseRule.NonReactingEquilibrium) (m : ℕ) (ι : Type*)
    [Fintype ι] where
  /-- The left-hand process attached to each phase, on `m` components. -/
  phase : ι → Legendre.Process m
  /-- The common reference process parameter. -/
  t : ℝ
  /-- Thermal equilibrium: all phases share the temperature at `t`. -/
  commonT : ∀ a b : ι, (phase a).T t = (phase b).T t
  /-- Mechanical equilibrium: all phases share the pressure at `t`. -/
  commonP : ∀ a b : ι, (phase a).p t = (phase b).p t
  /-- Component-count alignment: the right model has `m` components. -/
  components_eq : M.components = m
  /-- Phase-count alignment: the phase index type has `M.phases` elements. -/
  card_phases : Fintype.card ι = M.phases

namespace PhaseBridge

variable {M : GibbsPhaseRule.NonReactingEquilibrium} {m : ℕ} {ι : Type*} [Fintype ι]

/-- Total Gibbs energy of the phase family at process parameter `s`. -/
noncomputable def totalG (B : PhaseBridge M m ι) (s : ℝ) : ℝ :=
  ∑ a, (B.phase a).G s

/-- The chemical potential of species `i` in phase `a` at the bridge parameter. -/
noncomputable def muAt (B : PhaseBridge M m ι) (a : ι) (i : Fin m) : ℝ :=
  (B.phase a).μ i B.t

/-- The phase index type is nonempty: this is inherited from the right
artifact's explicit positivity field `M.phases_pos` together with the
cardinality alignment `card_phases`. -/
theorem nonempty (B : PhaseBridge M m ι) : Nonempty ι := by
  have h : 0 < Fintype.card ι := by
    rw [B.card_phases]
    exact M.phases_pos
  exact Fintype.card_pos_iff.mp h

end PhaseBridge

end ChemRelation
