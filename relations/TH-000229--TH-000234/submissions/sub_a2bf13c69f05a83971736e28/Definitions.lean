import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Order.ConditionallyCompleteLattice.WithTop
import Mathlib.Tactic

/-!
# Bridge definitions and candidate-space symbol mapping

Relation between TH-000229 (`NO`, natural orbitals and optimal rank-`k` truncation)
and TH-000234 (`RIMCONF`, hard-confinement restriction of intramolecular motion).

In the restricted shared candidate space, the configuration/index type of the
hard-confinement model is the finite natural-orbital index type `Fin n`:

* `tailDomain k = {i : Fin n | k ≤ i.val}` is the discarded index domain of the
  rank-`k` truncation `NO.truncOp` (complement of the retained prefix `i.val < k`);
* `coeffSupport c = {i : Fin n | c i ≠ 0}` is the support of nonzero principal-expansion
  coefficients, equivalently `{i : Fin n | 0 < NO.natOcc c i}` (the occupied
  natural-orbital support in the principal expansion);
* `bridgePremise M c k` is the explicit domain–funnel identification
  `M.Dagg = tailDomain k ∧ M.C = coeffSupport c` between a RIMCONF model `M` on
  `Fin n` and the truncation data `(c, k)` of `NO`.

No numerical equality between the dimensionless tail weight `NO.tailWeightSq`
and the energy barrier `RIMCONF.domainBarrier` or rate `RIMCONF.domainRate` is
assumed; only their zero/nonzero (exact-vs-lossy) dichotomy is related.
-/

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-- Discarded index domain of rank-`k` truncation: indices with `k ≤ i.val`. -/
def tailDomain {n : ℕ} (k : ℕ) : Set (Fin n) :=
  {i : Fin n | k ≤ (i : ℕ)}

/-- Support of nonzero principal-expansion coefficients `c i ≠ 0`. -/
def coeffSupport {n : ℕ} (c : Fin n → ℝ) : Set (Fin n) :=
  {i : Fin n | c i ≠ 0}

/-- **Bridge premise `BP1` (`bridgePremise`).**  Explicit domain–funnel dictionary:
    the aggregate accessible domain `M.Dagg` of the hard-confinement model is the
    discarded rank-`k` index domain `tailDomain k`, and the selected funnel `M.C`
    is the nonzero-coefficient (positive natural occupation) support `coeffSupport c`.
    `M.Dsol`, `M.F`, `M.FR` remain arbitrary subject to `M`'s own structure fields. -/
def bridgePremise {n : ℕ} (M : RIMCONF.ConfinementModel (Fin n))
    (c : Fin n → ℝ) (k : ℕ) : Prop :=
  M.Dagg = tailDomain k ∧ M.C = coeffSupport c

/-- **Statement of the primary conditional composition (`ChemRelation.Result`).**
    Bundles the support/occupation dictionary, the zero/nonzero equivalence chain
    across set overlap, discarded weight, operator exactness, Hilbert–Schmidt error,
    barrier finiteness and rate vanishing, and the explicit conclusions in the
    exact (`M.Dagg ∩ M.C = ∅`) and lossy (`(M.Dagg ∩ M.C).Nonempty`) regimes. -/
def ResultStatement {n : ℕ} (M : RIMCONF.ConfinementModel (Fin n))
    (c : Fin n → ℝ) (k : ℕ) (A kB T : ℝ) : Prop :=
  (∀ i : Fin n, i ∈ coeffSupport c ↔ 0 < NO.natOcc c i) ∧
  (M.Dagg ∩ M.C = ∅ ↔ NO.tailWeightSq k c = 0) ∧
  (NO.tailWeightSq k c = 0 ↔ NO.truncOp k c = NO.diagOp c) ∧
  (NO.tailWeightSq k c = 0 ↔ NO.hsSq (NO.diagOp c - NO.truncOp k c) = 0) ∧
  (M.Dagg ∩ M.C = ∅ ↔ RIMCONF.domainBarrier M M.Dagg = ⊤) ∧
  (RIMCONF.domainBarrier M M.Dagg = ⊤ ↔ RIMCONF.domainRate M A kB T M.Dagg = 0) ∧
  (M.Dagg ∩ M.C = ∅ →
    NO.truncOp k c = NO.diagOp c ∧
    NO.hsSq (NO.diagOp c - NO.truncOp k c) = 0 ∧
    NO.RankLe (NO.diagOp c) k ∧
    RIMCONF.domainBarrier M M.Dagg = ⊤ ∧
    RIMCONF.domainRate M A kB T M.Dagg = 0 ∧
    (¬ ∃ γ : ℝ → Fin n, Continuous γ ∧ (∀ t, γ t ∈ M.Dagg) ∧ ∃ t, γ t ∈ M.C)) ∧
  ((M.Dagg ∩ M.C).Nonempty →
    0 < NO.tailWeightSq k c ∧
    0 < NO.hsSq (NO.diagOp c - NO.truncOp k c) ∧
    NO.truncOp k c ≠ NO.diagOp c ∧
    (∀ X : NO.CoeffOp n, NO.RankLe X k → 0 < NO.hsSq (NO.diagOp c - X)) ∧
    (∀ X : NO.CoeffOp n, NO.RankLe X k → X ≠ NO.diagOp c) ∧
    ¬ NO.RankLe (NO.diagOp c) k ∧
    RIMCONF.domainBarrier M M.Dagg ≠ ⊤ ∧
    (0 : WithTop ℝ) ≤ RIMCONF.domainBarrier M M.Dagg ∧
    0 < RIMCONF.domainRate M A kB T M.Dagg ∧
    RIMCONF.domainBarrier M M.Dsol ≤ RIMCONF.domainBarrier M M.Dagg ∧
    RIMCONF.domainRate M A kB T M.Dagg ≤ RIMCONF.domainRate M A kB T M.Dsol)

/-- Unit and reference-state convention of the shared candidate space. -/
def relationConvention : ChemLean.Kernel.QuantityConvention where
  symbol := "tailWeightSq, B(D), k(D), natOcc"
  unit := "tailWeightSq and natOcc are dimensionless; B(D) is an energy barrier in WithTop ℝ; k(D) and A are inverse-time rates; kB * T is an energy"
  reference := "common reactant reference M.FR of the hard-confinement model; no thermodynamic standard state beyond M.FR and no physical equality between tailWeightSq and B(D) or k(D)"

end

end ChemRelation
