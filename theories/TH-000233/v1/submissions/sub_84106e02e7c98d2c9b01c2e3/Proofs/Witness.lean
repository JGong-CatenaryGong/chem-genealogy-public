import Statements

/-!
# Concrete witnesses for the ordered two-exponential identifiability theory
(TH-000233, DECAYID)

The card's parameter domain is satisfiable.  `witness` is an admissible
two-exponential representation; `witnessAlt` differs only in the fast rate and
provides a non-identity trace, showing that the fast rate is a genuine
parameter of the model.  `witness_main_instance` applies the main theorem to a
concrete admissible instance.
-/

namespace DECAYID

open Filter
open scoped Topology

noncomputable section

/-- An admissible two-exponential representation: amplitudes `2, 1` and rates
`3, 1`. -/
def witness : TwoExp := { af := 2, as := 1, lf := 3, ls := 1 }

/-- A second admissible representation with a different fast rate. -/
def witnessAlt : TwoExp := { af := 2, as := 1, lf := 4, ls := 1 }

theorem witness_admissible : Admissible witness := by
  norm_num [Admissible, witness]

theorem witness_alt_admissible : Admissible witnessAlt := by
  norm_num [Admissible, witnessAlt]

/-- A concrete instance of the main theorem: the hypotheses of
`DECAYID.main_uniqueness` hold and its conclusion is obtained. -/
theorem witness_main_instance :
    ∃ p q : TwoExp,
      Admissible p ∧ Admissible q ∧
        (∀ t : ℝ, 0 ≤ t → trace p t = trace q t) ∧ p = q := by
  refine ⟨witness, witness, witness_admissible, witness_admissible, ?_, ?_⟩
  · intro t ht
    rfl
  · exact main_uniqueness witness_admissible witness_admissible (fun _ _ => rfl)

/-- The fast rate is a genuine parameter: the two admissible representations
`witness` and `witnessAlt` have different traces at `t = 1`. -/
theorem witness_fast_rate_visible :
    trace witness 1 ≠ trace witnessAlt 1 := by
  have hlt : Real.exp (-4 : ℝ) < Real.exp (-3 : ℝ) := by
    rw [Real.exp_lt_exp]
    norm_num
  simp [trace, witness, witnessAlt]

end

end DECAYID
