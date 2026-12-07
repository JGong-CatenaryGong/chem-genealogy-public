import Statements
import Mathlib.Tactic.NormNum

namespace BO
variable {Geometry State : Type*} {M : Model Geometry State} {n m : State}
variable {ε tol ε' tol' : ℝ}

theorem domain_mono (h : SingleSurface M n ε tol) (hp : 0 < ε')
    (hg : ε' ≤ ε) (ht : tol ≤ tol') : SingleSurface M n ε' tol' := by
  refine ⟨hp, lt_of_lt_of_le h.2.1 ht, ?_⟩
  intro R m hr hne
  obtain ⟨g, c⟩ := h.2.2 R m hr hne
  exact ⟨le_trans hg g, le_trans c ht⟩

theorem gap_eq (R : Geometry) (n m : State) :
    (gap M R n m).val = (M.energy R m).val - (M.energy R n).val :=
  add_sub_add_right_eq_sub _ _ _

theorem crossing_excludes (R : Geometry) (hr : M.relevant R n m) (hne : m ≠ n)
    (hc : (gap M R n m).val = 0) : ¬ SingleSurface M n ε tol := by
  intro h
  exact (ne_of_gt (lt_of_lt_of_le h.1 (h.2.2 R m hr hne).1)) hc

private def exampleModel : Model Unit Bool where
  energy := fun _ s => ⟨if s then 2 else 0⟩
  repulsion := fun _ => ⟨3⟩
  couplingMagnitude := fun _ _ _ => ⟨2⟩
  mass := ⟨1⟩
  hbar := ⟨1⟩
  relevant := fun _ _ _ => True

theorem threshold_witness : ∃ M : Model Unit Bool,
    M.relevant () false true ∧ eta M () false true = 1 ∧
    SingleSurface M false 2 1 ∧ ¬ SingleSurface M false 3 1 ∧
    ¬ SingleSurface M false 2 (1/2) := by
  have g (R : Unit) : (gap exampleModel R false true).val = 2 := by
    rw [gap_eq]
    norm_num [exampleModel]
  have c (R : Unit) : eta exampleModel R false true = 1 := by
    rw [eta, g]
    norm_num [exampleModel]
  refine ⟨exampleModel, trivial, c (), ⟨by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
  · intro R m _ hm
    cases m with
    | false => exact (hm rfl).elim
    | true => rw [g, c]; exact ⟨le_rfl, le_rfl⟩
  · intro h
    have bad := (h.2.2 () true trivial (by decide)).1
    rw [g] at bad
    norm_num at bad
  · intro h
    have bad := (h.2.2 () true trivial (by decide)).2
    rw [c] at bad
    norm_num at bad

end BO
