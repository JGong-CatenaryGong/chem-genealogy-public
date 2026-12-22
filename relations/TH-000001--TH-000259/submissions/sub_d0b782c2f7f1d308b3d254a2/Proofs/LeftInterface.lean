/-
  Interface copy of accepted left formalization.
  theory_no: TH-000001
  version: 3
  submission_id: sub_1266695b8eaa37e931d89363
  repo_path: theories/TH-000001/v3/submissions/sub_1266695b8eaa37e931d89363
  repo_commit: 0be42584d89ebd4711015c461856d508af592f58

  Declaration names, signatures and proof terms are kept verbatim from the
  accepted `Definitions.lean`, `Statements.lean` and `Proofs/Domain.lean`.
  Module-local imports are removed so the copy is self-contained as
  `Proofs.LeftInterface`; every original `namespace BO` block is opened and
  closed exactly as in the accepted sources.
-/
import ChemLean.Kernel.Dimensions
import Mathlib.Tactic.NormNum

/- ===== Verbatim source body from `left_source/Definitions.lean` (module-local imports removed) ===== -/
namespace BO
open ChemLean.Kernel

structure Model (Geometry State : Type*) where
  energy : Geometry → State → Quantity Dimension.energy
  repulsion : Geometry → Quantity Dimension.energy
  couplingMagnitude : Geometry → State → State → Quantity Dimension.wavenumber
  mass : Quantity Dimension.mass
  hbar : Quantity Dimension.action
  relevant : Geometry → State → State → Prop

variable {Geometry State : Type*} (M : Model Geometry State)

def surface (R : Geometry) (n : State) : Quantity Dimension.energy :=
  M.energy R n + M.repulsion R

def gap (R : Geometry) (n m : State) : Quantity Dimension.energy :=
  surface M R m - surface M R n

noncomputable def eta (R : Geometry) (n m : State) : ℝ :=
  (M.hbar.val ^ 2 / (2 * M.mass.val)) *
    (M.couplingMagnitude R n m).val ^ 2 / (gap M R n m).val

end BO

/- ===== Verbatim source body from `left_source/Statements.lean` (module-local imports removed) ===== -/
namespace BO
variable {Geometry State : Type*}

def SingleSurface (M : Model Geometry State) (n : State) (ε tol : ℝ) : Prop :=
  0 < ε ∧ 0 < tol ∧ ∀ R m, M.relevant R n m → m ≠ n →
    ε ≤ (gap M R n m).val ∧ eta M R n m ≤ tol

end BO

/- ===== Verbatim source body from `left_source/Proofs/Domain.lean` (module-local imports removed) ===== -/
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
