/-
  Left interface copy — TH-000001 Born–Oppenheimer Approximation, version 3
  / 左侧接口副本 — TH-000001 Born–Oppenheimer 近似，版本 3

  【中文】来源：theory_no = `TH-000001`，version = 3，
  submission_id = `sub_1266695b8eaa37e931d89363`，
  repo_path = `theories/TH-000001/v3/submissions/sub_1266695b8eaa37e931d89363`，
  repo_commit = `0be42584d89ebd4711015c461856d508af592f58`。
  本文件逐字复制左理论 `Definitions.lean`、`Statements.lean`、`Proofs/Domain.lean`
  （除证明模块的 import 路径改为 `Proofs.LeftInterface` 自身）。声明名与签名保持原样：
  `BO.Model`、`BO.surface`、`BO.gap`、`BO.eta`、`BO.SingleSurface`、
  `BO.domain_mono`、`BO.gap_eq`、`BO.crossing_excludes`、`BO.threshold_witness`。
  未做任何篡改（无新增假设、无弱化结论）。

  【English】Source: theory_no = `TH-000001`, version = 3,
  submission_id = `sub_1266695b8eaa37e931d89363`,
  repo_path = `theories/TH-000001/v3/submissions/sub_1266695b8eaa37e931d89363`,
  repo_commit = `0be42584d89ebd4711015c461856d508af592f58`.
  This file reproduces the left theory's `Definitions.lean`, `Statements.lean` and
  `Proofs/Domain.lean` verbatim (only the proof module's import is redirected to this
  interface copy). Declaration names and signatures are unchanged:
  `BO.Model`, `BO.surface`, `BO.gap`, `BO.eta`, `BO.SingleSurface`, `BO.domain_mono`,
  `BO.gap_eq`, `BO.crossing_excludes`, `BO.threshold_witness`.
  Nothing was tampered with (no added hypotheses, no weakened conclusions).
-/
import ChemLean.Kernel.Dimensions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace BO
open ChemLean.Kernel

-- ===== left theory `Definitions.lean` (verbatim) / 左理论 `Definitions.lean`（逐字） =====

structure Model (Geometry State : Type*) where
  energy : Geometry → State → Quantity Dimension.energy
  repulsion : Geometry → Quantity Dimension.energy
  couplingMagnitude : Geometry → State → State → Quantity Dimension.wavenumber
  mass : Quantity Dimension.mass
  hbar : Quantity Dimension.action
  relevant : Geometry → State → State → Prop

variable {Geometry State : Type*}

section
variable (M : Model Geometry State)

def surface (R : Geometry) (n : State) : Quantity Dimension.energy :=
  M.energy R n + M.repulsion R

def gap (R : Geometry) (n m : State) : Quantity Dimension.energy :=
  surface M R m - surface M R n

noncomputable def eta (R : Geometry) (n m : State) : ℝ :=
  (M.hbar.val ^ 2 / (2 * M.mass.val)) *
    (M.couplingMagnitude R n m).val ^ 2 / (gap M R n m).val

end

-- ===== left theory `Statements.lean` (verbatim) / 左理论 `Statements.lean`（逐字） =====

def SingleSurface (M : Model Geometry State) (n : State) (ε tol : ℝ) : Prop :=
  0 < ε ∧ 0 < tol ∧ ∀ R m, M.relevant R n m → m ≠ n →
    ε ≤ (gap M R n m).val ∧ eta M R n m ≤ tol

-- ===== left theory `Proofs/Domain.lean` (verbatim) / 左理论 `Proofs/Domain.lean`（逐字） =====

section Domain

variable {M : Model Geometry State}
variable {n m : State}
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

end Domain

end BO
