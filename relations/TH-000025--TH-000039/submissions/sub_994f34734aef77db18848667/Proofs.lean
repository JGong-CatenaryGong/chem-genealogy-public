/-
  ChemRelation — 关系工件 / relation artifact
  TH-000025 (Einstein 系数细平衡关系) × TH-000039 (Stokes 位移)

  Proofs.lean — 证明聚合模块 / proof aggregator

  【中文】把双方接口副本、共享模式定义与 `Statements.lean` 中的主声明串起来。
  所有实质证明都在 `Statements.lean` 内闭合；本模块只做聚合、再导出与一条技术引理。

  [English] Wires the two interface copies, the shared-schema definitions and the
  main declaration in `Statements.lean` together.  Every substantive proof is
  closed inside `Statements.lean`; this module only aggregates, re-exports, and
  records one technical lemma.
-/
import Definitions
import Statements

namespace ChemRelation

open ChemLean.Kernel

noncomputable section

/-- 【中文】技术引理：同一构型上的两点差分为零（见证"差分"读法的退化点）。

[English] Technical lemma: the two-point difference at one and the same
configuration vanishes (the degenerate point of the difference reading). -/
theorem twoPointDiff_self (g : ℝ → ℝ) (q : ℝ) : twoPointDiff g q q = 0 := by
  unfold twoPointDiff
  ring

/-- 【中文】主声明的再导出，供入口模块与其他工件直接引用。

[English] Re-export of the main declaration so that the entry module and other
artifacts can refer to it directly. -/
theorem Result_reexport : SchemaStatement ∧ InstancesStatement ∧ DistinguishingStatement := Result

end

end ChemRelation

