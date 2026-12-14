/-
  TH-000203 — Second-Order Integrated Rate Law and Half-Life (SECONDORDER)

  Nonvacuity module.  The concrete model is constructed in `Definitions` and
  its half-life and reciprocal-law values are proved in `Proofs`.

  理论卡编号 TH-000203 —— 二阶积分速率方程与半衰期（SECONDORDER），非空性模块。
  具体模型在 `Definitions` 中构造，其半衰期与倒数方程取值在 `Proofs` 中证明。
-/

import Proofs

noncomputable section

namespace SECONDORDER

/-- The second-order model class is nonvacuous: an explicit model with $k=2$
    and $C_0=3$ attains both the half-life and reciprocal-law claims. -/
theorem explicit_model_nonvacuous :
    ∃ M : SecondOrderLoss,
      M.k = 2 ∧ M.C0 = 3 ∧
      M.conc M.halfLife = 3 / 2 ∧
      1 / M.conc 1 - 1 / 3 = 2 := by
  refine ⟨explicitLoss 2 3 (by norm_num) (by norm_num), rfl, rfl,
    explicit_halfLife_value, explicit_reciprocal_value⟩

end SECONDORDER
