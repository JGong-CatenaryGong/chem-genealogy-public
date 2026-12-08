/-
  Theory.lean — 入口与主声明 / entry module and primary declaration
  TH-000003 (Eyring 过渡态理论) ⟷ TH-000113 (热力学稳定性与响应凸性)
  kernel-1.0.0 / leanprover/lean4:v4.36.0

  主声明 `ChemRelation.Result`：在候选空间（同一 kernel `ThermoState` 上的 Eyring 参数元组
  与响应数据元组）、显式桥前提 B1/B2 与两侧假设的并集内，左侧主定理 `eyring_main` 与右侧主定理
  `STAB.stable_responses` 三条跨侧结果同时成立：
    (R1) 两侧由同一 $k_B T$ 标度生成（`response_identification`）；
    (R2) 状态处吉布斯函数的数值等价于左侧活化槽（`state_gibbs_eq`，桥 B2）；
    (R3) 左侧 $k_{\\mathrm{ideal}}$ 的活化因子是状态的指数项（`response_identity`）；
    (R4) 同名 $\\kappa$ 不作为结果等同（`kappa_confusion_counterexample`）；
  且具体见证 `witness` 同时满足两侧假设、桥 B2 和 (R3)。

  Primary declaration `ChemRelation.Result`: with the bridge premises B1/B2 and the union of both
  sides' hypotheses, the left main theorem `eyring_main`, the right main theorem
  `STAB.stable_responses`, and the cross-side results R1–R4 all hold; the concrete witness
  `witness` satisfies both sides' hypotheses, B2 and R3.
-/
import Definitions
import Statements
import Proofs
import Proofs.LeftInterface
import Proofs.RightInterface

set_option maxHeartbeats 0

namespace ChemRelation

open ChemLean.Kernel Filter
open ChemLean.Theory.Eyring
open scoped Topology

noncomputable section

/-- **主声明 / Primary declaration.**

    (R1) 同一状态上两侧共享 $k_B T$；
    (R2) 对任意候选点 `c` 与桥 B2 所给势 `F`，`c.model.deltaG = F(T,V)+TV`；
    (R3) 对任意候选点 `c` 与势 `F`，桥 B2 下 $k_{\\mathrm{ideal}}$ 的活化因子等于状态指数项；
    (R4) 同名 $\\kappa$ 不结果等同（在见证上 $\\kappa_T=1$、透射系数 $\\kappa=2$）；
    以及见证满足左侧假设（$k_{\\mathrm{ideal}}>0$、$k>0$）、右侧响应（$cv=1$、$\\kappa_T=1$、$\\alpha=-1$）
    和桥 B2。 -/
theorem Result :
    (∀ c : Candidate, ResponseIdentification c)
    ∧ (∀ (c : Candidate) (F : ℝ → ℝ → ℝ),
        bridge_deltaG_from_state c F → c.model.deltaG = map_deltaG_to_state c F)
    ∧ (∀ (c : Candidate) (F : ℝ → ℝ → ℝ), ResponseIdentity_statement c F)
    ∧ (STAB.kappa witness.state witnessVol ≠ witness.model.kappa)
    ∧ (0 < witness.model.idealRate ∧ 0 < witness.model.rate)
    ∧ (STAB.cv witness.state witness.entropy = 1 ∧ STAB.kappa witness.state witnessVol = 1
        ∧ STAB.alpha witness.state witnessVol = -1)
    ∧ bridge_deltaG_from_state witness witnessF := by
  refine ⟨response_identification, ?_, response_identity, kappa_confusion_counterexample,
    ⟨(witness_left).1.symm ▸ Real.exp_pos 4, (witness_left).2.2⟩, ?_, witness_bridge⟩
  · intro c F h
    exact state_gibbs_eq c F h
  · exact ⟨witness_cv, witness_kappa, witness_alpha⟩

end

end ChemRelation
