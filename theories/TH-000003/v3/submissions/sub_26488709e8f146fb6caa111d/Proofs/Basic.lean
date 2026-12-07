/-
  Eyring 过渡态理论（TH-000003）—— 证明层（第一部分：正性与闭式）

  中文：频率因子、活化因子与指数因子的正性，以及 $k$、$k_{\mathrm{ideal}}$ 的逐项闭式。
  英文：Positivity of the frequency, activation and exponential factors, and the term-by-term
        closed forms of $k$ and $k_{\mathrm{ideal}}$.
-/
import Statements

namespace ChemLean.Theory.Eyring

open EyringModel

noncomputable section

/-! ### 正性 / Positivity -/

/-- $k_B T > 0$。 / $k_B T > 0$. -/
theorem activationScale_pos (M : EyringModel) : 0 < M.constants.kB * M.T :=
  mul_pos M.constants.kB_pos M.T_pos

/-- $k_B T/h > 0$。 / $k_B T/h > 0$. -/
theorem frequencyFactor_pos (M : EyringModel) : 0 < M.frequencyFactor :=
  div_pos (activationScale_pos M) M.constants.h_pos

/-- $\exp(-\Delta G^\ddagger/(k_B T)) > 0$。 / The exponential factor is positive. -/
theorem exponentialFactor_pos (M : EyringModel) : 0 < M.exponentialFactor :=
  Real.exp_pos _

/-! ### 逐项闭式 / Term-by-term closed forms -/

/-- $k_{\mathrm{ideal}} = (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$。 / Ideal-rate closed form. -/
theorem idealRate_closedForm (M : EyringModel) : idealRate_closedForm_statement M := by
  show M.idealRate = (M.constants.kB * M.T / M.constants.h)
    * Real.exp (-(M.deltaG / (M.constants.kB * M.T)))
  unfold EyringModel.idealRate EyringModel.frequencyFactor EyringModel.exponentialFactor
  rfl

/-- $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$，即卡片给出的 Eyring 方程本身。
    The Eyring equation itself, $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$. -/
theorem rate_closedForm (M : EyringModel) : rate_closedForm_statement M := by
  show M.rate = M.kappa * (M.constants.kB * M.T / M.constants.h)
    * Real.exp (-(M.deltaG / (M.constants.kB * M.T)))
  unfold EyringModel.rate EyringModel.frequencyFactor EyringModel.exponentialFactor
  rfl

end

end ChemLean.Theory.Eyring
