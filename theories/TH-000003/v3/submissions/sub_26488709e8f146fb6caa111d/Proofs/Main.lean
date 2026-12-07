/-
  Eyring 过渡态理论（TH-000003）—— 证明层（第二部分：主定理与关系接口）

  中文：因子分解、理想 TST 特例、透射系数与正性、主定理、平衡常数桥，以及非平凡性检查。
  英文：Factorization, the ideal-TST special case, transmission-coefficient positivity, the main
        theorem, the equilibrium-constant bridge, and nontriviality checks.
-/
import Proofs.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ChemLean.Theory.Eyring

open EyringModel

noncomputable section

/-! ### 正性 / Positivity -/

/-- 理想速率严格正：$k_{\mathrm{ideal}} = (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T)) > 0$（任意实数 $\Delta G^\ddagger$）。
    The ideal rate is strictly positive for any real $\Delta G^\ddagger$. -/
theorem idealRate_pos (M : EyringModel) : 0 < M.idealRate :=
  mul_pos (frequencyFactor_pos M) (Real.exp_pos _)

/-- 实际速率严格正：$k = \kappa\, k_{\mathrm{ideal}} > 0$（$\kappa>0$，$k_{\mathrm{ideal}}>0$）。
    The actual rate is strictly positive ($\kappa>0$, $k_{\mathrm{ideal}}>0$). -/
theorem rate_pos (M : EyringModel) : 0 < M.rate := by
  have h : (0:ℝ) < M.rate := by
    unfold EyringModel.rate
    exact mul_pos (mul_pos M.kappa_pos (frequencyFactor_pos M)) (exponentialFactor_pos M)
  exact h

/-! ### 因子分解与理想特例 / Factorization and ideal special case -/

/-- $k = \kappa\, k_{\mathrm{ideal}}$：把 $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$
    重新结合为 $\kappa$ 乘以理想速率（算术重排，非定义展开）。
    $k = \kappa\, k_{\mathrm{ideal}}$: rebracketing the Eyring form as $\kappa$ times the ideal rate
    (an arithmetic rearrangement, not a definitional unfolding). -/
theorem rate_eq_kappa_mul_ideal (M : EyringModel) : rate_eq_kappa_mul_ideal_statement M := by
  unfold rate_eq_kappa_mul_ideal_statement EyringModel.rate EyringModel.idealRate
  ring

/-- $\kappa = 1$ 时 $k = k_{\mathrm{ideal}}$。 / For $\kappa=1$, $k = k_{\mathrm{ideal}}$. -/
theorem rate_eq_ideal_of_kappa_one (M : EyringModel) :
    rate_eq_ideal_of_kappa_one_statement M := by
  intro hk
  rw [rate_eq_kappa_mul_ideal M, hk, one_mul]

/-! ### 透射系数与正性 / Transmission coefficient and positivity -/

/-- $k/\kappa = k_{\mathrm{ideal}}$（$\kappa>0$ 时可除）。 / $k/\kappa = k_{\mathrm{ideal}}$ (dividing by $\kappa>0$). -/
theorem rate_div_kappa (M : EyringModel) : M.rate / M.kappa = M.idealRate := by
  unfold EyringModel.rate EyringModel.idealRate
  rw [mul_assoc]
  exact mul_div_cancel_left₀ _ (ne_of_gt M.kappa_pos)

/-- **透射系数只做正缩放的定理**：$\kappa>0$ 时 $k = \kappa k_{\mathrm{ideal}}$、$k/\kappa = k_{\mathrm{ideal}}$、
    $k_{\mathrm{ideal}}>0$、$k>0$。
    **Transmission coefficient is a positive rescaling**: for $\kappa>0$, $k=\kappa k_{\mathrm{ideal}}$,
    $k/\kappa=k_{\mathrm{ideal}}$, $k_{\mathrm{ideal}}>0$, $k>0$. -/
theorem rate_sign_relation (M : EyringModel) : rate_sign_relation_statement M :=
  ⟨rate_eq_kappa_mul_ideal M, rate_div_kappa M, idealRate_pos M, rate_pos M⟩

/-! ### 主定理 / Main theorem -/

/-- **主定理**（Eyring）：$T>0$、$k_B>0$、$h>0$、$\kappa>0$ 时，
    $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$、$k = \kappa k_{\mathrm{ideal}}$、
    $\kappa=1 \Rightarrow k = k_{\mathrm{ideal}}$、$k/\kappa = k_{\mathrm{ideal}}$、$k>0$。
    对任意实数 $\Delta G^\ddagger$ 无条件成立。
    **Main theorem** (Eyring): with $T>0$, $k_B>0$, $h>0$, $\kappa>0$: the closed form,
    $k = \kappa k_{\mathrm{ideal}}$, $k=k_{\mathrm{ideal}}$ at $\kappa=1$, $k/\kappa=k_{\mathrm{ideal}}$,
    $k>0$. Holds unconditionally for any real $\Delta G^\ddagger$. -/
theorem eyring_main (M : EyringModel) : eyring_main_statement M :=
  ⟨rate_closedForm M, (rate_sign_relation M).1, rate_eq_ideal_of_kappa_one M,
    rate_div_kappa M, rate_pos M⟩

/-! ### 关系接口：平衡常数桥 / Relation interface: equilibrium-constant bridge -/

/-- **平衡常数桥**：$K = \exp(-\Delta G^\ddagger/(k_B T))>0$ 时 $k_{\mathrm{ideal}} = (k_B T/h)K$ 且
    $\log K = -\Delta G^\ddagger/(k_B T)$。
    **Equilibrium-constant bridge**: for $K = \exp(-\Delta G^\ddagger/(k_B T))>0$,
    $k_{\mathrm{ideal}} = (k_B T/h)K$ and $\log K = -\Delta G^\ddagger/(k_B T)$. -/
theorem equilibrium_bridge (M : EyringModel) : equilibrium_bridge_statement M := by
  intro K hK
  subst hK
  exact ⟨Real.exp_pos _, by rw [idealRate_closedForm]; rfl, Real.log_exp _⟩

/-! ### 非平凡性检查 / Nontriviality checks -/

/-- 参考模型：$k_B = h = T = 1$（故频率因子 $k_B T/h = 1$），$\Delta G^\ddagger = 0$，$\kappa = 1/2$。
    Reference model: $k_B = h = T = 1$ (unit frequency factor), $\Delta G^\ddagger = 0$, $\kappa = 1/2$. -/
def referenceModel : EyringModel where
  constants :=
    { R := 1, F := 1, kB := 1, NA := 1, eCharge := 1, h := 1, cLight := 1
      R_pos := by norm_num, F_pos := by norm_num, kB_pos := by norm_num
      NA_pos := by norm_num, eCharge_pos := by norm_num, h_pos := by norm_num
      cLight_pos := by norm_num, R_eq := by norm_num, F_eq := by norm_num }
  T := 1
  T_pos := by norm_num
  deltaG := 0
  kappa := 1 / 2
  kappa_pos := by norm_num

/-- 非平凡性 1：`referenceModel` 上 $k_{\mathrm{ideal}} = k_B T/h = 1$，而
    $k = \kappa k_{\mathrm{ideal}} = 1/2 \neq k_{\mathrm{ideal}}$，故 $k = \kappa k_{\mathrm{ideal}}$
    并非 $k = k_{\mathrm{ideal}}$ 的定义展开；同时 $k>0$。
    Nontriviality 1: on `referenceModel`, $k_{\mathrm{ideal}} = k_B T/h = 1$ while
    $k = \kappa k_{\mathrm{ideal}} = 1/2 \neq k_{\mathrm{ideal}}$, so $k=\kappa k_{\mathrm{ideal}}$
    is not an unfolding of $k=k_{\mathrm{ideal}}$; also $k>0$. -/
theorem nontrivial_referenceModel :
    referenceModel.idealRate = 1 ∧ referenceModel.rate = 1/2
      ∧ referenceModel.rate ≠ referenceModel.idealRate
      ∧ 0 < referenceModel.rate := by
  have hI : referenceModel.idealRate = 1 := by rw [idealRate_closedForm]; norm_num [referenceModel]
  have hR : referenceModel.rate = 1/2 := by rw [rate_closedForm]; norm_num [referenceModel]
  refine ⟨hI, hR, ?_, by rw [hR]; norm_num⟩
  rw [hI, hR]; norm_num

/-- 非平凡性 2：$\Delta G^\ddagger = 1 > 0$ 时 $k_{\mathrm{ideal}} = e^{-1}$ 严格小于
    $k_{\mathrm{ideal}}(\Delta G^\ddagger = 0) = 1$；$\Delta G^\ddagger = -1 < 0$ 时
    $k_{\mathrm{ideal}} = e$ 严格大于 $1$。说明理想速率确实依赖 $\Delta G^\ddagger$（单调递减），
    而非定义展开。
    Nontriviality 2: for $\Delta G^\ddagger = 1 > 0$, $k_{\mathrm{ideal}} = e^{-1} < 1 = k_{\mathrm{ideal}}(0)$;
    for $\Delta G^\ddagger = -1 < 0$, $k_{\mathrm{ideal}} = e > 1$. The ideal rate genuinely decreases
    in $\Delta G^\ddagger$; the result is not a definitional unfolding. -/
theorem nontrivial_activation_dependence :
    (∀ M2 : EyringModel, M2 = { referenceModel with deltaG := 1 } → M2.idealRate < 1)
    ∧ (∀ M3 : EyringModel, M3 = { referenceModel with deltaG := -1 } → 1 < M3.idealRate) := by
  constructor
  · intro M2 hM2
    subst hM2
    have hI : ({ referenceModel with deltaG := 1 } : EyringModel).idealRate
        = Real.exp (-1) := by rw [idealRate_closedForm]; norm_num [referenceModel]
    rw [hI]
    rw [Real.exp_lt_one_iff]; norm_num
  · intro M3 hM3
    subst hM3
    have hI : ({ referenceModel with deltaG := -1 } : EyringModel).idealRate
        = Real.exp 1 := by rw [idealRate_closedForm]; norm_num [referenceModel]
    rw [hI]
    rw [Real.one_lt_exp_iff]; norm_num

end

end ChemLean.Theory.Eyring
