/-
  Proofs/LeftInterface.lean -- 左方接口副本 / interface copy for the LEFT theory
  theory_no: TH-000003   version: 3
  submission_id: sub_26488709e8f146fb6caa111d
  primary_declaration: ChemLean.Theory.Eyring.eyring_main
  kernel_release: kernel-1.0.0 (leanprover/lean4:v4.36.0)

  verbatim union of the left formalization's Definitions.lean, Statements.lean,
  Proofs/Basic.lean and Proofs/Main.lean (namespace `ChemLean.Theory.Eyring`;
  declaration names and signatures unchanged). Only the top-level
  `import` lines were hoisted and duplicate `import Definitions`/`import Statements`
  lines removed. No declaration body was altered.
  左方接口副本：`ChemLean.Theory.Eyring` 命名空间的全部定义、陈述与证明按原样复制。
-/
import ChemLean.Kernel.Thermo
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
/-
  Eyring 过渡态理论（TH-000003）—— 定义层

  中文：本文件把 Theory Card 中的 Eyring 速率表达式形式化为显式参数函数：
        $k = \kappa (k_B T / h)\exp(-\Delta G^\ddagger/(k_B T))$ 与 $\kappa = 1$ 时的理想过渡态速率
        $k_{\mathrm{ideal}} = (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$。
  英文：This file formalizes the Eyring rate expression of the Theory Card as explicit parameter
        functions: $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$ and the ideal transition-state
        rate $k_{\mathrm{ideal}} = (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$ at $\kappa = 1$.

  约定 / Conventions:
  * 物理常数 $(k_B, h)$ 复用共享 kernel 的 `ChemLean.Kernel.PhysicalConstants`（含 $k_B>0$、$h>0$ 字段），
    不本地重写。
    The physical constants $(k_B, h)$ are the shared-kernel `ChemLean.Kernel.PhysicalConstants`
    (with $k_B>0$, $h>0$ fields); they are not redefined locally.
  * 所有公式在一贯 SI 数值上求值：$\Delta G^\ddagger$ 单位 J，$T$ 单位 K，$k$ 单位 s⁻¹（一阶）。
    All formulas are evaluated on coherent SI values: $\Delta G^\ddagger$ in J, $T$ in K, $k$ in s⁻¹
    (first order).
  * $T>0$ 与 $\kappa>0$ 是 `EyringModel` 的显式结构字段；$\Delta G^\ddagger$ 可为任意实数
    （卡片未约束其符号）。定理中通过投影使用，未隐藏进 typeclass。
    $T>0$ and $\kappa>0$ are explicit structure fields of `EyringModel`; $\Delta G^\ddagger$ is an
    arbitrary real (the card does not constrain its sign). The theorems use these through
    projections; nothing is hidden in a typeclass.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ChemLean.Theory.Eyring

/-- Eyring 过渡态模型数据集（显式参数与正性约束）。
    Eyring transition-state model data (explicit parameters with positivity constraints).

    - `constants`：物理常数界面，提供 $k_B>0$、$h>0$（kernel `PhysicalConstants`）。
    - `T` / `T_pos`：温度 $T>0$（K）。
    - `deltaG`：活化 Gibbs 自由能 $\Delta G^\ddagger$（J，可正可负）。
    - `kappa` / `kappa_pos`：透射系数 $\kappa>0$（量纲一；吸收再穿越与隧穿修正）。
    - `convention`：单位与符号约定。 -/
structure EyringModel where
  /-- 物理常数界面（提供 $k_B$ 与 $h$）。 / Physical-constants interface supplying $k_B$ and $h$. -/
  constants : ChemLean.Kernel.PhysicalConstants
  /-- 温度（K）。 / Temperature (K). -/
  T : ℝ
  T_pos : 0 < T
  /-- 活化 Gibbs 自由能 $\Delta G^\ddagger$（J）。 / Activation Gibbs energy (J). -/
  deltaG : ℝ
  /-- 透射系数 $\kappa>0$。 / Transmission coefficient $\kappa>0$. -/
  kappa : ℝ
  kappa_pos : 0 < kappa
  convention : ChemLean.Kernel.QuantityConvention := {
    symbol := "k"
    unit := "1/s"
    reference := "k = κ (kB T / h) exp(-ΔG‡ / (kB T)), first-order activated-complex model"
  }

namespace EyringModel

noncomputable section

/-- 普适频率因子 $k_B T / h$（s⁻¹）。 / Universal frequency factor $k_B T/h$ (s⁻¹). -/
def frequencyFactor (M : EyringModel) : ℝ :=
  M.constants.kB * M.T / M.constants.h

/-- 无量纲活化因子参数 $\Delta G^\ddagger/(k_B T)$。 / Dimensionless activation parameter $\Delta G^\ddagger/(k_B T)$. -/
def activationParameter (M : EyringModel) : ℝ :=
  M.deltaG / (M.constants.kB * M.T)

/-- 指数活化因子 $\exp(-\Delta G^\ddagger/(k_B T))$。 / Exponential activation factor $\exp(-\Delta G^\ddagger/(k_B T))$. -/
def exponentialFactor (M : EyringModel) : ℝ :=
  Real.exp (-(M.deltaG / (M.constants.kB * M.T)))

/-- 理想过渡态速率 $k_{\mathrm{ideal}} = (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$（s⁻¹）。
    Ideal transition-state rate $k_{\mathrm{ideal}} = (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$ (s⁻¹). -/
def idealRate (M : EyringModel) : ℝ :=
  M.frequencyFactor * M.exponentialFactor

/-- Eyring 实际速率 $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T)) = \kappa\, k_{\mathrm{ideal}}$（s⁻¹）。
    Eyring actual rate $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T)) = \kappa\, k_{\mathrm{ideal}}$ (s⁻¹). -/
def rate (M : EyringModel) : ℝ :=
  M.kappa * M.frequencyFactor * M.exponentialFactor

end

end EyringModel

end ChemLean.Theory.Eyring
/-
  Eyring 过渡态理论（TH-000003）—— 陈述层

  中文：本文件把 Theory Card 的各项内容陈述为 `Prop` 取值定义：
        (1) 实际速率的逐项闭式 $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$；
        (2) 因子分解 $k = \kappa\, k_{\mathrm{ideal}}$；
        (3) $\kappa=1$ 时 $k = k_{\mathrm{ideal}}$（理想 TST 特例）；
        (4) $\kappa>0$ 时 $k/\kappa = k_{\mathrm{ideal}}$，且 $k_{\mathrm{ideal}}>0$、$k>0$（对任意实数 $\Delta G^\ddagger$）；
        (5) 平衡常数桥（关系接口）。
        对应的可执行定理与证明见 `Proofs.lean` 与 `Proofs/Main.lean`，定理名与这些陈述一一对应。
  英文：This file states the items of the Theory Card as `Prop`-valued definitions:
        (1) the term-by-term closed form $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$;
        (2) the factorization $k = \kappa\, k_{\mathrm{ideal}}$;
        (3) $k = k_{\mathrm{ideal}}$ when $\kappa=1$ (ideal-TST special case);
        (4) for $\kappa>0$, $k/\kappa = k_{\mathrm{ideal}}$, and $k_{\mathrm{ideal}}>0$, $k>0$
            for any real $\Delta G^\ddagger$;
        (5) the equilibrium-constant bridge (relation interface).
        The executable theorems and proofs live in `Proofs.lean` and `Proofs/Main.lean` with
        matching names.
-/

namespace ChemLean.Theory.Eyring

open EyringModel

noncomputable section

/-! ### 接口引理（正性与显式闭式） / Interface lemmas (positivity and closed forms) -/




/-- 逐项展开的闭式：$k = \kappa \cdot \frac{k_B T}{h} \cdot \exp\!\left(-\frac{\Delta G^\ddagger}{k_B T}\right)$。
    Term-by-term closed form: $k = \kappa \cdot \frac{k_B T}{h}\cdot\exp\!\left(-\frac{\Delta G^\ddagger}{k_B T}\right)$. -/
def rate_closedForm_statement (M : EyringModel) : Prop :=
  M.rate = M.kappa * (M.constants.kB * M.T / M.constants.h)
    * Real.exp (-(M.deltaG / (M.constants.kB * M.T)))

/-- 理想速率闭式：$k_{\mathrm{ideal}} = \frac{k_B T}{h}\exp\!\left(-\frac{\Delta G^\ddagger}{k_B T}\right)$。
    Ideal-rate closed form: $k_{\mathrm{ideal}} = \frac{k_B T}{h}\exp\!\left(-\frac{\Delta G^\ddagger}{k_B T}\right)$. -/
def idealRate_closedForm_statement (M : EyringModel) : Prop :=
  M.idealRate = (M.constants.kB * M.T / M.constants.h)
    * Real.exp (-(M.deltaG / (M.constants.kB * M.T)))



/-! ### 卡片结论 / Card conclusions -/

/-- **(1) 因子分解**：$k = \kappa\, k_{\mathrm{ideal}}$。
    **(1) Factorization**: $k = \kappa\, k_{\mathrm{ideal}}$. -/
def rate_eq_kappa_mul_ideal_statement (M : EyringModel) : Prop :=
  M.rate = M.kappa * M.idealRate

/-- **(2) 理想 TST 特例**：$\kappa = 1$ 时 $k = k_{\mathrm{ideal}}$。 / **(2) Ideal-TST special case**: for $\kappa = 1$, $k = k_{\mathrm{ideal}}$. -/
def rate_eq_ideal_of_kappa_one_statement (M : EyringModel) : Prop :=
  M.kappa = 1 → M.rate = M.idealRate

/-- **(3) 透射系数与正性**：$\kappa>0$ 时
    (a) $k = \kappa\, k_{\mathrm{ideal}}$ 且 $k/\kappa = k_{\mathrm{ideal}}$；
    (b) $k_{\mathrm{ideal}}>0$，进而 $k>0$（尽管 $\Delta G^\ddagger$ 可为任意实数，速率始终为正）。
    **(3) Transmission coefficient and positivity**: for $\kappa>0$,
    (a) $k = \kappa\, k_{\mathrm{ideal}}$ and $k/\kappa = k_{\mathrm{ideal}}$;
    (b) $k_{\mathrm{ideal}}>0$ and hence $k>0$ (the rate is positive for *any* real
    $\Delta G^\ddagger$). -/
def rate_sign_relation_statement (M : EyringModel) : Prop :=
  (M.rate = M.kappa * M.idealRate)
    ∧ (M.rate / M.kappa = M.idealRate)
    ∧ (0 < M.idealRate)
    ∧ (0 < M.rate)

/-- **主陈述（合取形式）**：对 $T>0$、$k_B>0$、$h>0$、$\kappa>0$ 与任意 $\Delta G^\ddagger$，
    $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$（逐项展开），$k = \kappa k_{\mathrm{ideal}}$，
    $\kappa=1 \Rightarrow k = k_{\mathrm{ideal}}$，$k/\kappa = k_{\mathrm{ideal}}$，且 $k>0$。
    **Main statement (conjunction)**: for $T>0$, $k_B>0$, $h>0$, $\kappa>0$ and any
    $\Delta G^\ddagger$, $k = \kappa (k_B T/h)\exp(-\Delta G^\ddagger/(k_B T))$ term by term,
    $k = \kappa k_{\mathrm{ideal}}$, $\kappa=1 \Rightarrow k=k_{\mathrm{ideal}}$,
    $k/\kappa = k_{\mathrm{ideal}}$, and $k>0$. -/
def eyring_main_statement (M : EyringModel) : Prop :=
  M.rate = M.kappa * (M.constants.kB * M.T / M.constants.h)
      * Real.exp (-(M.deltaG / (M.constants.kB * M.T)))
    ∧ M.rate = M.kappa * M.idealRate
    ∧ (M.kappa = 1 → M.rate = M.idealRate)
    ∧ M.rate / M.kappa = M.idealRate
    ∧ 0 < M.rate

/-- 平衡常数桥（关系接口）：令 $K = \exp(-\Delta G^\ddagger/(k_B T))>0$（kernel `EquilibriumInterface` 中的 $K$），则
    (i) $K>0$；(ii) $k_{\mathrm{ideal}} = (k_B T/h)\,K$；(iii) $\log K = -\Delta G^\ddagger/(k_B T)$，
    即 $\Delta G^\ddagger = -k_B T\log K$，与平衡常数–标准 Gibbs 能关系一致。
    Equilibrium-constant bridge (relation interface): with $K = \exp(-\Delta G^\ddagger/(k_B T))>0$
    (the $K$ of kernel `EquilibriumInterface`): (i) $K>0$; (ii) $k_{\mathrm{ideal}} = (k_B T/h)\,K$;
    (iii) $\log K = -\Delta G^\ddagger/(k_B T)$, i.e. $\Delta G^\ddagger = -k_B T\log K$. -/
def equilibrium_bridge_statement (M : EyringModel) : Prop :=
  ∀ K : ℝ, K = Real.exp (-(M.deltaG / (M.constants.kB * M.T))) →
    0 < K ∧ M.idealRate = M.frequencyFactor * K
      ∧ Real.log K = -(M.deltaG / (M.constants.kB * M.T))

end

end ChemLean.Theory.Eyring
/-
  Eyring 过渡态理论（TH-000003）—— 证明层（第一部分：正性与闭式）

  中文：频率因子、活化因子与指数因子的正性，以及 $k$、$k_{\mathrm{ideal}}$ 的逐项闭式。
  英文：Positivity of the frequency, activation and exponential factors, and the term-by-term
        closed forms of $k$ and $k_{\mathrm{ideal}}$.
-/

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
/-
  Eyring 过渡态理论（TH-000003）—— 证明层（第二部分：主定理与关系接口）

  中文：因子分解、理想 TST 特例、透射系数与正性、主定理、平衡常数桥，以及非平凡性检查。
  英文：Factorization, the ideal-TST special case, transmission-coefficient positivity, the main
        theorem, the equilibrium-constant bridge, and nontriviality checks.
-/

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
