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
import Definitions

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
