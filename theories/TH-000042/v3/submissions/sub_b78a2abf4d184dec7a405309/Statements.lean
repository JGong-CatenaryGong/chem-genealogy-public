/-
  Butler–Volmer 方程（TH-000042）—— 陈述层

  中文：本文件把 Theory Card 的四个结论（平衡点、严格单调、小过电位线性化、Tafel 指数极限）
        以及关系分析所需的接口引理，各陈述为取值于 `Prop` 的定义（`Statement` 类声明）。
        对应的可执行定理与证明见 `Proofs.lean` 与 `Proofs/`，定理名与这些陈述一一对应。
  英文：This file states each of the four consequences named in the Theory Card (equilibrium point,
        strict monotonicity, small-overpotential linearization, Tafel exponential limit) and the
        interface lemmas needed for relation analysis as `Prop`-valued definitions. The executable
        theorems and their proofs live in `Proofs.lean` and `Proofs/`, with matching names.
-/
import Definitions
import Mathlib.Analysis.Asymptotics.Lemmas

namespace ChemLean.Theory.BV

open ButlerVolmer Filter
open scoped Topology

noncomputable section

/-! ### 正性引理（接口） / Positivity lemmas (interface) -/

/-- $R T > 0$。 / $R T > 0$. -/
def RT_pos_statement (M : ButlerVolmer) : Prop := 0 < M.constants.R * M.T

/-- $a = \alpha_a n F/(RT) > 0$。 / $a = \alpha_a n F/(RT) > 0$. -/
def anodicRate_pos_statement (M : ButlerVolmer) : Prop := 0 < M.anodicRate

/-- $c = \alpha_c n F/(RT) > 0$。 / $c = \alpha_c n F/(RT) > 0$. -/
def cathodicRate_pos_statement (M : ButlerVolmer) : Prop := 0 < M.cathodicRate

/-- 两系数之和 $a + c > 0$。 / $a+c>0$. -/
def rateSum_pos_statement (M : ButlerVolmer) : Prop := 0 < M.anodicRate + M.cathodicRate

/-- 线性化斜率 $j_0 (a+c) > 0$。 / Linearized slope $j_0(a+c)>0$. -/
def linearSlope_pos_statement (M : ButlerVolmer) : Prop :=
  0 < M.j0 * (M.anodicRate + M.cathodicRate)

/-- 线性化斜率确为 $j_0(\alpha_a+\alpha_c)nF/(RT)$，即 $a+c=(\alpha_a+\alpha_c)nF/(RT)$。
    The linearized slope is exactly $j_0(\alpha_a+\alpha_c)nF/(RT)$, i.e. $a+c=(\alpha_a+\alpha_c)nF/(RT)$. -/
def linearSlope_eq_statement (M : ButlerVolmer) : Prop :=
  M.j0 * (M.anodicRate + M.cathodicRate)
    = M.j0 * ((M.alphaA + M.alphaC) * M.n * M.constants.F / (M.constants.R * M.T))

/-! ### 卡片结论 / Card conclusions -/

/-- **平衡点**：$j(0)=0$，且外电势等于平衡电势时电流密度为零。
    **Equilibrium point**: $j(0)=0$, and the current density vanishes at the equilibrium potential. -/
def current_zero_statement (M : ButlerVolmer) (E_eq : ℝ) : Prop :=
  M.current 0 = 0 ∧ M.currentAtPotential E_eq E_eq = 0

/-- **严格单调性**：$j$ 在 $\eta$ 上严格递增，因而单射。
    **Strict monotonicity**: $j$ is strictly increasing in $\eta$, hence injective. -/
def current_strictMono_statement (M : ButlerVolmer) : Prop :=
  StrictMono M.current ∧ Function.Injective M.current

/-- **小过电位线性化**：$j(\eta) - j_0(a+c)\eta = o(\eta)$ 当 $\eta\to 0$；
    从而 $j(\eta)/\eta\to j_0(a+c)$（$\eta\to0$，$\eta\neq0$），其中 $a+c=(\alpha_a+\alpha_c)nF/(RT)$。
    **Small-overpotential linearization**: $j(\eta)-j_{\mathrm{lin}}(\eta)=o(\eta)$ as $\eta\to 0$;
    equivalently $j(\eta)/\eta\to j_0(a+c)$ with $a+c=(\alpha_a+\alpha_c)nF/(RT)$. -/
def current_linearization_statement (M : ButlerVolmer) : Prop :=
  (fun η : ℝ => M.current η - M.linearCurrent η) =o[nhds 0] (fun η : ℝ => η)
    ∧ Tendsto (fun η : ℝ => M.current η / η) (𝓝[≠] (0 : ℝ))
        (nhds (M.j0 * (M.anodicRate + M.cathodicRate)))

/-- **Tafel 指数极限**（阳极分支，$\eta\to+\infty$）：阳极指数支配，
    $j(\eta)/\left(j_0 e^{a\eta}\right)\to 1$，等价地 $\ln j(\eta) - a\eta\to\ln j_0$。
    **Tafel exponential limit** (anodic branch, $\eta\to+\infty$): $j/(j_0e^{a\eta})\to1$,
    equivalently $\ln j(\eta)-a\eta\to\ln j_0$. -/
def current_tafel_anodic_statement (M : ButlerVolmer) : Prop :=
  Tendsto (fun η : ℝ => M.current η / (M.j0 * Real.exp (M.anodicRate * η)))
      atTop (nhds 1)
    ∧ Tendsto (fun η : ℝ => Real.log (M.current η) - M.anodicRate * η) atTop
        (nhds (Real.log M.j0))

/-- **Tafel 指数极限**（阴极分支，$\eta\to-\infty$）：阴极指数支配，
    $-j(\eta)/\left(j_0 e^{-c\eta}\right)\to 1$，等价地 $\ln(-j(\eta)) + c\eta\to\ln j_0$。
    **Tafel exponential limit** (cathodic branch, $\eta\to-\infty$): $-j/(j_0e^{-c\eta})\to1$,
    equivalently $\ln(-j(\eta))+c\eta\to\ln j_0$. -/
def current_tafel_cathodic_statement (M : ButlerVolmer) : Prop :=
  Tendsto (fun η : ℝ => -M.current η / (M.j0 * Real.exp (-(M.cathodicRate * η))))
      atBot (nhds 1)
    ∧ Tendsto (fun η : ℝ => Real.log (-(M.current η)) + M.cathodicRate * η) atBot
        (nhds (Real.log M.j0))

/-- **外电势单调性**：$J(E)=j(\eta(E))$ 关于外电势 $E$ 严格递增。
    **Monotonicity in the applied potential**: $J(E)$ is strictly increasing in $E$. -/
def currentAtPotential_strictMono_statement (M : ButlerVolmer) (E_eq : ℝ) : Prop :=
  StrictMono (fun E => M.currentAtPotential E E_eq)

/-- **主定理陈述（合取形式）**：单步电子转移、$j_0,\alpha_a,\alpha_c,n,F,R,T>0$ 时，
    $j(0)=0$、$j$ 严格递增、小过电位线性化取 $j_0(\alpha_a+\alpha_c)nF/(RT)\,\eta$、
    且 $\eta\to+\infty$ / $\eta\to-\infty$ 时对应指数支配。
    **Main statement (conjunction)**: under $j_0,\alpha_a,\alpha_c,n,F,R,T>0$,
    $j(0)=0$, strict monotonicity, the small-overpotential linearization with slope
    $j_0(\alpha_a+\alpha_c)nF/(RT)$, and exponential domination in both limits. -/
def butler_volmer_main_statement (M : ButlerVolmer) : Prop :=
  M.current 0 = 0
    ∧ StrictMono M.current
    ∧ (fun η : ℝ => M.current η - M.linearCurrent η) =o[nhds 0] (fun η : ℝ => η)
    ∧ Tendsto (fun η : ℝ => M.current η / (M.j0 * Real.exp (M.anodicRate * η)))
        atTop (nhds 1)
    ∧ Tendsto (fun η : ℝ => -M.current η / (M.j0 * Real.exp (-(M.cathodicRate * η))))
        atBot (nhds 1)

end

end ChemLean.Theory.BV
