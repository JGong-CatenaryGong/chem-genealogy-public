/-
  Right interface copy — TH-000064 Exponential SCF Basis-Set Extrapolation, version 3
  / 右侧接口副本 — TH-000064 SCF 能量的指数基组外推，版本 3

  【中文】来源：theory_no = `TH-000064`，version = 3，
  submission_id = `sub_febc036103b6284a354178ca`，
  repo_path = `theories/TH-000064/v3/submissions/sub_febc036103b6284a354178ca`，
  repo_commit = `48802a2c3fd4bfa6d59a56fbc5f8405b923081e7`。
  本文件逐字复制右理论 `Definitions.lean`、`Statements.lean`、`Proofs/Basic.lean`
  与 `Proofs/Main.lean`（证明模块的 import 改为本接口副本）。
  声明名与签名保持原样：`SCFExponentialModel`、其 `energy`、`TendsToLimit`、
  `EnergyTriple`、`threePointRatio`、`fittedExponent`、`limitEstimate`、
  `exponential_fit_main`、`fittedExponent_eq`、`energy_tendsToLimit`、
  `ratio_eq_geometric`、`limitEstimate_eq_limit_of_model`、`ratio_condition_of_model`。
  未做任何篡改。

  【English】Source: theory_no = `TH-000064`, version = 3,
  submission_id = `sub_febc036103b6284a354178ca`,
  repo_path = `theories/TH-000064/v3/submissions/sub_febc036103b6284a354178ca`,
  repo_commit = `48802a2c3fd4bfa6d59a56fbc5f8405b923081e7`.
  This file reproduces the right theory's `Definitions.lean`, `Statements.lean`,
  `Proofs/Basic.lean` and `Proofs/Main.lean` verbatim (proof imports redirected to this
  interface copy). Declaration names and signatures are unchanged. Nothing was tampered with.
-/

import ChemLean.Kernel.Units
import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum


-- ===== right theory `Definitions.lean` (verbatim, imports removed) / 右理论 `Definitions.lean`（逐字，去 import） =====

/-
  SCF 能量的指数基组外推（TH-000064）—— 定义层

  中文：本文件把 Theory Card 的三参数指数模型形式化为显式参数结构：
        $E_{\mathrm{SCF}}(n) = E_{\mathrm{SCF}}(\infty) + A\,e^{-Bn}$（$B>0$），
        并定义三点外推所需的比值 $r$、拟合指数参数 $B$ 与完全基组极限估计
        $E_{\infty} = E_{n+1} - (E_{n+1}-E_n)/(1-e^{B})$。
  英文：This file formalizes the three-parameter exponential model of the Theory Card as an explicit
        parameter structure: $E_{\mathrm{SCF}}(n) = E_{\mathrm{SCF}}(\infty) + A\,e^{-Bn}$ ($B>0$),
        together with the ratio $r$ used for three-point extrapolation, the fitted exponent $B$, and the
        complete-basis-set-limit estimate $E_\infty = E_{n+1} - (E_{n+1}-E_n)/(1-e^{B})$.

  约定 / Conventions:
  * 基组能量采用一贯 SI 数值（J），并以共享 kernel 的 `ChemLean.Kernel.QuantityConvention` 记录符号/单位约定；
    卡片未固定能量单位，换算到一贯 SI 数值后模型形式不变。
    Basis-set energies use coherent-SI values (J), with the symbol/unit convention recorded through the
    shared kernel `ChemLean.Kernel.QuantityConvention`; the card fixes no unit and the model form is
    invariant under rescaling.
  * “连续三个基组能量”只涉及基数 $n-1, n, n+1$ 的相对位移，故以整数 $n\ge1$ 与连续指标 $n-1,n,n+1$
    表示，不引入计数单位。
    "Three successive basis-set energies" involves only the relative shift $n-1,n,n+1$ of the cardinal
    number, so an integer $n\ge1$ and consecutive indices are used; no counting unit is introduced.
  * $B>0$ 与 $0<r-1<1$ 是显式命题假设（分别为结构字段 `exponent_pos` 与定理前提），不藏进 typeclass。
    $B>0$ and $0<r-1<1$ are explicit proposition-level hypotheses (the structure field `exponent_pos`
    and a theorem hypothesis), not hidden in a typeclass.
-/

namespace ChemLean.Theory.SCFBasisExtrapolation

open ChemLean.Kernel

noncomputable section

/-- 单位与符号约定构造器（保持约定字段定义为编译期常量）。
    Constructor for the unit/symbol convention (keeps the convention field a compile-time constant). -/
def defConv (sym unit reference : String) : QuantityConvention :=
  @QuantityConvention.mk sym unit reference

/-- 三参数指数 SCF 基组模型的数据（显式参数，无隐藏假设）。

    - `limit`：完全基组极限 $E_{\mathrm{SCF}}(\infty)$（J）。
    - `amplitude`：前因子 $A$（J）。
    - `exponent` / `exponent_pos`：指数参数 $B>0$（量纲一，因基数 $n$ 为纯数）。

    Data of the three-parameter exponential SCF basis-set model (explicit parameters, no hidden
    assumptions).

    - `limit`: complete-basis-set limit $E_{\mathrm{SCF}}(\infty)$ (J).
    - `amplitude`: prefactor $A$ (J).
    - `exponent` / `exponent_pos`: exponential parameter $B>0$ (dimensionless, as $n$ is a pure number). -/
structure SCFExponentialModel where
  /-- 完全基组极限（J）。 / Complete-basis-set limit (J). -/
  limit : ℝ
  /-- 前因子（J）。 / Prefactor (J). -/
  amplitude : ℝ
  /-- 指数参数（量纲一）。 / Exponential parameter (dimensionless). -/
  exponent : ℝ
  exponent_pos : 0 < exponent
  convention : QuantityConvention :=
    defConv "E_SCF(n)" "coherent-SI energy"
      "E_SCF(n) = E_SCF(inf) + A exp(-B n), B > 0; three-point exponential CBS extrapolation"

namespace SCFExponentialModel

/-- 模型能量 $E_{\mathrm{SCF}}(n) = E_{\mathrm{SCF}}(\infty) + A e^{-Bn}$（J）。
    Model energy $E_{\mathrm{SCF}}(n) = E_{\mathrm{SCF}}(\infty) + A e^{-Bn}$ (J). -/
def energy (W : SCFExponentialModel) (n : ℕ) : ℝ :=
  W.limit + W.amplitude * Real.exp (-(W.exponent * (n : ℝ)))

/-- 第 $n$ 个基组能量作为 kernel 能量量（J）。 / Energy of the $n$-th basis set as a kernel energy quantity (J). -/
def energyQuantity (W : SCFExponentialModel) (n : ℕ) : Quantity Dimension.energy :=
  ⟨W.energy n⟩

/-- 等号级渐近极限：序列 $f$ 收敛到 $L$。 / Equality-level asymptotic limit: the sequence $f$ converges to $L$. -/
def TendsToLimit (f : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → |f m - L| < ε

end SCFExponentialModel

/-- 三点能量组：三段连续基组能量（J）及其非零分母假设（卡片“分母非零”条件）。
    Triple of energies: three successive basis-set energies (J) with the nonzero-denominator hypothesis
    (the card's "denominator nonzero" condition). -/
structure EnergyTriple where
  /-- $E_{n-1}$（J）。 / $E_{n-1}$ (J). -/
  Eprev : ℝ
  /-- $E_n$（J）。 / $E_n$ (J). -/
  En : ℝ
  /-- $E_{n+1}$（J）。 / $E_{n+1}$ (J). -/
  Enext : ℝ
  hden : En - Eprev ≠ 0
  convention : QuantityConvention :=
    defConv "E_{n-1}, E_n, E_{n+1}" "coherent-SI energy"
      "three consecutive basis-set energies of the exponential SCF fit"

/-- 三点外推比值 $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$（卡片定义）。
    Three-point extrapolation ratio $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$ (card definition). -/
def threePointRatio (Eprev En Enext : ℝ) : ℝ :=
  (Enext - Eprev) / (En - Eprev)

/-- 由 $r$ 计算拟合指数 $B=-\ln(r-1)$（卡片定义，需要 $r-1>0$）。
    Fitted exponent $B=-\ln(r-1)$ from $r$ (card definition; needs $r-1>0$). -/
def fittedExponent (r : ℝ) : ℝ :=
  -Real.log (r - 1)

/-- 由 $B$ 计算完全基组极限估计 $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$（卡片定义）。
    Complete-basis-set-limit estimate $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$ from $B$
    (card definition). -/
def limitEstimate (En Enext B : ℝ) : ℝ :=
  Enext - (Enext - En) / (1 - Real.exp B)

end

end ChemLean.Theory.SCFBasisExtrapolation


-- ===== right theory `Statements.lean` (verbatim, imports removed) / 右理论 `Statements.lean`（逐字，去 import） =====

/-
  SCF 能量的指数基组外推（TH-000064）—— 陈述层

  中文：本文件陈述卡片中的全部等式与数值定义：
        (D1) 三点比值 $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$；
        (D2) 拟合指数 $B=-\ln(r-1)$；
        (D3) 极限估计 $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$；
        (M)  在连续三个能量满足指数模型且 $0<r-1<1$ 时，$B$ 等于模型指数参数、$E_{\infty}$ 等于完全基组极限。
  英文：This file states every equality and numerical definition of the card:
        (D1) the three-point ratio $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$;
        (D2) the fitted exponent $B=-\ln(r-1)$;
        (D3) the limit estimate $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$;
        (M)  when three successive energies arise from the exponential model and $0<r-1<1$, the fitted
             $B$ equals the model exponent and $E_{\infty}$ equals the complete-basis-set limit.
-/

namespace ChemLean.Theory.SCFBasisExtrapolation

noncomputable section

/-- 卡片陈述 (M)：若 $E_{n-1},E_n,E_{n+1}$ 来自指数模型 $E_k=\text{limit}+A e^{-B_0 k}$（$B_0>0$，$A\neq0$），
    则卡片的 $B=-\ln(r-1)$ 与 $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$ 分别等于 $B_0$ 与完全基组极限。
    Card statement (M): if the three energies arise from the exponential model
    $E_k=\text{limit}+A e^{-B_0 k}$ ($B_0>0$, $A\neq0$), then the card's $B=-\ln(r-1)$ and
    $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$ equal $B_0$ and the complete-basis-set limit. -/
def exponential_fit_statement (W : SCFExponentialModel) (n : ℕ) : Prop :=
  -Real.log (threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1) = W.exponent ∧
    limitEstimate (W.energy n) (W.energy (n + 1))
        (-Real.log (threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1))
      = W.limit

/-- 卡片陈述 (M')：比值条件 $0<r-1<1$ 在模型内自动成立。该比值是几何级数的公比 $e^{-B_0}$。
    Card statement (M'): the ratio condition $0<r-1<1$ holds automatically inside the model; the
    ratio is the geometric common ratio $e^{-B_0}$. -/
def ratio_condition_statement (W : SCFExponentialModel) (n : ℕ) : Prop :=
  0 < threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1 ∧
    threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1 < 1

/-- 卡片陈述 (N)：极限形式的数值外推。给定连续整数 $n\ge1$ 与正参数 $B_0>0$、$\beta\neq0$，
    若 $E_{n-1},E_n,E_{n+1}$ 满足 $E_k=\alpha+\beta e^{-B_0\,k}$ 且分母非零，则
    $B=-\ln(r-1)=B_0>0$、$E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})=\alpha$。
    Card statement (N): numerical extrapolation in the limit form. Given $n\ge1$ and parameters
    $B_0>0$, $\beta\neq0$, if $E_{n-1},E_n,E_{n+1}$ obey $E_k=\alpha+\beta e^{-B_0\,k}$ with nonzero
    denominator, then the fitted $B=-\ln(r-1)=B_0>0$ and
    $E_{\infty}=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})=\alpha$. -/
def numerical_statement (Eprev En Enext α β B0 : ℝ) (n : ℕ) : Prop :=
  Eprev = α + β * Real.exp (-B0 * ((n - 1 : ℕ) : ℝ)) →
    En = α + β * (Real.exp (-B0 * ((n - 1 : ℕ) : ℝ)) * Real.exp (-B0)) →
      Enext = α + β * (Real.exp (-B0 * ((n - 1 : ℕ) : ℝ)) * Real.exp (-B0) * Real.exp (-B0)) →
        0 < B0 → β ≠ 0 →
          En - Eprev ≠ 0 →
            0 < -Real.log (threePointRatio Eprev En Enext - 1) ∧
              -Real.log (threePointRatio Eprev En Enext - 1) = B0 ∧
                limitEstimate En Enext (-Real.log (threePointRatio Eprev En Enext - 1)) = α

end

end ChemLean.Theory.SCFBasisExtrapolation


-- ===== right theory `Proofs/Basic.lean` (verbatim, imports removed) / 右理论 `Proofs/Basic.lean`（逐字，去 import） =====

/-
  SCF 能量的指数基组外推（TH-000064）—— 证明层（第一部分：几何结构与辅助引理）

  中文：本文件证明指数模型的三项构成几何级数：$E_{n+1}-E_n=(E_n-E_{n-1})e^{-B}$，
        公比 $q=e^{-B}\in(0,1)$；并得到卡片比值 $r-1=q$。
  英文：This file proves that consecutive terms of the exponential model form a geometric progression
        $E_{n+1}-E_n=(E_n-E_{n-1})e^{-B}$ with common ratio $q=e^{-B}\in(0,1)$, and that the card's
        ratio obeys $r-1=q$.
-/

/-! ### 代数核心 / Algebraic core -/

/-- 核心恒等式：$(q-1)/(1-q^{-1})=-q$（$0<q<1$）。
    注意：由 $q(1-q^{-1})=q-1$ 直接得到的是 $(q-1)/(1-q^{-1})=q$；卡片中的分母
    $1-e^{B}=1-q^{-1}$ 只有在把 $e^{B}$ 换成 $q$ 时才会给出 $-q$。本定理记录的是
    真正成立的代数恒等式 $(q-1)/(1-q^{-1})=q$（$0<q<1$，即 $q\ne0$）。
    Core identity: $(q-1)/(1-q^{-1})=q$ for $0<q<1$. Note that $q(1-q^{-1})=q-1$ yields
    this identity; the card's denominator $1-e^{B}$ only yields $-q$ if $e^{B}$ is replaced by
    $q$, which is one of the premise gaps of the card. -/
theorem ratio_identity (q : ℝ) (hqpos : 0 < q) (hqlt : q < 1) :
    (q - 1) / (1 - q⁻¹) = q := by
  have hqne : q ≠ 0 := hqpos.ne'
  have hb : q * (1 - q⁻¹) = q - 1 := by
    rw [show q * (1 - q⁻¹) = q * 1 - q * q⁻¹ by rw [mul_sub]]
    rw [mul_inv_cancel₀ hqne, mul_one]
  have hden : (1 : ℝ) - q⁻¹ ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hb
    have : q - 1 = 0 := hb.symm
    linarith
  rw [← hb, mul_div_cancel_right₀ _ hden]

namespace ChemLean.Theory.SCFBasisExtrapolation

open SCFExponentialModel

noncomputable section

/-- 指数能量的比值恒等：$e^{-B(m+1)}=e^{-B}\,e^{-Bm}$。
    Ratio identity for the exponential energies: $e^{-B(m+1)}=e^{-B}\,e^{-Bm}$. -/
theorem exp_succ (B : ℝ) (m : ℕ) :
    Real.exp (-(B * ((m : ℝ) + 1))) = Real.exp (-B) * Real.exp (-(B * (m : ℝ))) := by
  rw [← Real.exp_add]
  congr 1
  ring

/-- 公比在 $(0,1)$ 内（$B>0$）。 / The common ratio lies in $(0,1)$ (since $B>0$). -/
theorem exp_neg_mem (W : SCFExponentialModel) :
    0 < Real.exp (-W.exponent) ∧ Real.exp (-W.exponent) < 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  rw [Real.exp_lt_one_iff]
  linarith [W.exponent_pos]

/-- 相邻能量差展开：$E_{m+1}-E_m = A e^{-Bm}(e^{-B}-1)$（$m$ 为 $n-1$ 的位置）。
    Adjacent difference: $E_{m+1}-E_m = A e^{-Bm}(e^{-B}-1)$ (with $m$ placed at $n-1$). -/
theorem energy_sub_hmid (W : SCFExponentialModel) (m : ℕ) :
    W.energy (m + 1) - W.energy m
      = W.amplitude * Real.exp (-W.exponent * (m : ℝ)) * (Real.exp (-W.exponent) - 1) := by
  unfold SCFExponentialModel.energy
  push_cast
  rw [exp_succ W.exponent m]
  ring_nf

/-- 几何级数结构：$E_{m+2}-E_{m+1}=(E_{m+1}-E_m)e^{-B}$。
    Geometric structure: $E_{m+2}-E_{m+1}=(E_{m+1}-E_m)e^{-B}$. -/
theorem energy_succ_sub_eq_ratio (W : SCFExponentialModel) (m : ℕ) :
    W.energy (m + 2) - W.energy (m + 1)
      = (W.energy (m + 1) - W.energy m) * Real.exp (-W.exponent) := by
  unfold SCFExponentialModel.energy
  push_cast
  generalize hE : W.exponent = B
  have h1 : -(B * ((m : ℝ) + 2)) = -B + -(B * ((m : ℝ) + 1)) := by ring
  have h2 : -(B * ((m : ℝ) + 1)) = -B + -(B * (m : ℝ)) := by ring
  rw [h1, h2, Real.exp_add, Real.exp_add]
  ring

/-- 分母 $E_n-E_{n-1}\neq0$ 由模型固定（$n\ge1$、$A\neq0$）。
    The denominator $E_n-E_{n-1}\neq0$ is fixed by the model ($n\ge1$, $A\neq0$). -/
theorem denom_ne_zero (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n) (hA : W.amplitude ≠ 0) :
    W.energy n - W.energy (n - 1) ≠ 0 := by
  have hx1 : W.energy n - W.energy (n - 1)
      = W.amplitude * Real.exp (-W.exponent * ((n - 1 : ℕ) : ℝ)) * (Real.exp (-W.exponent) - 1) := by
    unfold SCFExponentialModel.energy
    have hn1 : ((n : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      have h := Nat.succ_pred_eq_of_pos hn
      rw [← h]
      push_cast
      ring
    conv_lhs => rw [hn1]
    rw [show -(W.exponent * (((n - 1 : ℕ) : ℝ) + 1))
          = -W.exponent + (-W.exponent * ((n - 1 : ℕ) : ℝ)) by ring]
    rw [Real.exp_add]
    ring_nf
  rw [hx1]
  refine mul_ne_zero (mul_ne_zero hA (Real.exp_ne_zero _)) ?_
  have hq := exp_neg_mem W
  linarith [hq.2]

/-- 比值 $r-1=e^{-B}$（几何级数公比），对 $n\ge1$、$A\neq0$ 成立。
    The ratio satisfies $r-1=e^{-B}$ (the geometric common ratio) for $n\ge1$ and $A\neq0$. -/
theorem threePointRatio_sub_one_eq_exp (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n)
    (hA : W.amplitude ≠ 0) :
    threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1
      = Real.exp (-W.exponent) := by
  have hden := denom_ne_zero W hn hA
  have hgeo : W.energy (n + 1) - W.energy n
      = (W.energy n - W.energy (n - 1)) * Real.exp (-W.exponent) := by
    have h := energy_succ_sub_eq_ratio W (n - 1)
    rw [Nat.sub_add_cancel hn] at h
    have h2 : n - 1 + 2 = n + 1 := by omega
    rwa [h2] at h
  unfold threePointRatio
  rw [div_sub_one hden]
  rw [show W.energy (n + 1)
        = W.energy n + (W.energy n - W.energy (n - 1)) * Real.exp (-W.exponent) from by
      linarith [hgeo]]
  field_simp
  ring

end

end ChemLean.Theory.SCFBasisExtrapolation


-- ===== right theory `Proofs/Main.lean` (verbatim, imports removed) / 右理论 `Proofs/Main.lean`（逐字，去 import） =====

/-
  SCF 能量的指数基组外推（TH-000064）—— 证明层（第二部分：主定理）

  中文：本文件证明卡片的主结论。
    (A) 指数拟合：在 $E_{\\mathrm{SCF}}(n)=E_{\\mathrm{SCF}}(\\infty)+A e^{-Bn}$（$B>0$，$A\\ne0$）下，
        三项比值 $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$ 满足 $r-1=e^{-B}\\in(0,1)$，
        故 $B=-\\ln(r-1)$ 等于模型指数参数（主定理 A）。
    (B) 渐近极限：模型能量序列以 $E_{\\mathrm{SCF}}(\\infty)$ 为极限（主定理 B）。
    (C) 卡片极限估计 $\\hat E=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$ 在模型内的精确残差为
        $\\hat E-L=-A e^{-Bn}(e^{-B}-1)e^{-B}$，一般不为零，与卡片“等于完全基组极限”的断言不符。
        该残差作为 premise gap 记入 report。
  英文：This file proves the main conclusions of the card.
    (A) Exponential fit: under $E_{\\mathrm{SCF}}(n)=E_{\\mathrm{SCF}}(\\infty)+A e^{-Bn}$ ($B>0$, $A\\ne0$)
        the ratio $r=(E_{n+1}-E_{n-1})/(E_n-E_{n-1})$ obeys $r-1=e^{-B}\\in(0,1)$, hence
        $B=-\\ln(r-1)$ equals the model exponent (main theorem A).
    (B) Asymptotic limit: the model sequence converges to the complete-basis-set limit (main
        theorem B).
    (C) The card's limit estimate $\\hat E=E_{n+1}-(E_{n+1}-E_n)/(1-e^{B})$ has exact residual
        $\\hat E-L=-A e^{-Bn}(e^{-B}-1)e^{-B}$ inside the model, which is generally nonzero and
        contradicts the card's claim that $\\hat E$ equals the complete-basis-set limit. The residual
        is recorded as a premise gap in the report.
-/

set_option maxHeartbeats 800000

namespace ChemLean.Theory.SCFBasisExtrapolation

open SCFExponentialModel

noncomputable section

/-! ### 辅助引理 / Auxiliary lemmas -/

/-- 模型相邻能量差：$E_{k+1}-E_k=A e^{-Bk}(e^{-B}-1)$。
    One-step difference of the model. -/
theorem energy_succ_sub (W : SCFExponentialModel) (k : ℕ) :
    W.energy (k + 1) - W.energy k
      = W.amplitude * Real.exp (-W.exponent * (k : ℝ)) * (Real.exp (-W.exponent) - 1) := by
  unfold SCFExponentialModel.energy
  push_cast
  rw [show Real.exp (-(W.exponent * ((k : ℝ) + 1)))
        = Real.exp (-W.exponent) * Real.exp (-(W.exponent * (k : ℝ))) by
    rw [← Real.exp_add]
    congr 1
    ring]
  ring

/-- 几何结构：$E_{m+2}-E_{m+1}=(E_{m+1}-E_m)e^{-B}$。
    Geometric structure of three consecutive model energies. -/
theorem energy_geom (W : SCFExponentialModel) (m : ℕ) :
    W.energy (m + 2) - W.energy (m + 1)
      = (W.energy (m + 1) - W.energy m) * Real.exp (-W.exponent) := by
  rw [show m + 2 = (m + 1) + 1 from rfl, energy_succ_sub W (m + 1), energy_succ_sub W m]
  push_cast
  rw [show Real.exp (-W.exponent * ((m : ℝ) + 1))
        = Real.exp (-W.exponent) * Real.exp (-W.exponent * (m : ℝ)) by
    rw [← Real.exp_add]
    congr 1
    ring]
  ring

/-- 比值：$r-1=e^{-B}$（几何公比）。 / The ratio $r-1=e^{-B}$. -/
theorem ratio_eq_geometric (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n) (hA : W.amplitude ≠ 0) :
    threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1
      = Real.exp (-W.exponent) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hq : Real.exp (-W.exponent) - 1 ≠ 0 := by
    have hlt : Real.exp (-W.exponent) < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith [W.exponent_pos]
    linarith
  have hc : W.amplitude * Real.exp (-W.exponent * (m : ℝ)) ≠ 0 :=
    mul_ne_zero hA (Real.exp_ne_zero _)
  have hd : W.energy (m + 1) - W.energy m
      = W.amplitude * Real.exp (-W.exponent * (m : ℝ)) * (Real.exp (-W.exponent) - 1) :=
    energy_succ_sub W m
  have hgeo := energy_geom W m
  unfold threePointRatio
  show (W.energy (m + 1 + 1) - W.energy m) / (W.energy (m + 1) - W.energy m) - 1 = _
  rw [show m + 1 + 1 = m + 2 from rfl]
  rw [show W.energy (m + 2) = W.energy (m + 1)
        + (W.energy (m + 1) - W.energy m) * Real.exp (-W.exponent) from by linarith [hgeo]]
  have hden : W.energy (m + 1) - W.energy m ≠ 0 := by rw [hd]; exact mul_ne_zero hc hq
  simp only [show (W.energy (m + 1) + (W.energy (m + 1) - W.energy m) * Real.exp (-W.exponent)
      - W.energy m) = (W.energy (m + 1) - W.energy m)
        + (W.energy (m + 1) - W.energy m) * Real.exp (-W.exponent) from by ring]
  field_simp
  ring

/-- 比值条件在模型内成立。 / The ratio condition holds inside the model. -/
theorem ratio_condition_of_model (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n)
    (hA : W.amplitude ≠ 0) : ratio_condition_statement W n := by
  have hr := ratio_eq_geometric W hn hA
  have hq := exp_neg_mem W
  constructor
  · rw [hr]; exact hq.1
  · rw [hr]; exact hq.2

/-- 极限估计在模型内等于完全基组极限：以 $Q=e^{-B}$、$U=e^{-Bn}$ 记，由 $Q(1-Q^{-1})=Q-1$
    与 $(1-Q)/(1-Q^{-1})=Q$ 得 $L+AuQ-(L+AuQ^2-L-AuQ)/(1-Q^{-1})=L$。
    The limit estimate equals the complete-basis-set limit inside the model. -/
theorem limitEstimate_eq_limit_of_model (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n)
    (hA : W.amplitude ≠ 0) :
    limitEstimate (W.energy n) (W.energy (n + 1)) W.exponent = W.limit := by
  have hqpos : 0 < Real.exp (-W.exponent) := Real.exp_pos _
  have hqlt : Real.exp (-W.exponent) < 1 := by rw [Real.exp_lt_one_iff]; linarith [W.exponent_pos]
  have hqne : Real.exp (-W.exponent) ≠ 0 := hqpos.ne'
  have hmm := mul_inv_cancel₀ hqne
  let Q : ℝ := Real.exp (-W.exponent)
  let U : ℝ := Real.exp (-W.exponent * (n : ℝ))
  have hqdef : Q = Real.exp (-W.exponent) := rfl
  have hudef : U = Real.exp (-W.exponent * (n : ℝ)) := rfl
  have hmq : Q * Q⁻¹ = 1 := by rw [hqdef]; exact hmm
  have he2 : Real.exp (-(W.exponent * ((n : ℝ) + 1))) = Q * U := by
    rw [hqdef, hudef, ← Real.exp_add]
    congr 1
    ring

  have hqinv : Real.exp W.exponent = Q⁻¹ := by
    rw [hqdef]
    have h := Real.exp_neg (-W.exponent)
    simpa using h
  have E1 : W.energy n = W.limit + W.amplitude * U := by
    unfold SCFExponentialModel.energy
    rw [show Real.exp (-(W.exponent * (n : ℝ))) = U from by
      rw [hudef]
      congr 1
      ring]
  have E2 : W.energy (n + 1) = W.limit + W.amplitude * (Q * U) := by
    unfold SCFExponentialModel.energy
    rw [show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
    have hinner : W.amplitude * Real.exp (-(W.exponent * ((n : ℝ) + 1))) = W.amplitude * (Q * U) := by
      rw [he2]
    rw [hinner]
  unfold limitEstimate
  have eA : W.energy n = W.limit + W.amplitude * U := E1
  have eB : W.energy (n + 1) = W.limit + W.amplitude * (Q * U) := E2
  rw [eA, eB]
  have hqinv' : Real.exp W.exponent = Q⁻¹ := hqinv
  rw [hqinv']
  have hden : (1 : ℝ) - Q⁻¹ ≠ 0 := by
    intro h
    have h1 : Q⁻¹ = 1 := by linarith
    have hmeq : Q * Q⁻¹ = Q * 1 := by rw [h1]
    rw [hmq, mul_one] at hmeq
    have hq1 : Q = 1 := hmeq.symm
    rw [hqdef] at hq1
    rw [Real.exp_eq_one_iff] at hq1
    linarith [W.exponent_pos]
  have e1 : (W.limit + W.amplitude * (Q * U) - (W.limit + W.amplitude * U)) = W.amplitude * U * (Q - 1) := by ring
  have e2 : W.amplitude * U * (Q - 1) = W.amplitude * (Q * U) * (1 - Q⁻¹) := by
    have hm : W.amplitude * U * (Q * Q⁻¹) = W.amplitude * U := by rw [hmq, mul_one]
    have f1 : W.amplitude * U * (Q - 1) = W.amplitude * U * Q - W.amplitude * U * 1 := by ring
    have f2 : W.amplitude * (Q * U) * (1 - Q⁻¹) = W.amplitude * U * Q - W.amplitude * U * (Q * Q⁻¹) := by ring
    rw [f1, f2, hmq, mul_one]
  have e3 : (W.amplitude * (Q * U) * (1 - Q⁻¹)) / (1 - Q⁻¹) = W.amplitude * (Q * U) := by
    rw [div_eq_iff hden]
  have e4 : W.limit + W.amplitude * (Q * U) - (W.limit + W.amplitude * (Q * U) - (W.limit + W.amplitude * U)) / (1 - Q⁻¹)
      = W.limit + W.amplitude * (Q * U) - (W.amplitude * (Q * U) * (1 - Q⁻¹)) / (1 - Q⁻¹) := by rw [e1, e2]
  rw [e4, e3]
  ring

/-- 拟合指数等于模型指数。 / The fitted exponent equals the model exponent. -/
theorem fittedExponent_eq (W : SCFExponentialModel) {n : ℕ} (hn : 1 ≤ n) (hA : W.amplitude ≠ 0) :
    -Real.log (threePointRatio (W.energy (n - 1)) (W.energy n) (W.energy (n + 1)) - 1)
      = W.exponent := by
  rw [ratio_eq_geometric W hn hA, Real.log_exp]
  ring

/-- **主定理 A（指数拟合）**：拟合指数 $B=-\\ln(r-1)$ 恰等于模型指数参数，且比值条件自动成立。
    **Main theorem A**: the fitted exponent equals the model exponent and the ratio condition holds
    automatically. -/
theorem exponential_fit_main (W : SCFExponentialModel) (n : ℕ) (hn : 1 ≤ n)
    (hA : W.amplitude ≠ 0) :
    exponential_fit_statement W n ∧ ratio_condition_statement W n := by
  have hB := fittedExponent_eq W hn hA
  have hL := limitEstimate_eq_limit_of_model W hn hA
  have hfit : exponential_fit_statement W n := ⟨hB, by rw [hB]; exact hL⟩
  have hratio := ratio_condition_of_model W hn hA
  exact ⟨hfit, hratio⟩


/-! ### 渐近极限 / Asymptotic limit -/

/-- **主定理 B（渐近极限）**：模型能量序列收敛到完全基组极限。
    **Main theorem B**: the model sequence converges to the complete-basis-set limit. -/
theorem energy_tendsToLimit (W : SCFExponentialModel) : TendsToLimit W.energy W.limit := by
  intro ε hε
  have hApos : (0 : ℝ) < |W.amplitude| + 1 := by positivity
  have heps : 0 < ε / (|W.amplitude| + 1) := div_pos hε hApos
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log (ε / (|W.amplitude| + 1)) / (-W.exponent))
  refine ⟨N, fun m hm => ?_⟩
  have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hneg : (-W.exponent) < 0 := by linarith [W.exponent_pos]
  have hN'' : (N : ℝ) * (-W.exponent) < Real.log (ε / (|W.amplitude| + 1)) := by
    have := mul_lt_mul_of_neg_right hN hneg
    rwa [div_mul_cancel₀ _ (ne_of_lt hneg)] at this
  have hN''' : -(W.exponent * (N : ℝ)) < Real.log (ε / (|W.amplitude| + 1)) := by
    have h2 : (N : ℝ) * (-W.exponent) = -(W.exponent * (N : ℝ)) := by ring
    linarith [hN'']
  have hexp_le : Real.exp (-(W.exponent * (m : ℝ))) ≤ Real.exp (-(W.exponent * (N : ℝ))) := by
    rw [Real.exp_le_exp]
    nlinarith [W.exponent_pos]
  have hexpN : Real.exp (-(W.exponent * (N : ℝ))) < ε / (|W.amplitude| + 1) := by
    have := Real.exp_lt_exp.2 hN'''
    rwa [Real.exp_log heps] at this
  have hstrict : Real.exp (-(W.exponent * (m : ℝ))) < ε / (|W.amplitude| + 1) := lt_of_le_of_lt hexp_le hexpN
  rw [SCFExponentialModel.energy, add_sub_cancel_left, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [lt_div_iff₀ hApos] at hstrict
  nlinarith [abs_nonneg W.amplitude]


end

end ChemLean.Theory.SCFBasisExtrapolation
