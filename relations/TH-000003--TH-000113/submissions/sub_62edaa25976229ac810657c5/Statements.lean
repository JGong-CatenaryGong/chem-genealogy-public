/-
  Statements.lean — 陈述层 / statement layer
  TH-000003 (Eyring) ⟷ TH-000113 (STAB)

  中文：本文件定义
    (A) 两侧定理的假设打包（`LeftHyp` 精确对应左方定理的参数，`RightHyp` 精确对应右方
        `STAB.stable_responses` 的显式参数），
    (B) 三条跨侧陈述：响应识别（`ResponseIdentification`）、可观测量恒等式
        （`ResponseIdentity_statement`）、响应平移不变性（`ResponseInvariance_statement`），
    (C) 可区分性边界（`kappa_confusion_counterexample`）与一个非空具体见证
        （`witness`，含两侧假设全部可满足的具体数据）。
  英文：Packs the hypotheses of both sides' theorems (`LeftHyp`, `RightHyp`), states the three
        cross-side statements, the distinguishability boundary, and a non-empty concrete witness.
-/
import Definitions

set_option maxHeartbeats 0

namespace ChemRelation

open ChemLean.Kernel Filter
open ChemLean.Theory.Eyring
open scoped Topology

noncomputable section

/-! ## (A) 假设打包 / Hypothesis bundles -/

/-- 左方假设：即 `ChemLean.Theory.Eyring.EyringModel` 的全部字段（`T>0`、`kB>0`、`h>0`、`κ>0`、任意 `ΔG‡`）。
    Left hypotheses: exactly the fields of `EyringModel`. 已在 `model` 中携带。
    Carried by `model`; this predicate records the positivity content explicitly. -/
def LeftHyp (M : EyringModel) : Prop :=
  0 < M.T ∧ 0 < M.constants.kB ∧ 0 < M.constants.h ∧ 0 < M.kappa

theorem LeftHyp_iff (M : EyringModel) : LeftHyp M :=
  ⟨M.T_pos, M.constants.kB_pos, M.constants.h_pos, M.kappa_pos⟩

/-- 右方假设：`STAB.stable_responses` 的**全部**显式前提（光滑性、曲率、熵律、体积坐标、压力律、
    恒等式 `cp - cv = T V α²/κ_T`）。不含任何关于左侧 `ΔG‡`、`κ` 的前提，正是这一点使跨侧恒等式
    成为可再生结论而非假设。
    Right hypotheses: *all* explicit premises of `STAB.stable_responses`. None refers to the left
    `ΔG‡` or transmission coefficient — precisely what makes the cross-side identities conclusions. -/
structure RightHyp (c : Candidate) (F : ℝ → ℝ → ℝ) (fTT fVV cp : ℝ) : Prop where
  thermal_smooth : ∀ᶠ t in 𝓝 c.state.T, DifferentiableAt ℝ (fun u => F u c.state.V) t
  volume_smooth : ∀ᶠ v in 𝓝 c.state.V, DifferentiableAt ℝ (F c.state.T) v
  thermal_curv : HasDerivAt (deriv (fun t => F t c.state.V)) fTT c.state.T
  volume_curv : HasDerivAt (deriv (F c.state.T)) fVV c.state.V
  concave : fTT < 0
  convex : 0 < fVV
  entropy_law :
    (fun t => c.entropy t c.state.V) =ᶠ[𝓝 c.state.T] (fun t => -deriv (fun u => F u c.state.V) t)
  state_vol : c.volume c.state.T c.state.P = c.state.V
  pressure_law : (fun p => deriv (F c.state.T) (c.volume c.state.T p)) =ᶠ[𝓝 c.state.P] (fun p => -p)
  inverse_smooth : DifferentiableAt ℝ (c.volume c.state.T) c.state.P
  expansion_smooth : DifferentiableAt ℝ (fun t => c.volume t c.state.P) c.state.T
  identity : cp - STAB.cv c.state c.entropy
    = c.state.T * c.state.V * (STAB.alpha c.state c.volume)^2 / STAB.kappa c.state c.volume

/-- 调用右方主定理：把 `RightHyp` 与 `Candidate` 喂给 `STAB.stable_responses`。
    Feed the right main theorem `STAB.stable_responses`. -/
theorem right_main (c : Candidate) (F : ℝ → ℝ → ℝ) (fTT fVV cp : ℝ)
    (h : RightHyp c F fTT fVV cp) :
    0 < STAB.cv c.state c.entropy ∧ 0 < STAB.kappa c.state c.volume
      ∧ STAB.cv c.state c.entropy ≤ cp
      ∧ (cp = STAB.cv c.state c.entropy ↔ STAB.alpha c.state c.volume = 0) :=
  STAB.stable_responses c.state F c.entropy c.volume fTT fVV cp
    h.thermal_smooth h.volume_smooth h.thermal_curv h.volume_curv h.concave h.convex
    h.entropy_law h.state_vol h.pressure_law h.inverse_smooth h.expansion_smooth h.identity

/-- 调用左方主定理：`eyring_main` 的合取投影（频率因子、指数因子、实际速率的闭式）。
    Feed the left main theorem `eyring_main`, projected to the closed form of the rate. -/
theorem left_main (M : EyringModel) :
    M.rate = M.kappa * (M.constants.kB * M.T / M.constants.h)
        * Real.exp (-(M.deltaG / (M.constants.kB * M.T))) ∧ 0 < M.rate :=
  ⟨(eyring_main M).1, (eyring_main M).2.2.2.2⟩

/-! ## (B) 跨侧陈述 / Cross-side statements -/

/-- **响应识别**：右方温度梯度与左方活化能标度由**同一** `k_B T` 生成。
    **Response identification**: the right thermal gradient and the left activation scale come from
    the same $k_B T$. -/
def ResponseIdentification (c : Candidate) : Prop :=
  map_T c = c.state.T ∧ map_kB c = c.model.constants.kB ∧ map_kB c * map_T c = c.model.constants.kB * c.state.T

/-- **可观测量恒等式**：在桥 B2 下，状态处吉布斯函数的温度导数（$=G_T$）与左侧速率闭式中的
    活化因子 $\exp(-\Delta G^\ddagger/(k_BT))$ 之间存在精确恒等式
    $k_{\mathrm{ideal}} = (k_BT/h)\cdot e^{-G_T/(k_BT)}$，其中 $G_T = S + T S_T + V$（$P=1$ 标度）。
    **Observable identity**: under B2 the temperature derivative of the state Gibbs function and the
    left activation factor satisfy an exact identity, so a measurable response (thermal expansion,
    via $F_{TV}$) and the rate constant share one potential. -/
def ResponseIdentity_statement (c : Candidate) (F : ℝ → ℝ → ℝ) : Prop :=
  bridge_deltaG_from_state c F →
    c.model.idealRate
      = (c.model.constants.kB * c.model.T / c.model.constants.h)
        * Real.exp (-((F c.state.T c.state.V + c.state.T * c.state.V) / (c.model.constants.kB * c.model.T)))

/-- **响应平移不变性**：把右方熵函数整体平移常数 $c_0$（不改变任何正定响应判据的"符号结构"但改变
    $F$ 的数值），若以 $G = F + TV$ 的数值直接充当 $\Delta G^\ddagger$，则左侧速率会改变；这说明
    桥前提的有效范围只在"$F$ 取定"的势标度上，不是对响应函数空间的自然不变性质。
    **Response translation**: shifting the potential by a constant (or the entropy by a constant) changes
    the numeric value coupled to $\Delta G^\ddagger$ but not the stability response signs; recorded as a
    limitation of the bridge. -/
def ResponseInvariance_statement (c : Candidate) (F F' : ℝ → ℝ → ℝ) (a : ℝ) : Prop :=
  (∀ t v, F' t v = F t v + a) →
    c.model.idealRate
      = (c.model.constants.kB * c.model.T / c.model.constants.h)
        * Real.exp (-((F' c.state.T c.state.V + c.state.T * c.state.V) / (c.model.constants.kB * c.model.T)))
      ↔ a = 0

/-! ## (C) 可区分性边界与非空见证 / Distinguishability boundary and non-empty witness -/

/-- 具体见证状态：$T=1$、$V=1$、$P=1$（kernel `ThermoState`，要求正 T,P,V）。
    Concrete witness state: T = V = P = 1. -/
def witnessState : ThermoState where
  T := 1
  P := 1
  V := 1
  U := 0
  H := 1
  S := 1
  A := -1
  G := 0
  T_pos := by norm_num
  P_pos := by norm_num
  V_pos := by norm_num

/-- 见证用的 Eyring 模型：$k_B=h=T=1$（频率因子 $1$）、$\Delta G^\ddagger=0$、$\kappa=2$，
    故 $k_{\mathrm{ideal}}=1$、$k=2$，且 $\Delta G^\ddagger = F(T,V)+TV = 0 + 1 = 1$ 需另取参数；
    此处取 $\Delta G^\ddagger = 1$ 使 $k_{\mathrm{ideal}} = e^{-1}$，配合见证势 $F$ 使 B2 成立。
    Witness Eyring model with $k_B=h=T=1$, $\Delta G^\ddagger = 1$, $\kappa = 2$. -/
def witnessModel : EyringModel where
  constants :=
    { R := 1, F := 1, kB := 1, NA := 1, eCharge := 1, h := 1, cLight := 1
      R_pos := by norm_num, F_pos := by norm_num, kB_pos := by norm_num
      NA_pos := by norm_num, eCharge_pos := by norm_num, h_pos := by norm_num
      cLight_pos := by norm_num, R_eq := by norm_num, F_eq := by norm_num }
  T := 1
  T_pos := by norm_num
  deltaG := -4
  kappa := 2
  kappa_pos := by norm_num

/-- 见证势 $F(t,v) = (v^2-t^2)/2+t v-3v-t-2$（与右方 `negative_expansion_example` 相同）。
    Witness potential, identical to the right `negative_expansion_example`. -/
def witnessF : ℝ → ℝ → ℝ := fun t v => (v*v - t*t)/2 + t*v - 3*v - t - 2

/-- 见证熵 $S(t,v) = -F_T = t - v + 1$（由势 $F$ 的 $t$ 偏导精确给出，且 $∇S$ 非零，保证压力律）。
    Witness entropy $S(t,v) = -F_T = t - v + 1$. -/
def witnessS : ℝ → ℝ → ℝ := fun t v => t - v + 1

/-- 见证体积坐标 $V(t,p) = 3-t-p$（$∂_p V = -1/2 
eq 0$，避免 $fVV\cdot V_p=-1$ 的退化）。
    **不是 B2 的反例**：B2 本身不含任何体积坐标约束，体积坐标只用于右方 `state_vol`/`pressure_law`。
    Witness volume chart $V(t,p) = 3-t-p$ (slope $-1/2$, non-degenerate). -/
def witnessVol : ℝ → ℝ → ℝ := fun t p => 3 - t - p

/-- 见证候选点。 / Witness candidate point. -/
def witness : Candidate where
  state := witnessState
  model := witnessModel
  entropy := witnessS
  volume := witnessVol
  state_matches := by rfl

end

end ChemRelation
