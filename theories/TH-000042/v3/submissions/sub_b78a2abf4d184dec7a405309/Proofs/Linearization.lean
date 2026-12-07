/-
  Butler–Volmer 方程（TH-000042）—— 证明层（第二部分）

  中文：因子分解、指数衰减极限、小过电位线性化与 Tafel 指数极限的完整证明。
  英文：Complete proofs of the factorizations, the exponential decay limit, the
        small-overpotential linearization and the Tafel exponential limits.

  实现约定 / Implementation notes:
  * 唯一分析输入是 $\lim_{y\to0,y\neq0}(e^y-1)/y=1$（`exp_sub_one_div_tendsto_one`，
    由 `Real.hasDerivAt_exp` 的 `slope` 极限给出）。
    The only analytic input is $\lim_{y\to0,y\neq0}(e^y-1)/y=1$.
  * 使用嵌套复合 `g ∘ f`（而不是 `Tendsto.comp` 的 `g.comp f` 记法）以匹配 `Function.comp`。
    Limits are stated with explicit `Function.comp` so that `Tendsto.comp` unifies.
-/
import Proofs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Field

namespace ChemLean.Theory.BV

open ButlerVolmer Filter Asymptotics Metric Function
open scoped Topology

noncomputable section

set_option maxHeartbeats 1000000

/-! ### 因子分解 / Factorizations -/

/-- $j(\eta) = j_0 e^{a\eta}\left(1 - e^{-(a+c)\eta}\right)$。 / $j=j_0e^{a\eta}(1-e^{-(a+c)\eta})$. -/
theorem current_factor (M : ButlerVolmer) (η : ℝ) :
    M.current η
      = M.j0 * Real.exp (M.anodicRate * η)
          * (1 - Real.exp (-((M.anodicRate + M.cathodicRate) * η))) := by
  unfold ButlerVolmer.current ButlerVolmer.anodicCurrent ButlerVolmer.cathodicCurrent
  have h : Real.exp (-(M.cathodicRate * η))
      = Real.exp (M.anodicRate * η) * Real.exp (-((M.anodicRate + M.cathodicRate) * η)) := by
    rw [← Real.exp_add]; ring_nf
  rw [h]; ring

/-- $j(\eta) = -j_0 e^{-c\eta}\left(1 - e^{(a+c)\eta}\right)$。 / $j=-j_0e^{-c\eta}(1-e^{(a+c)\eta})$. -/
theorem current_factor_cathodic (M : ButlerVolmer) (η : ℝ) :
    M.current η
      = -(M.j0 * Real.exp (-(M.cathodicRate * η))
          * (1 - Real.exp ((M.anodicRate + M.cathodicRate) * η))) := by
  unfold ButlerVolmer.current ButlerVolmer.anodicCurrent ButlerVolmer.cathodicCurrent
  have h : Real.exp (M.anodicRate * η)
      = Real.exp (-(M.cathodicRate * η)) * Real.exp ((M.anodicRate + M.cathodicRate) * η) := by
    rw [← Real.exp_add]; ring_nf
  rw [h]; ring

/-! ### 指数衰减极限 / Exponential decay limits -/

/-- $e^{-x}\to 0$ 当 $x\to+\infty$。 / $e^{-x}\to0$ as $x\to+\infty$. -/
theorem exp_neg_tendsto_zero :
    Tendsto (fun x : ℝ => Real.exp (-x)) atTop (nhds 0) :=
  Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot

/-- $1-e^{-x}\to 1$ 当 $x\to+\infty$。 / $1-e^{-x}\to1$ as $x\to+\infty$. -/
theorem one_sub_exp_decay : Tendsto (fun x : ℝ => 1 - Real.exp (-x)) atTop (nhds 1) := by
  have h : Tendsto (fun x : ℝ => (1 : ℝ) - Real.exp (-x)) atTop (nhds ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub exp_neg_tendsto_zero
  simpa using h

/-- $\log(1-e^{-x})\to 0$ 当 $x\to+\infty$。 / $\log(1-e^{-x})\to 0$ as $x\to+\infty$. -/
theorem log_one_sub_exp_decay :
    Tendsto (fun x : ℝ => Real.log (1 - Real.exp (-x))) atTop (nhds 0) := by
  have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp one_sub_exp_decay
  convert h using 1
  · funext x; rfl
  · rw [Real.log_one]

/-! ### 小过电位线性化 / Small-overpotential linearization -/

/-- $\eta\neq0$ 时 $j(\eta)\neq0$（由严格单调与 $j(0)=0$）。
    $j(\eta)\neq0$ for $\eta\neq0$ (from strict monotonicity and $j(0)=0$). -/
theorem current_ne_zero {M : ButlerVolmer} {η : ℝ} (h : η ≠ 0) : M.current η ≠ 0 := by
  have h0 : M.current 0 = 0 := (current_zero M 0).1
  intro hc
  apply h
  refine (current_strictMono M).1.injective ?_
  rw [hc, h0]

/-- $(e^{y}-1)/y\to 1$ 当 $y\to0$、$y\neq0$。 / $(e^y-1)/y\to1$ as $y\to0$, $y\neq0$. -/
theorem exp_sub_one_div_tendsto_one :
    Tendsto (fun y : ℝ => (Real.exp y - 1) / y) (𝓝[{0}ᶜ] (0 : ℝ)) (nhds 1) := by
  have h := (Real.hasDerivAt_exp (0 : ℝ)).tendsto_slope
  rw [Real.exp_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [slope_def_module]
  simp only [smul_eq_mul, sub_zero, Real.exp_zero, div_eq_mul_inv]
  ring

/-- 对任意 $r\neq0$：$(e^{r\eta}-1)/\eta\to r$ 当 $\eta\to0$、$\eta\neq0$。
    For any $r\neq0$: $(e^{r\eta}-1)/\eta\to r$. -/
theorem exp_mul_div_tendsto (r : ℝ) (hr : r ≠ 0) :
    Tendsto (fun η : ℝ => (Real.exp (r * η) - 1) / η) (𝓝[{0}ᶜ] (0 : ℝ)) (nhds r) := by
  have hscale : Tendsto (fun η : ℝ => r * η) (𝓝[{0}ᶜ] (0 : ℝ)) (𝓝[{0}ᶜ] (0 : ℝ)) := by
    refine (tendsto_nhdsWithin_iff).2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun η : ℝ => r * η) (𝓝[{0}ᶜ] (0 : ℝ)) (nhds (r * (0 : ℝ))) :=
        tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
      simpa using h1
    · filter_upwards [self_mem_nhdsWithin] with η hη
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hη
      exact mul_ne_zero hr hη
  have hcomp : Tendsto (fun η : ℝ => (Real.exp (r * η) - 1) / (r * η))
      (𝓝[{0}ᶜ] (0 : ℝ)) (nhds 1) :=
    exp_sub_one_div_tendsto_one.comp hscale
  have hscaled : Tendsto (fun η : ℝ => r * ((Real.exp (r * η) - 1) / (r * η)))
      (𝓝[{0}ᶜ] (0 : ℝ)) (nhds (r * 1)) :=
    tendsto_const_nhds.mul hcomp
  have hmul : (r : ℝ) * 1 = r := mul_one r
  rw [hmul] at hscaled
  refine hscaled.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hη' : η ≠ 0 := by
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hη
    exact hη
  field_simp

/-- 差商极限：$j(\eta)/\eta\to j_0(a+c)$ 当 $\eta\to0$、$\eta\neq0$。
    Difference-quotient limit: $j(\eta)/\eta\to j_0(a+c)$ as $\eta\to0$, $\eta\neq0$. -/
theorem current_div_tendsto (M : ButlerVolmer) :
    Tendsto (fun η : ℝ => M.current η / η) (𝓝[{0}ᶜ] (0 : ℝ))
      (nhds (M.j0 * (M.anodicRate + M.cathodicRate))) := by
  have h1 := exp_mul_div_tendsto M.anodicRate (anodicRate_ne_zero_aux M)
  have h2 := exp_mul_div_tendsto (-(M.cathodicRate))
    (neg_ne_zero.mpr (cathodicRate_ne_zero_aux M))
  have h2' : Tendsto (fun η : ℝ => (Real.exp (-(M.cathodicRate * η)) - 1) / η)
      (𝓝[{0}ᶜ] (0 : ℝ)) (nhds (-(M.cathodicRate))) :=
    h2.congr' (Eventually.of_forall fun η => by simp [neg_mul])
  have hsum : Tendsto
      (fun η : ℝ => (Real.exp (M.anodicRate * η) - 1) / η
        - (Real.exp (-(M.cathodicRate * η)) - 1) / η)
      (𝓝[{0}ᶜ] (0 : ℝ)) (nhds (M.anodicRate - -(M.cathodicRate))) :=
    h1.sub h2'
  rw [sub_neg_eq_add] at hsum
  have hgoal : Tendsto (fun η : ℝ => M.j0 *
      ((Real.exp (M.anodicRate * η) - 1) / η - (Real.exp (-(M.cathodicRate * η)) - 1) / η))
      (𝓝[{0}ᶜ] (0 : ℝ)) (nhds (M.j0 * (M.anodicRate + M.cathodicRate))) := hsum.const_mul M.j0
  refine hgoal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  unfold ButlerVolmer.current ButlerVolmer.anodicCurrent ButlerVolmer.cathodicCurrent
  field_simp
  ring

/-- $j - j_{\mathrm{lin}}$ 在 $0$ 处导数为 $0$ 且取值为 $0$。 / The residual has zero value and derivative at $0$. -/
theorem residual_hasDerivAt (M : ButlerVolmer) :
    HasDerivAt (fun η : ℝ => M.current η - M.linearCurrent η) 0 0 := by
  have h1 := hasDerivAt_current M 0
  have h2 : HasDerivAt (fun η : ℝ => M.j0 * (M.anodicRate + M.cathodicRate) * η)
      (M.j0 * (M.anodicRate + M.cathodicRate)) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (M.j0 * (M.anodicRate + M.cathodicRate))
  have hlin : (fun η : ℝ => M.linearCurrent η)
      = fun η : ℝ => M.j0 * (M.anodicRate + M.cathodicRate) * η := by
    funext η; unfold ButlerVolmer.linearCurrent; ring
  have h2' : HasDerivAt (fun η : ℝ => M.linearCurrent η)
      (M.j0 * (M.anodicRate + M.cathodicRate)) 0 := hlin ▸ h2
  have h := h1.sub h2'
  convert h using 1
  have hm0 : M.anodicRate * 0 = 0 := mul_zero _
  have hc0 : M.cathodicRate * 0 = 0 := mul_zero _
  rw [hm0, hc0, Real.exp_zero, neg_zero, Real.exp_zero]
  ring

/-- 小过电位线性化定理。 / Small-overpotential linearization theorem. -/
theorem current_linearization (M : ButlerVolmer) :
    (fun η : ℝ => M.current η - M.linearCurrent η) =o[nhds 0] (fun η : ℝ => η)
      ∧ Tendsto (fun η : ℝ => M.current η / η) (𝓝[{0}ᶜ] (0 : ℝ))
          (nhds (M.j0 * (M.anodicRate + M.cathodicRate))) := by
  refine ⟨?_, current_div_tendsto M⟩
  have hf0 : (fun η : ℝ => M.current η - M.linearCurrent η) 0 = 0 := by
    show M.current 0 - M.linearCurrent 0 = 0
    rw [(current_zero M 0).1]
    unfold ButlerVolmer.linearCurrent
    ring
  have h := (residual_hasDerivAt M).isLittleO
  have h' : ∀ᶠ x in nhds (0 : ℝ),
      (M.current x - M.linearCurrent x) - (M.current 0 - M.linearCurrent 0) - (x - 0) • 0
        = M.current x - M.linearCurrent x := by
    filter_upwards with x
    simp only [hf0, sub_zero, smul_eq_mul, mul_zero, sub_zero]
  have h2 : (fun η : ℝ => M.current η - M.linearCurrent η)
      =o[nhds 0] (fun η : ℝ => η - 0) :=
    h.congr' h' (Eventually.of_forall fun x => by ring)
  simpa only [sub_zero] using h2

/-! ### Tafel 指数极限 / Tafel exponential limits -/

/-- $c>0,\ \eta>0\Rightarrow 0<1-e^{-c\eta}$。 -/
theorem one_sub_exp_pos_of_pos {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    0 < 1 - Real.exp (-(c * η)) := by
  have hpos : 0 < c * η := mul_pos hc hη
  have : Real.exp (-(c * η)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

/-- $c>0,\ \eta<0\Rightarrow 0<1-e^{c\eta}$。 -/
theorem one_sub_exp_cath_pos {c η : ℝ} (hc : 0 < c) (hη : η < 0) :
    0 < 1 - Real.exp (c * η) := by
  have hpos : c * η < 0 := mul_neg_of_pos_of_neg hc hη
  have : Real.exp (c * η) < 1 := Real.exp_lt_one_iff.2 hpos
  linarith

/-- $j(\eta)/\left(j_0 e^{a\eta}\right) = 1 - e^{-(a+c)\eta}$。 -/
theorem current_anodic_ratio (M : ButlerVolmer) (η : ℝ) :
    M.current η / (M.j0 * Real.exp (M.anodicRate * η))
      = 1 - Real.exp (-((M.anodicRate + M.cathodicRate) * η)) := by
  rw [current_factor]
  have hj : M.j0 ≠ 0 := ne_of_gt M.j0_pos
  field_simp

/-- $-j(\eta)/\left(j_0 e^{-c\eta}\right) = 1 - e^{(a+c)\eta}$。 -/
theorem current_cathodic_ratio (M : ButlerVolmer) (η : ℝ) :
    -M.current η / (M.j0 * Real.exp (-(M.cathodicRate * η)))
      = 1 - Real.exp ((M.anodicRate + M.cathodicRate) * η) := by
  rw [current_factor_cathodic]
  have hj : M.j0 ≠ 0 := ne_of_gt M.j0_pos
  field_simp

/-- $\eta\to+\infty$ 时 $1-e^{-(a+c)\eta}\to1$。 -/
theorem tafel_anodic_decay (M : ButlerVolmer) :
    Tendsto (fun η : ℝ => 1 - Real.exp (-((M.anodicRate + M.cathodicRate) * η))) atTop (nhds 1) :=
  one_sub_exp_decay.comp
    ((tendsto_const_mul_atTop_of_pos (rateSum_pos M)).mpr tendsto_id)

/-- $\eta\to+\infty$ 时 $\log(1-e^{-(a+c)\eta})\to0$。 -/
theorem tafel_anodic_log (M : ButlerVolmer) :
    Tendsto (fun η : ℝ => Real.log (1 - Real.exp (-((M.anodicRate + M.cathodicRate) * η))))
      atTop (nhds 0) :=
  log_one_sub_exp_decay.comp
    ((tendsto_const_mul_atTop_of_pos (rateSum_pos M)).mpr tendsto_id)

/-- **Tafel 极限（阳极分支）**。 / **Tafel limit (anodic branch)**. -/
theorem current_tafel_anodic (M : ButlerVolmer) :
    Tendsto (fun η : ℝ => M.current η / (M.j0 * Real.exp (M.anodicRate * η)))
        atTop (nhds 1)
      ∧ Tendsto (fun η : ℝ => Real.log (M.current η) - M.anodicRate * η) atTop
          (nhds (Real.log M.j0)) := by
  have hdecay := tafel_anodic_decay M
  have hlog := tafel_anodic_log M
  constructor
  · exact hdecay.congr' (Eventually.of_forall fun η => (current_anodic_ratio M η).symm)
  · have hrhs : Tendsto
        (fun η : ℝ => Real.log M.j0
          + Real.log (1 - Real.exp (-((M.anodicRate + M.cathodicRate) * η)))) atTop
        (nhds (Real.log M.j0)) := by
      have := (tendsto_const_nhds (x := Real.log M.j0)).add hlog
      simpa using this
    refine hrhs.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with η hη
    have hpos := one_sub_exp_pos_of_pos (rateSum_pos M) hη
    have hexp : 0 < Real.exp (M.anodicRate * η) := Real.exp_pos _
    have hjp : 0 < M.j0 * Real.exp (M.anodicRate * η) := mul_pos M.j0_pos hexp
    rw [current_factor]
    rw [show M.j0 * Real.exp (M.anodicRate * η) * (1 - Real.exp (-((M.anodicRate + M.cathodicRate) * η)))
        = M.j0 * (Real.exp (M.anodicRate * η) * (1 - Real.exp (-((M.anodicRate + M.cathodicRate) * η)))) from by ring]
    rw [Real.log_mul (ne_of_gt M.j0_pos) (ne_of_gt (mul_pos hexp hpos)),
      Real.log_mul (ne_of_gt hexp) (ne_of_gt hpos), Real.log_exp]
    ring

/-- $\eta\to-\infty$ 时 $1-e^{(a+c)\eta}\to1$ 且 $\log(1-e^{(a+c)\eta})\to0$。
    Cathodic-branch limits in the $+c\eta$ form. -/
theorem tafel_cathodic_decay (M : ButlerVolmer) :
    Tendsto (fun η : ℝ => 1 - Real.exp ((M.anodicRate + M.cathodicRate) * η)) atBot (nhds 1) := by
  have hc : Tendsto (fun η : ℝ => (M.anodicRate + M.cathodicRate) * η) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos (rateSum_pos M)).mpr tendsto_id
  have hneg : Tendsto (Neg.neg : ℝ → ℝ) atBot atTop := tendsto_neg_atBot_atTop
  have h : Tendsto (fun η : ℝ => -((M.anodicRate + M.cathodicRate) * η)) atBot atTop :=
    show Tendsto ((Neg.neg : ℝ → ℝ) ∘ (fun η : ℝ => (M.anodicRate + M.cathodicRate) * η)) atBot atTop from
      Tendsto.comp hneg hc
  exact (one_sub_exp_decay.comp h).congr' (Eventually.of_forall fun η => by
    show (1 - Real.exp (-(-((M.anodicRate + M.cathodicRate) * η))))
      = (1 - Real.exp ((M.anodicRate + M.cathodicRate) * η))
    rw [neg_neg])

/-- 阴极分支的对数极限。 / Cathodic-branch logarithmic limit. -/
theorem tafel_cathodic_log (M : ButlerVolmer) :
    Tendsto (fun η : ℝ => Real.log (1 - Real.exp ((M.anodicRate + M.cathodicRate) * η)))
      atBot (nhds 0) := by
  have hc : Tendsto (fun η : ℝ => (M.anodicRate + M.cathodicRate) * η) atBot atBot :=
    (tendsto_const_mul_atBot_of_pos (rateSum_pos M)).mpr tendsto_id
  have hneg : Tendsto (Neg.neg : ℝ → ℝ) atBot atTop := tendsto_neg_atBot_atTop
  have h : Tendsto (fun η : ℝ => -((M.anodicRate + M.cathodicRate) * η)) atBot atTop :=
    show Tendsto ((Neg.neg : ℝ → ℝ) ∘ (fun η : ℝ => (M.anodicRate + M.cathodicRate) * η)) atBot atTop from
      Tendsto.comp hneg hc
  exact (log_one_sub_exp_decay.comp h).congr' (Eventually.of_forall fun η => by
    show Real.log (1 - Real.exp (-(-((M.anodicRate + M.cathodicRate) * η))))
      = Real.log (1 - Real.exp ((M.anodicRate + M.cathodicRate) * η))
    rw [neg_neg])

/-- **Tafel 极限（阴极分支）**。 / **Tafel limit (cathodic branch)**. -/
theorem current_tafel_cathodic (M : ButlerVolmer) :
    Tendsto (fun η : ℝ => -M.current η / (M.j0 * Real.exp (-(M.cathodicRate * η))))
        atBot (nhds 1)
      ∧ Tendsto (fun η : ℝ => Real.log (-(M.current η)) + M.cathodicRate * η) atBot
          (nhds (Real.log M.j0)) := by
  have hdecay := tafel_cathodic_decay M
  have hlog := tafel_cathodic_log M
  constructor
  · exact hdecay.congr' (Eventually.of_forall fun η => (current_cathodic_ratio M η).symm)
  · have hrhs : Tendsto
        (fun η : ℝ => Real.log M.j0
          + Real.log (1 - Real.exp ((M.anodicRate + M.cathodicRate) * η))) atBot
        (nhds (Real.log M.j0)) := by
      have := (tendsto_const_nhds (x := Real.log M.j0)).add hlog
      simpa using this
    refine hrhs.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with η hη
    have hpos := one_sub_exp_cath_pos (rateSum_pos M) hη
    have hexp : 0 < Real.exp (-(M.cathodicRate * η)) := Real.exp_pos _
    rw [current_factor_cathodic, neg_neg]
    rw [show M.j0 * Real.exp (-(M.cathodicRate * η)) * (1 - Real.exp ((M.anodicRate + M.cathodicRate) * η))
        = M.j0 * (Real.exp (-(M.cathodicRate * η)) * (1 - Real.exp ((M.anodicRate + M.cathodicRate) * η))) from by ring]
    rw [Real.log_mul (ne_of_gt M.j0_pos) (ne_of_gt (mul_pos hexp hpos)),
      Real.log_mul (ne_of_gt hexp) (ne_of_gt hpos), Real.log_exp]
    ring

end

end ChemLean.Theory.BV
