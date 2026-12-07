/-
  涨落耗散定理（TH-000004）—— 非平凡性检查

  中文：给出一个具体的非平凡实例（指数关联 $C(n)=e^{-n}$，$\beta=1$），
        验证结构可构造、尾项确实趋于零、从而由主定理得到部分和收敛到平台值 $1$；
        并给出一个尾项不趋于零的反例说明当且仅式确实排除这类序列。
  英文：Provides a concrete nontrivial instance (exponential correlation $C(n)=e^{-n}$, $\beta=1$),
        checks the structure is inhabitable, that the tail really vanishes and hence — via the
        main theorem — the partial sums converge to the plateau $1$; also a counterexample where the
        tail does not vanish, showing the iff genuinely excludes such sequences.
-/
import Proofs.Main
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Filter.AtTopBot.Field

namespace ChemLean.Theory.FDT

open CorrelationSequence Filter

/-- 指数关联实例 $C(n)=e^{-n}$、$\beta=1$。 / Exponential-correlation instance $C(n)=e^{-n}$, $\beta=1$. -/
noncomputable def exponentialCorrelation : CorrelationSequence where
  C := fun n : ℕ => Real.exp (-(n : ℝ))
  beta := 1
  beta_pos := one_pos
  C0_pos := by simp

/-- 指数实例的缩放尾项趋于零。 / The scaled tail of the exponential instance vanishes. -/
theorem exponential_tail_vanishes : exponentialCorrelation.ScaledTailVanishes := by
  unfold ScaledTailVanishes scaledTail exponentialCorrelation
  have h : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => -(n : ℝ)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp h
  simpa only [Function.comp_def, one_mul] using Real.tendsto_exp_atBot.comp h2

/-- 指数实例的部分和收敛到平台值（经主定理）。 / The exponential instance's partial sums converge. -/
theorem exponential_partial_sum_converges : exponentialCorrelation.PartSumsConverge :=
  (fdt_iff exponentialCorrelation).mpr exponential_tail_vanishes

/-- 指数实例的平台值确为 $1$。 / The plateau of the exponential instance is indeed $1$. -/
theorem exponential_plateau : exponentialCorrelation.plateau = 1 := by
  simp [plateau, exponentialCorrelation]

/-- 常数关联实例 $C\equiv 1$、$\beta=1$：尾项恒为 $1$，不趋于零。 / Constant instance $C\equiv 1$. -/
def constantCorrelation : CorrelationSequence where
  C := fun _ => 1
  beta := 1
  beta_pos := one_pos
  C0_pos := one_pos

/-- 常数实例的尾项恒为 $1$。 / The constant instance's tail equals $1$. -/
theorem constant_scaledTail : ∀ N : ℕ, constantCorrelation.scaledTail N = 1 := by
  intro N; simp [scaledTail, constantCorrelation]

/-- 常数实例的尾项不趋于零。 / The constant instance's tail does not vanish. -/
theorem constant_tail_not_vanishes : ¬ constantCorrelation.ScaledTailVanishes := by
  intro h
  have h1 : constantCorrelation.scaledTail = fun _ : ℕ => (1 : ℝ) := funext constant_scaledTail
  rw [ScaledTailVanishes, h1] at h
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

/-- 常数实例的部分和不收敛（由当且仅式）。 / The constant instance's partial sums do not converge. -/
theorem constant_partial_sum_not_converges : ¬ constantCorrelation.PartSumsConverge := by
  intro h
  exact constant_tail_not_vanishes ((fdt_iff constantCorrelation).mp h)

end ChemLean.Theory.FDT
