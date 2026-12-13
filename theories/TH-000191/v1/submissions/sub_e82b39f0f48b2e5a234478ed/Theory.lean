/-
  Bundled form of the Fick diffusion formalization (TH-000191).

  Fick 扩散形式化（TH-000191）的打包形式。
-/
import Proofs

noncomputable section

open MeasureTheory

namespace FICK

/-- 主定理：对任意维数、源强度、扩散率与时间，正值条件下质量守恒与
    `⟨|X_t|²⟩ = 2 d D t` 同时成立。

    Main theorem: for every dimension, source strength, diffusivity and time,
    mass conservation and `⟨|X_t|²⟩ = 2 d D t` hold together under positivity. -/
theorem theory_summary (d : ℕ) (M D t : ℝ) : Result d M D t :=
  Result_proof d M D t

/-- 组合包：Fick 第二定律与 Gaussian 均方位移在同一工件中。

    Composed bundle: Fick's second law and the Gaussian mean-squared
    displacement in one artifact. -/
theorem composed_bundle :
    secondLawStatement ∧ ∀ (d : ℕ) (D t : ℝ), 0 < D → 0 < t →
      meanSquaredDisplacement d D t = 2 * (d : ℝ) * D * t := by
  refine ⟨secondLaw_proof, fun d D t hD ht => ?_⟩
  exact (Result_proof d 1 D t (by norm_num) hD ht).2

end FICK
