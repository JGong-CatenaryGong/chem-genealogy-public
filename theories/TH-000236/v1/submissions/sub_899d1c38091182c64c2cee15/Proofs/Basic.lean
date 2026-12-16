/-
  Basic algebraic and order lemmas for TH-000236 (NCVR).
-/
import Definitions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section

open scoped BigOperators

namespace NCVR

lemma absSq_nonneg (x : ℝ) : 0 ≤ absSq x := by
  unfold absSq
  exact sq_nonneg x

lemma absSq_pos_of_ne_zero {x : ℝ} (hx : x ≠ 0) : 0 < absSq x := by
  unfold absSq
  exact sq_pos_of_ne_zero hx

lemma fcWeightedDensity_nonnegative_aux {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : VibronicDensity ι κ) : 0 ≤ fcWeightedDensity M := by
  unfold fcWeightedDensity
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  exact mul_nonneg
    (mul_nonneg (M.population_nonneg i) (absSq_nonneg (M.overlap i j)))
    (M.density_nonneg_at i j)

lemma nonradiativeRate_nonnegative_aux {gamma V W : ℝ}
    (hgamma : 0 ≤ gamma) (hW : 0 ≤ W) :
    0 ≤ nonradiativeRate gamma V W := by
  unfold nonradiativeRate
  exact mul_nonneg (mul_nonneg hgamma (absSq_nonneg V)) hW

lemma nonradiativeRate_positive_aux {gamma V W : ℝ}
    (hgamma : 0 < gamma) (hV : V ≠ 0) (hW : 0 < W) :
    0 < nonradiativeRate gamma V W := by
  unfold nonradiativeRate
  exact mul_pos (mul_pos hgamma (absSq_pos_of_ne_zero hV)) hW

lemma nonradiativeRate_lt_aux {gamma V Wagg Wsol : ℝ}
    (hgamma : 0 < gamma) (hV : V ≠ 0) (hWagg : 0 ≤ Wagg)
    (hWlt : Wagg < Wsol) :
    nonradiativeRate gamma V Wagg < nonradiativeRate gamma V Wsol := by
  have _ := hWagg
  unfold nonradiativeRate
  exact mul_lt_mul_of_pos_left hWlt
    (mul_pos hgamma (absSq_pos_of_ne_zero hV))

lemma quantumYield_gt_aux {kr knr_agg knr_sol : ℝ}
    (hkr : 0 < kr) (hknr_agg : 0 ≤ knr_agg) (hlt : knr_agg < knr_sol) :
    quantumYield kr knr_sol < quantumYield kr knr_agg := by
  unfold quantumYield
  apply div_lt_div_of_pos_left hkr
  · exact add_pos_of_pos_of_nonneg hkr hknr_agg
  · linarith

lemma environmentRate_nonnegative_aux {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : GoldenRuleEnvironment ι κ) (hgamma : 0 ≤ E.gamma) :
    0 ≤ environmentRate E := by
  unfold environmentRate
  exact nonradiativeRate_nonnegative_aux hgamma
    (fcWeightedDensity_nonnegative_aux E.density)

lemma environmentRate_positive_aux {ι κ : Type*} [Fintype ι] [Fintype κ]
    (E : GoldenRuleEnvironment ι κ) (hgamma : 0 < E.gamma)
    (hV : E.coupling ≠ 0) (hW : 0 < fcWeightedDensity E.density) :
    0 < environmentRate E := by
  unfold environmentRate
  exact nonradiativeRate_positive_aux hgamma hV hW

lemma environmentRate_lt_aux
    {ιa κa ιs κs : Type*} [Fintype ιa] [Fintype κa]
    [Fintype ιs] [Fintype κs]
    (Eagg : GoldenRuleEnvironment ιa κa) (Esol : GoldenRuleEnvironment ιs κs)
    (hgamma_eq : Eagg.gamma = Esol.gamma) (hgamma : 0 < Eagg.gamma)
    (hV_eq : Eagg.coupling = Esol.coupling) (hV : Eagg.coupling ≠ 0)
    (hWagg : 0 ≤ fcWeightedDensity Eagg.density)
    (hWlt : fcWeightedDensity Eagg.density < fcWeightedDensity Esol.density) :
    environmentRate Eagg < environmentRate Esol := by
  rw [hgamma_eq] at hgamma
  rw [hV_eq] at hV
  unfold environmentRate
  rw [hgamma_eq, hV_eq]
  exact nonradiativeRate_lt_aux hgamma hV hWagg hWlt

lemma environmentYield_gt_aux
    {ιa κa ιs κs : Type*} [Fintype ιa] [Fintype κa]
    [Fintype ιs] [Fintype κs]
    (Eagg : GoldenRuleEnvironment ιa κa) (Esol : GoldenRuleEnvironment ιs κs)
    {kr : ℝ} (hkr : 0 < kr) (hagg_nonneg : 0 ≤ environmentRate Eagg)
    (hlt : environmentRate Eagg < environmentRate Esol) :
    environmentYield Esol kr < environmentYield Eagg kr := by
  unfold environmentYield
  exact quantumYield_gt_aux hkr hagg_nonneg hlt

end NCVR
