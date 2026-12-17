/-
  Proofs for the conditional composition between TH-000234 (RIMCONF) and
  TH-000236 (NCVR) under the explicit bridges of `Definitions.lean`.

  The left-hand theorem `RIMCONF.rate_agg_le_sol` gives the non-strict rate
  inequality `k(Dagg) ≤ k(Dsol)`.  The right-hand golden-rule theorems compare
  two environments with shared `γ > 0`, `V ≠ 0` and a strictly ordered
  Franck–Condon-weighted density `W_agg < W_sol`, and then transfer the strict
  rate order to the quantum yield.  The helpers below perform the transfer
  between the two interfaces:

  * `quantumYield_le_of_le`: the non-strict version of the right-hand yield
    monotonicity (the right-hand artifact proves the strict version);
  * `fcWeightedDensity_lt_of_rate_lt`: under the rate-identification bridge,
    a strict left-hand rate order is equivalent to (implies) the strict
    right-hand density order, because both rate formulas are a positive
    multiple of their scalar parameter;
  * `environmentYield_le_of_rate_le`: the non-strict yield comparison.

  桥接证明：左侧 `RIMCONF.rate_agg_le_sol` 给出非严格速率不等式
  `k(Dagg) ≤ k(Dsol)`；右侧在共享 `γ > 0`、`V ≠ 0` 且 `W_agg < W_sol` 时
  给出严格速率序与量子产率序。下面三个引理完成接口之间的传递：非严格
  产率单调性、速率识别桥下的严格密度序，以及非严格产率比较。
-/
import Definitions

noncomputable section

open Classical

namespace ChemRelation

/-- Non-strict quantum-yield monotonicity, obtained from the right-hand
    accepted theorem `NCVR.quantumYield_increases` in the strict case and by
    reflexivity in the equality case. -/
lemma quantumYield_le_of_le {kr x y : ℝ} (hkr : 0 < kr) (hx : 0 ≤ x)
    (hxy : x ≤ y) :
    NCVR.quantumYield kr y ≤ NCVR.quantumYield kr x := by
  rcases lt_or_eq_of_le hxy with hlt | heq
  · exact le_of_lt (NCVR.quantumYield_increases hkr hx hlt)
  · subst heq
    exact le_refl _

/-- Non-strict environment-yield comparison: a smaller nonradiative rate gives
    a larger (or equal) quantum yield at a shared positive radiative rate. -/
lemma environmentYield_le_of_rate_le
    {ιa κa ιs κs : Type*} [Fintype ιa] [Fintype κa] [Fintype ιs]
    [Fintype κs]
    (Eagg : NCVR.GoldenRuleEnvironment ιa κa)
    (Esol : NCVR.GoldenRuleEnvironment ιs κs) {kr : ℝ} (hkr : 0 < kr)
    (hagg : 0 ≤ NCVR.environmentRate Eagg)
    (hle : NCVR.environmentRate Eagg ≤ NCVR.environmentRate Esol) :
    NCVR.environmentYield Esol kr ≤ NCVR.environmentYield Eagg kr := by
  unfold NCVR.environmentYield
  exact quantumYield_le_of_le hkr hagg hle

/-- Under the rate-identification bridge, strict ordering of the left-hand
    Arrhenius rates implies strict ordering of the right-hand
    Franck–Condon-weighted densities.  Both `environmentRate` and
    `nonradiativeRate` are `γ · |V|² · W`; the shared prefactor
    `γ · |V|²` is strictly positive, so the order can be cancelled. -/
lemma fcWeightedDensity_lt_of_rate_lt
    {Q : Type*} {M : RIMCONF.ConfinementModel Q}
    {A kB T : ℝ}
    {ιa κa ιs κs : Type*} [Fintype ιa] [Fintype κa] [Fintype ιs]
    [Fintype κs]
    {Eagg : NCVR.GoldenRuleEnvironment ιa κa}
    {Esol : NCVR.GoldenRuleEnvironment ιs κs}
    (hgamma : 0 < Eagg.gamma) (hgamma_eq : Eagg.gamma = Esol.gamma)
    (hV : Eagg.coupling ≠ 0) (hV_eq : Eagg.coupling = Esol.coupling)
    (B : RateBridge M Eagg Esol A kB T)
    (hstrict : StrictRateOrder M A kB T) :
    NCVR.fcWeightedDensity Eagg.density <
      NCVR.fcWeightedDensity Esol.density := by
  have hc : 0 < Eagg.gamma * NCVR.absSq Eagg.coupling :=
    mul_pos hgamma (NCVR.absSq_pos_of_ne_zero hV)
  have hprod_lt :
      Eagg.gamma * NCVR.absSq Eagg.coupling *
          NCVR.fcWeightedDensity Eagg.density <
        Eagg.gamma * NCVR.absSq Eagg.coupling *
          NCVR.fcWeightedDensity Esol.density := by
    have hagg : NCVR.environmentRate Eagg =
        Eagg.gamma * NCVR.absSq Eagg.coupling *
          NCVR.fcWeightedDensity Eagg.density := rfl
    have hsol : NCVR.environmentRate Esol =
        Eagg.gamma * NCVR.absSq Eagg.coupling *
          NCVR.fcWeightedDensity Esol.density := by
      unfold NCVR.environmentRate NCVR.nonradiativeRate
      rw [hgamma_eq, hV_eq]
    rw [← hagg, ← hsol, B.rate_agg_eq, B.rate_sol_eq]
    exact hstrict
  exact lt_of_mul_lt_mul_left hprod_lt (le_of_lt hc)

end ChemRelation
