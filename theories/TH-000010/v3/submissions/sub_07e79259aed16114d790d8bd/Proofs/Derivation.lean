import Definitions

/-!
# 证明：非辐射速率对可达势垒的单调性 / Proofs: monotonicity of the nonradiative rate in the access barrier

【中文】本模块证明卡片机制的核心解析事实：在 $A_{nr}>0$、$k_B>0$、$T>0$ 下，
$k_{nr}=A_{nr}\exp(-B/(k_BT))$ 关于可达势垒 $B$ 严格递减，并给出双向判据。

[English] This module proves the analytic core of the card's mechanism: for $A_{nr}>0$, $k_B>0$ and $T>0$,
the rate $k_{nr}=A_{nr}\exp(-B/(k_BT))$ is strictly decreasing in the access barrier $B$, together with the
bidirectional criterion.
-/

namespace RACI

/--
【中文】非辐射速率恒为正：$A_{nr}>0$ 即可（指数因子恒正）。

[English] The nonradiative rate is positive: $A_{nr}>0$ suffices (the exponential factor is always positive).
-/
theorem nonradiativeRate_pos {Anr B kB T : ℝ} (hAnr : 0 < Anr) :
    0 < nonradiativeRate Anr B kB T := by
  unfold nonradiativeRate
  exact mul_pos hAnr (Real.exp_pos _)

/--
【中文】势垒相等则速率相等（严格结论必须依赖严格势垒差）。

[English] Equal barriers give equal rates (a strict conclusion must rest on a strict barrier difference).
-/
theorem nonradiativeRate_eq_of_barrier_eq {Anr B₁ B₂ kB T : ℝ} (h : B₁ = B₂) :
    nonradiativeRate Anr B₁ kB T = nonradiativeRate Anr B₂ kB T := by
  rw [h]

/--
【中文】势垒严格增大则非辐射速率严格下降：若 $B_1<B_2$，则 $k_{nr}(B_2)<k_{nr}(B_1)$。
证明先把 $B_1<B_2$ 除以正数 $k_BT$，再取负号反转不等号，最后用 `Real.exp_lt_exp` 与正因子乘法保序。

[English] A strictly larger barrier gives a strictly smaller nonradiative rate: if $B_1<B_2$, then
$k_{nr}(B_2)<k_{nr}(B_1)$. The proof divides $B_1<B_2$ by the positive number $k_BT$, negates to reverse the
inequality, and then uses `Real.exp_lt_exp` together with multiplication by a positive factor.
-/
theorem nonradiativeRate_lt_of_barrier_lt {Anr B₁ B₂ kB T : ℝ}
    (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) (hB : B₁ < B₂) :
    nonradiativeRate Anr B₂ kB T < nonradiativeRate Anr B₁ kB T := by
  unfold nonradiativeRate
  have hkT : 0 < kB * T := mul_pos hkB hT
  have hdiv : B₁ / (kB * T) < B₂ / (kB * T) := div_lt_div_of_pos_right hB hkT
  have hneg : -(B₂ / (kB * T)) < -(B₁ / (kB * T)) := neg_lt_neg hdiv
  have hexp : Real.exp (-(B₂ / (kB * T))) < Real.exp (-(B₁ / (kB * T))) :=
    Real.exp_lt_exp.mpr hneg
  exact mul_lt_mul_of_pos_left hexp hAnr

/--
【中文】双向判据：在 $A_{nr}>0$、$k_B>0$、$T>0$ 下，$k_{nr}(B_2)<k_{nr}(B_1)$ 当且仅当 $B_1<B_2$。
反向方向用 `mul_lt_mul_iff_of_pos_left`、`Real.exp_lt_exp`、`neg_lt_neg_iff` 与 `div_lt_div_iff₀`。

[English] Bidirectional criterion: for $A_{nr}>0$, $k_B>0$ and $T>0$, $k_{nr}(B_2)<k_{nr}(B_1)$ if and only if
$B_1<B_2$. The converse direction uses `mul_lt_mul_iff_of_pos_left`, `Real.exp_lt_exp`,
`neg_lt_neg_iff` and `div_lt_div_iff₀`.
-/
theorem nonradiativeRate_lt_iff {Anr B₁ B₂ kB T : ℝ}
    (hAnr : 0 < Anr) (hkB : 0 < kB) (hT : 0 < T) :
    nonradiativeRate Anr B₂ kB T < nonradiativeRate Anr B₁ kB T ↔ B₁ < B₂ := by
  constructor
  · intro h
    unfold nonradiativeRate at h
    have hexp : Real.exp (-(B₂ / (kB * T))) < Real.exp (-(B₁ / (kB * T))) :=
      (mul_lt_mul_iff_of_pos_left hAnr).mp h
    have hneg : -(B₂ / (kB * T)) < -(B₁ / (kB * T)) := Real.exp_lt_exp.mp hexp
    have hdiv : B₁ / (kB * T) < B₂ / (kB * T) := neg_lt_neg_iff.mp hneg
    have hkT : 0 < kB * T := mul_pos hkB hT
    rw [div_lt_div_iff₀ hkT hkT] at hdiv
    exact (mul_lt_mul_iff_of_pos_right hkT).mp hdiv
  · intro hB
    exact nonradiativeRate_lt_of_barrier_lt hAnr hkB hT hB

/--
【中文】指数因子的两种写法相同：$-B/(k_BT)=-\bigl((1/(k_BT))\cdot B\bigr)$，用于与 kernel 的
Boltzmann 权重 $\exp(-\beta E)$ 对齐。

[English] The two writings of the exponent agree: $-B/(k_BT)=-\bigl((1/(k_BT))\cdot B\bigr)$, which is used to
align the factor with the kernel Boltzmann weight $\exp(-\beta E)$.
-/
theorem exponent_eq_neg_beta_mul (B kB T : ℝ) :
    -(B / (kB * T)) = -((1 / (kB * T)) * B) := by
  rw [one_div_mul_eq_div]

end RACI
