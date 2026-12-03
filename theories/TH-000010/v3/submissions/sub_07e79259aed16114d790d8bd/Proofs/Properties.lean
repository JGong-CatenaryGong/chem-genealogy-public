import Definitions

/-!
# 证明：量子产额的性质 / Proofs: properties of the quantum yield

【中文】本模块证明卡片量子产额 $\Phi=k_r/(k_r+k_{nr})$ 的基本性质：正性、上界 $1$、关于 $k_{nr}$ 的
严格递减性及其双向判据，以及双通道分解恒等式 $\Phi+k_{nr}/(k_r+k_{nr})=1$。

[English] This module proves the basic properties of the card's quantum yield
$\Phi=k_r/(k_r+k_{nr})$: positivity, the upper bound $1$, strict decrease in $k_{nr}$ with its
bidirectional criterion, and the two-channel decomposition identity
$\Phi+k_{nr}/(k_r+k_{nr})=1$.
-/

namespace RACI

/--
【中文】量子产额为正：$k_r>0$、$k_{nr}>0$ 时 $\Phi>0$（分母 $k_r+k_{nr}>0$）。

[English] The quantum yield is positive: $\Phi>0$ when $k_r>0$ and $k_{nr}>0$ (the denominator
$k_r+k_{nr}$ is positive).
-/
theorem quantumYield_pos {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 < knr) :
    0 < quantumYield kr knr := by
  unfold quantumYield
  exact div_pos hkr (add_pos hkr hknr)

/--
【中文】量子产额严格小于 1：$k_r>0$、$k_{nr}>0$ 时 $\Phi<1$（由 `div_lt_one₀` 与 $k_r<k_r+k_{nr}$）。

[English] The quantum yield is strictly below 1: $\Phi<1$ when $k_r>0$ and $k_{nr}>0$ (by `div_lt_one₀`
and $k_r<k_r+k_{nr}$).
-/
theorem quantumYield_lt_one {kr knr : ℝ} (hkr : 0 < kr) (hknr : 0 < knr) :
    quantumYield kr knr < 1 := by
  unfold quantumYield
  have hden : 0 < kr + knr := add_pos hkr hknr
  rw [div_lt_one₀ hden]
  linarith

/--
【中文】非辐射速率越大量子产额越小：若 $k_{nr,1}<k_{nr,2}$，则 $\Phi(k_r,k_{nr,2})<\Phi(k_r,k_{nr,1})$。
证明用 `div_lt_div_iff₀` 把分式不等式化为 $k_r(k_r+k_{nr,1})<k_r(k_r+k_{nr,2})$，再消去正因子 $k_r$。

[English] A larger nonradiative rate gives a smaller quantum yield: if $k_{nr,1}<k_{nr,2}$, then
$\Phi(k_r,k_{nr,2})<\Phi(k_r,k_{nr,1})$. The proof uses `div_lt_div_iff₀` to turn the quotient inequality
into $k_r(k_r+k_{nr,1})<k_r(k_r+k_{nr,2})$ and then cancels the positive factor $k_r$.
-/
theorem quantumYield_lt_of_knr_lt {kr knr₁ knr₂ : ℝ} (hkr : 0 < kr) (hknr₁ : 0 < knr₁)
    (h : knr₁ < knr₂) :
    quantumYield kr knr₂ < quantumYield kr knr₁ := by
  unfold quantumYield
  have hd₁ : 0 < kr + knr₁ := add_pos hkr hknr₁
  have hd₂ : 0 < kr + knr₂ := by linarith
  rw [div_lt_div_iff₀ hd₂ hd₁]
  exact mul_lt_mul_of_pos_left (by linarith) hkr

/--
【中文】双向判据：在 $k_r>0$、$k_{nr,1}>0$、$k_{nr,2}>0$ 下，
$\Phi(k_r,k_{nr,2})<\Phi(k_r,k_{nr,1})$ 当且仅当 $k_{nr,1}<k_{nr,2}$。

[English] Bidirectional criterion: for $k_r>0$, $k_{nr,1}>0$ and $k_{nr,2}>0$,
$\Phi(k_r,k_{nr,2})<\Phi(k_r,k_{nr,1})$ if and only if $k_{nr,1}<k_{nr,2}$.
-/
theorem quantumYield_lt_iff {kr knr₁ knr₂ : ℝ} (hkr : 0 < kr) (hknr₁ : 0 < knr₁)
    (hknr₂ : 0 < knr₂) :
    quantumYield kr knr₂ < quantumYield kr knr₁ ↔ knr₁ < knr₂ := by
  constructor
  · intro h
    unfold quantumYield at h
    have hd₁ : 0 < kr + knr₁ := add_pos hkr hknr₁
    have hd₂ : 0 < kr + knr₂ := add_pos hkr hknr₂
    rw [div_lt_div_iff₀ hd₂ hd₁] at h
    have h' : kr + knr₁ < kr + knr₂ := (mul_lt_mul_iff_of_pos_left hkr).mp h
    linarith
  · intro h
    exact quantumYield_lt_of_knr_lt hkr hknr₁ h

/--
【中文】非辐射速率相等则量子产额相等。

[English] Equal nonradiative rates give equal quantum yields.
-/
theorem quantumYield_eq_of_knr_eq {kr knr₁ knr₂ : ℝ} (h : knr₁ = knr₂) :
    quantumYield kr knr₁ = quantumYield kr knr₂ := by
  rw [h]

/--
【中文】双通道分解恒等式：$\Phi+k_{nr}/(k_r+k_{nr})=1$（辐射与非辐射两条衰减通道穷尽激发态布居）。
该式是卡片 $\Phi=k_r/(k_r+k_{nr})$ 的代数后果，不是卡片之外的新断言。

[English] Two-channel decomposition identity: $\Phi+k_{nr}/(k_r+k_{nr})=1$ (the radiative and nonradiative
decay channels exhaust the excited-state population). It is an algebraic consequence of the card's
$\Phi=k_r/(k_r+k_{nr})$ and not a new assertion beyond the card.
-/
theorem quantumYield_add_nonradiativeFraction {kr knr : ℝ} (hne : kr + knr ≠ 0) :
    quantumYield kr knr + knr / (kr + knr) = 1 := by
  unfold quantumYield
  have h : kr / (kr + knr) + knr / (kr + knr) = (kr + knr) / (kr + knr) := by
    rw [← add_div]
  rw [h, div_self hne]

end RACI
