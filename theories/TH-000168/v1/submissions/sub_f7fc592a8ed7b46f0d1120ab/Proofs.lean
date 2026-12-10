/-
  TH-000168 — Grand Canonical Ensemble and Particle-Number Fluctuations (GRAND)

  Proofs module.

  This module proves the analytic content behind the card:

  * the grand partition function `Ξ` and its fugacity moment series are
    differentiable inside the radius of convergence, with derivatives given by
    the term-by-term differentiated series (convergence is guaranteed by a
    second-moment series converging at a strictly larger fugacity `z' > z`);
  * consequently `⟨N⟩ = z ∂_z ln Ξ` and `Var(N) = (z ∂_z)² ln Ξ`;
  * for the classical monatomic ideal gas `Ξ = exp(z V / λ³)`, hence
    `⟨N⟩ = z V / λ³`, `⟨N⟩ / V = z / λ³`, `Var(N) = ⟨N⟩` and
    `p V = ⟨N⟩ k_B T`.

  理论卡编号 TH-000168 —— Grand Canonical 系综与粒子数涨落（GRAND），
  证明模块。

  本模块证明理论卡背后的分析内容：

  * 巨配分函数 `Ξ` 及其逸度矩级数在收敛半径内可微，导数由逐项求导级数给出
    （收敛性由某个更大逸度 `z' > z` 处二阶矩级数收敛保证）；
  * 由此得到 `⟨N⟩ = z ∂_z ln Ξ` 与 `Var(N) = (z ∂_z)² ln Ξ`；
  * 对经典单原子理想气体有 `Ξ = exp(z V / λ³)`，从而 `⟨N⟩ = z V / λ³`、
    `⟨N⟩ / V = z / λ³`、`Var(N) = ⟨N⟩`，以及 `p V = ⟨N⟩ k_B T`。
-/
import Definitions

set_option maxHeartbeats 1000000

namespace GRAND

open scoped BigOperators
open Filter
open scoped Topology

/-! ### Summability of the fugacity moment series

The card's identities are stated for a fixed fugacity `z` at which the grand
series converges.  Since the derivative of a power series is controlled by the
next moment series, we assume that the second moment series converges at some
fugacity `z' > z` strictly inside the radius of convergence.  All the
summability statements needed below are consequences of that single condition.
-/

/-- A nonnegative sequence whose tail is termwise dominated by a summable
sequence is summable.  (The shift by one removes the `N = 0` term, which is the
only place where `N²` vanishes.) -/
theorem summable_of_nonneg_of_tail_le {f g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hle : ∀ n, g (n + 1) ≤ f (n + 1)) (hf : Summable f) : Summable g :=
  (summable_nat_add_iff 1).mp <|
    Summable.of_nonneg_of_le (fun n => hg (n + 1)) hle
      ((summable_nat_add_iff 1).mpr hf)

/-- From convergence of `Σ N, c N * r ^ N * Z_N` one gets convergence of the
term-by-term derivative series `Σ N, c N * r ^ (N - 1) * Z_N`, for `r > 0`. -/
theorem summable_mul_pow_pred (G : GrandEnsemble) {c : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (h : Summable fun N => c N * r ^ N * G.Z N) :
    Summable fun N => c N * r ^ (N - 1) * G.Z N := by
  have h1 : Summable fun n : ℕ => c (n + 1) * r ^ (n + 1) * G.Z (n + 1) :=
    (summable_nat_add_iff 1).mpr h
  have h2 : Summable fun n : ℕ =>
      r⁻¹ * (c (n + 1) * r ^ (n + 1) * G.Z (n + 1)) :=
    h1.mul_left r⁻¹
  have h3 : Summable fun n : ℕ => c (n + 1) * r ^ n * G.Z (n + 1) := by
    refine h2.congr fun n => ?_
    rw [pow_succ]
    field_simp
  have h3' : Summable fun n : ℕ => c (n + 1) * r ^ ((n + 1) - 1) * G.Z (n + 1) := by
    simpa using h3
  exact (summable_nat_add_iff 1).mp h3'

/-- Multiplying the derivative series by the fugacity gives the moment series. -/
theorem mul_tsum_pow_pred (G : GrandEnsemble) {c : ℕ → ℝ} (hc0 : c 0 = 0) {w : ℝ}
    (hsum : Summable fun N => c N * w ^ (N - 1) * G.Z N) :
    w * (∑' N, c N * w ^ (N - 1) * G.Z N) = ∑' N, c N * w ^ N * G.Z N := by
  rw [← hsum.tsum_mul_left]
  refine tsum_congr fun N => ?_
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp [hc0]
  · have hwN : w * w ^ (N - 1) = w ^ N := by
      rw [← pow_succ', Nat.sub_add_cancel hN]
    calc w * (c N * w ^ (N - 1) * G.Z N)
        = c N * (w * w ^ (N - 1)) * G.Z N := by ring
      _ = c N * w ^ N * G.Z N := by rw [hwN]

/-- Comparison of the plain moment series `Σ N, b^N Z_N` in the fugacity. -/
theorem summable_pow_at (G : GrandEnsemble) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : Summable fun N => b ^ N * G.Z N) : Summable fun N => a ^ N * G.Z N := by
  refine Summable.of_nonneg_of_le (fun N => ?_) (fun N => ?_) h
  · exact mul_nonneg (pow_nonneg ha N) (G.Z_nonneg N)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab N) (G.Z_nonneg N)

/-- Comparison of the plain derivative moment series `Σ N, b^(N-1) Z_N`. -/
theorem summable_pow_pred_at (G : GrandEnsemble) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : Summable fun N => b ^ (N - 1) * G.Z N) :
    Summable fun N => a ^ (N - 1) * G.Z N := by
  refine Summable.of_nonneg_of_le (fun N => ?_) (fun N => ?_) h
  · exact mul_nonneg (pow_nonneg ha (N - 1)) (G.Z_nonneg N)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab (N - 1)) (G.Z_nonneg N)

/-- Termwise comparison of moment series at two fugacities. -/
theorem summable_moments_at (G : GrandEnsemble) {c : ℕ → ℝ} (hc : ∀ N, 0 ≤ c N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : Summable fun N => c N * b ^ N * G.Z N) :
    Summable fun N => c N * a ^ N * G.Z N := by
  refine Summable.of_nonneg_of_le (fun N => ?_) (fun N => ?_) h
  · exact mul_nonneg (mul_nonneg (hc N) (pow_nonneg ha N)) (G.Z_nonneg N)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab N) (hc N)) (G.Z_nonneg N)

/-- Termwise comparison of the derivative (falling power) moment series at two
fugacities. -/
theorem summable_moments_pred_at (G : GrandEnsemble) {c : ℕ → ℝ} (hc : ∀ N, 0 ≤ c N)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : Summable fun N => c N * b ^ (N - 1) * G.Z N) :
    Summable fun N => c N * a ^ (N - 1) * G.Z N := by
  refine Summable.of_nonneg_of_le (fun N => ?_) (fun N => ?_) h
  · exact mul_nonneg (mul_nonneg (hc N) (pow_nonneg ha (N - 1))) (G.Z_nonneg N)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (N - 1)) (hc N)) (G.Z_nonneg N)

/-- The plain moment series at `z'` is summable when the second moment series
at `z'` is. -/
theorem summable_pow_of_second_moment (G : GrandEnsemble) {z' : ℝ} (hz' : 0 < z')
    (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    Summable fun N => z' ^ N * G.Z N := by
  refine summable_of_nonneg_of_tail_le
    (f := fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) ?_ ?_ hB
  · intro n
    exact mul_nonneg (pow_nonneg hz'.le n) (G.Z_nonneg n)
  · intro n
    have hge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hle : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hx0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := le_trans zero_le_one hle
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul hle hle zero_le_one hx0
        _ = ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
    have hpow : 0 ≤ z' ^ (n + 1) := pow_nonneg hz'.le _
    have hZ : 0 ≤ G.Z (n + 1) := G.Z_nonneg _
    have hkey : z' ^ (n + 1) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * z' ^ (n + 1) := by
      calc z' ^ (n + 1) = 1 * z' ^ (n + 1) := (one_mul _).symm
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * z' ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hge hpow
    exact mul_le_mul_of_nonneg_right hkey hZ

/-- The first moment series at `z'` is summable when the second moment series
at `z'` is. -/
theorem summable_first_of_second_moment (G : GrandEnsemble) {z' : ℝ} (hz' : 0 < z')
    (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    Summable fun N : ℕ => (N : ℝ) * z' ^ N * G.Z N := by
  refine summable_of_nonneg_of_tail_le
    (f := fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) ?_ ?_ hB
  · intro n
    exact mul_nonneg
      (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hz'.le n)) (G.Z_nonneg n)
  · intro n
    have hge : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have hpos : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      have hx0 : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := le_trans zero_le_one hpos
      calc ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
        _ ≤ ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hpos hx0
        _ = ((n + 1 : ℕ) : ℝ) ^ 2 := by ring
    have hpow : 0 ≤ z' ^ (n + 1) := pow_nonneg hz'.le _
    have hZ : 0 ≤ G.Z (n + 1) := G.Z_nonneg _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hge hpow) hZ

/-! ### The moment series at a fixed fugacity `w` inside the radius -/

/-- The grand partition function series converges at any `w ∈ (0, z')`. -/
theorem summable_grandPartition_of_lt (G : GrandEnsemble) {w z' : ℝ} (hw : 0 < w)
    (hwz : w < z') (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    Summable fun N => w ^ N * G.Z N :=
  summable_pow_at G hw.le hwz.le
    (summable_pow_of_second_moment G (lt_trans hw hwz) hB)

/-- The first moment series converges at any `w ∈ (0, z')`. -/
theorem summable_numberSum_of_lt (G : GrandEnsemble) {w z' : ℝ} (hw : 0 < w)
    (hwz : w < z') (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    Summable fun N : ℕ => (N : ℝ) * w ^ N * G.Z N :=
  summable_moments_at G (c := fun N : ℕ => (N : ℝ)) (fun N => Nat.cast_nonneg N)
    hw.le hwz.le (summable_first_of_second_moment G (lt_trans hw hwz) hB)

/-- The second moment series converges at any `w ∈ (0, z')`. -/
theorem summable_numberSquareSum_of_lt (G : GrandEnsemble) {w z' : ℝ} (hw : 0 < w)
    (hwz : w < z') (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    Summable fun N : ℕ => (N : ℝ) ^ 2 * w ^ N * G.Z N :=
  summable_moments_at G (c := fun N : ℕ => (N : ℝ) ^ 2) (fun N => by positivity)
    hw.le hwz.le hB

/-- The derivative series `Σ N w^(N-1) Z_N` converges at any `w ∈ (0, z')`. -/
theorem summable_fugacityDeriv_of_lt (G : GrandEnsemble) {w z' : ℝ} (hw : 0 < w)
    (hwz : w < z') (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    Summable fun N : ℕ => (N : ℝ) * w ^ (N - 1) * G.Z N := by
  have h2 : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ (N - 1) * G.Z N :=
    summable_mul_pow_pred G (lt_trans hw hwz) hB
  have h1 : Summable fun N : ℕ => (N : ℝ) * z' ^ (N - 1) * G.Z N := by
    refine Summable.of_nonneg_of_le (fun N => ?_) (fun N => ?_) h2
    · exact mul_nonneg
        (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg (le_of_lt (lt_trans hw hwz)) (N - 1)))
        (G.Z_nonneg N)
    · have hge : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos N with h0 | hN
        · simp [h0]
        · have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          have hx0 : (0 : ℝ) ≤ (N : ℝ) := le_trans zero_le_one h1
          calc (N : ℝ) = (N : ℝ) * 1 := (mul_one _).symm
            _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left h1 hx0
            _ = (N : ℝ) ^ 2 := by ring
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hge (pow_nonneg (le_of_lt (lt_trans hw hwz)) (N - 1)))
        (G.Z_nonneg N)
  exact summable_moments_pred_at G (c := fun N : ℕ => (N : ℝ)) (fun N => Nat.cast_nonneg N)
    hw.le hwz.le h1

/-- The second derivative series `Σ N² w^(N-1) Z_N` converges at any
`w ∈ (0, z')`. -/
theorem summable_fugacitySecondDeriv_of_lt (G : GrandEnsemble) {w z' : ℝ} (hw : 0 < w)
    (hwz : w < z') (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    Summable fun N : ℕ => (N : ℝ) ^ 2 * w ^ (N - 1) * G.Z N :=
  summable_moments_pred_at G (c := fun N : ℕ => (N : ℝ) ^ 2) (fun N => by positivity)
    hw.le hwz.le (summable_mul_pow_pred G (lt_trans hw hwz) hB)

/-- The grand partition function is positive whenever the fugacity is positive
and the defining series converges. -/
theorem grandPartition_pos (G : GrandEnsemble) {z : ℝ} (hz : 0 < z)
    (h : Summable fun N => z ^ N * G.Z N) : 0 < grandPartition G z := by
  have hnonneg : ∀ N, 0 ≤ z ^ N * G.Z N := fun N =>
    mul_nonneg (pow_nonneg hz.le N) (G.Z_nonneg N)
  have h0 : 0 < z ^ 0 * G.Z 0 := by simpa using G.Z_zero_pos
  exact Summable.tsum_pos h hnonneg 0 h0

/-! ### Term-by-term differentiation -/

/-- The derivative series of `Ξ` at any fugacity `w` in `(0, z')`, where the
second moment series converges at `z'`. -/
theorem hasDerivAt_grandPartition_of_summable (G : GrandEnsemble) {z' : ℝ} (hz' : 0 < z')
    (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    ∀ w ∈ Set.Ioo (0 : ℝ) z',
      HasDerivAt (fun v => grandPartition G v) (fugacityDeriv G w) w := by
  have hBpred : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ (N - 1) * G.Z N :=
    summable_mul_pow_pred G hz' hB
  intro w hw
  obtain ⟨hw0, hwz⟩ := hw
  have hbase : Summable fun N => w ^ N * G.Z N :=
    summable_grandPartition_of_lt G hw0 hwz hB
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n v => v ^ n * G.Z n)
    (g' := fun n v => (n : ℝ) * v ^ (n - 1) * G.Z n)
    (u := fun N : ℕ => (N : ℝ) ^ 2 * z' ^ (N - 1) * G.Z N)
    (t := Set.Ioo (0 : ℝ) z') (y₀ := w) (y := w)
    hBpred isOpen_Ioo isPreconnected_Ioo ?_ ?_ ⟨hw0, hwz⟩ hbase ⟨hw0, hwz⟩
  · intro n y _
    exact (hasDerivAt_pow n y).mul_const (G.Z n)
  · intro n y hy
    obtain ⟨hy0, hyz⟩ := hy
    have hkey : (n : ℝ) * y ^ (n - 1) ≤ (n : ℝ) ^ 2 * z' ^ (n - 1) := by
      have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with h0 | hn
        · simp [h0]
        · have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hx0 : (0 : ℝ) ≤ (n : ℝ) := le_trans zero_le_one h1n
          calc (n : ℝ) = (n : ℝ) * 1 := (mul_one _).symm
            _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_left h1n hx0
            _ = (n : ℝ) ^ 2 := by ring
      have h2 : y ^ (n - 1) ≤ z' ^ (n - 1) :=
        pow_le_pow_left₀ hy0.le hyz.le (n - 1)
      exact mul_le_mul h1 h2 (pow_nonneg (le_of_lt hy0) (n - 1)) (by positivity)
    have hnonneg : 0 ≤ (n : ℝ) * y ^ (n - 1) * G.Z n :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (le_of_lt hy0) _))
        (G.Z_nonneg n)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right hkey (G.Z_nonneg n)

/-- The derivative of the first moment series `Σ N w^N Z_N` at any fugacity `w`
in `(0, z')`, where the second moment series converges at `z'`. -/
theorem hasDerivAt_numberSum_of_summable (G : GrandEnsemble) {z' : ℝ} (hz' : 0 < z')
    (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    ∀ w ∈ Set.Ioo (0 : ℝ) z',
      HasDerivAt (fun v => numberSum G v) (fugacitySecondDeriv G w) w := by
  have hBpred : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ (N - 1) * G.Z N :=
    summable_mul_pow_pred G hz' hB
  intro w hw
  obtain ⟨hw0, hwz⟩ := hw
  have hbase : Summable fun N : ℕ => (N : ℝ) * w ^ N * G.Z N :=
    summable_numberSum_of_lt G hw0 hwz hB
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n v => (n : ℝ) * v ^ n * G.Z n)
    (g' := fun n v => (n : ℝ) ^ 2 * v ^ (n - 1) * G.Z n)
    (u := fun N : ℕ => (N : ℝ) ^ 2 * z' ^ (N - 1) * G.Z N)
    (t := Set.Ioo (0 : ℝ) z') (y₀ := w) (y := w)
    hBpred isOpen_Ioo isPreconnected_Ioo ?_ ?_ ⟨hw0, hwz⟩ hbase ⟨hw0, hwz⟩
  · intro n y _
    have h := ((hasDerivAt_pow n y).const_mul (n : ℝ)).mul_const (G.Z n)
    convert h using 1
    ring
  · intro n y hy
    obtain ⟨hy0, hyz⟩ := hy
    have hkey : (n : ℝ) ^ 2 * y ^ (n - 1) ≤ (n : ℝ) ^ 2 * z' ^ (n - 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le hyz.le (n - 1)) (by positivity)
    have hnonneg : 0 ≤ (n : ℝ) ^ 2 * y ^ (n - 1) * G.Z n :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (le_of_lt hy0) _))
        (G.Z_nonneg n)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    exact mul_le_mul_of_nonneg_right hkey (G.Z_nonneg n)

/-! ### The fugacity derivatives of `ln Ξ` -/

/-- `⟨N⟩ = z ∂_z ln Ξ`: the mean particle number is the first logarithmic
fugacity derivative of the grand partition function. -/
theorem meanNumber_eq_fugacity_deriv_log (G : GrandEnsemble) {z z' : ℝ} (hz : 0 < z)
    (hzz' : z < z') (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    meanNumber G z = z * deriv (fun w => Real.log (grandPartition G w)) z := by
  have hz' : 0 < z' := lt_trans hz hzz'
  have hmem : z ∈ Set.Ioo (0 : ℝ) z' := ⟨hz, hzz'⟩
  have hsum : Summable fun N => z ^ N * G.Z N := summable_grandPartition_of_lt G hz hzz' hB
  have hpos : 0 < grandPartition G z := grandPartition_pos G hz hsum
  have hlog : HasDerivAt (fun w => Real.log (grandPartition G w))
      (fugacityDeriv G z / grandPartition G z) z :=
    ((hasDerivAt_grandPartition_of_summable G hz' hB) z hmem).log (ne_of_gt hpos)
  rw [hlog.deriv]
  have hmul : z * fugacityDeriv G z = numberSum G z :=
    mul_tsum_pow_pred G (c := fun N : ℕ => (N : ℝ)) (by simp)
      (summable_fugacityDeriv_of_lt G hz hzz' hB)
  rw [← mul_div_assoc, hmul]
  rfl

/-- `Var(N) = (z ∂_z)² ln Ξ`: the particle-number variance is the second
logarithmic fugacity derivative of the grand partition function. -/
theorem numberVariance_eq_second_fugacity_deriv (G : GrandEnsemble) {z z' : ℝ}
    (hz : 0 < z) (hzz' : z < z')
    (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    numberVariance G z
      = z * deriv (fun w => w * deriv (fun v => Real.log (grandPartition G v)) w) z := by
  have hz' : 0 < z' := lt_trans hz hzz'
  have hmem : z ∈ Set.Ioo (0 : ℝ) z' := ⟨hz, hzz'⟩
  have hsum : Summable fun N => z ^ N * G.Z N := summable_grandPartition_of_lt G hz hzz' hB
  have hpos : 0 < grandPartition G z := grandPartition_pos G hz hsum
  have hΞ := hasDerivAt_grandPartition_of_summable G hz' hB
  have hA := hasDerivAt_numberSum_of_summable G hz' hB
  -- the derivative of `ln Ξ` on the disc
  have hlogderiv : ∀ w ∈ Set.Ioo (0 : ℝ) z',
      deriv (fun v => Real.log (grandPartition G v)) w
        = fugacityDeriv G w / grandPartition G w := by
    intro w hw
    have hw' : 0 < w := hw.1
    have hsumw : Summable fun N => w ^ N * G.Z N :=
      summable_grandPartition_of_lt G hw' hw.2 hB
    exact ((hΞ w hw).log (ne_of_gt (grandPartition_pos G hw' hsumw))).deriv
  -- the function `w ↦ w * ∂_w ln Ξ` agrees with `w ↦ ⟨N⟩` near `z`
  have heventually : (fun w => w * deriv (fun v => Real.log (grandPartition G v)) w)
      =ᶠ[𝓝 z] (fun w => numberSum G w / grandPartition G w) := by
    filter_upwards [isOpen_Ioo.mem_nhds hmem] with w hw
    rw [hlogderiv w hw]
    have hmul : w * fugacityDeriv G w = numberSum G w :=
      mul_tsum_pow_pred G (c := fun N : ℕ => (N : ℝ)) (by simp)
        (summable_fugacityDeriv_of_lt G hw.1 hw.2 hB)
    rw [← mul_div_assoc, hmul]
  rw [heventually.deriv_eq]
  have hmeanderiv : HasDerivAt (fun w => numberSum G w / grandPartition G w)
      ((fugacitySecondDeriv G z * grandPartition G z
        - numberSum G z * fugacityDeriv G z) / grandPartition G z ^ 2) z :=
    (hA z hmem).div (hΞ z hmem) (ne_of_gt hpos)
  rw [hmeanderiv.deriv]
  have hAmul : z * fugacitySecondDeriv G z = numberSquareSum G z :=
    mul_tsum_pow_pred G (c := fun N : ℕ => (N : ℝ) ^ 2) (by simp)
      (summable_fugacitySecondDeriv_of_lt G hz hzz' hB)
  have hΞmul : z * fugacityDeriv G z = numberSum G z :=
    mul_tsum_pow_pred G (c := fun N : ℕ => (N : ℝ)) (by simp)
      (summable_fugacityDeriv_of_lt G hz hzz' hB)
  have hLHS : numberVariance G z
      = z * fugacitySecondDeriv G z / grandPartition G z
        - (z * fugacityDeriv G z / grandPartition G z) ^ 2 := by
    unfold numberVariance secondMoment meanNumber
    rw [hAmul, hΞmul]
  rw [hLHS]
  field_simp
  rw [← hΞmul]
  ring

/-- The two card identities for the grand canonical ensemble: the mean particle
number and the particle-number variance are the first and second logarithmic
fugacity derivatives of `Ξ`. -/
theorem grand_canonical_identities (G : GrandEnsemble) {z z' : ℝ} (hz : 0 < z)
    (hzz' : z < z') (hB : Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * G.Z N) :
    meanNumber G z = z * deriv (fun w => Real.log (grandPartition G w)) z ∧
      numberVariance G z
        = z * deriv (fun w => w * deriv (fun v => Real.log (grandPartition G v)) w) z :=
  ⟨meanNumber_eq_fugacity_deriv_log G hz hzz' hB,
    numberVariance_eq_second_fugacity_deriv G hz hzz' hB⟩

/-! ### Pressure -/

/-- `p V = k_B T ln Ξ`: the pressure generated by the grand potential. -/
theorem pressure_mul_volume (C : ChemLean.Kernel.PhysicalConstants) (T V : ℝ)
    (G : GrandEnsemble) (z : ℝ) (hV : V ≠ 0) :
    pressure C T V G z * V = C.kB * T * Real.log (grandPartition G z) := by
  unfold pressure
  field_simp

/-! ### The classical monatomic ideal gas -/

/-- The grand partition function of the ideal gas is the exponential of the
mean occupation `z V / λ³`, i.e. `Ξ = Σ_N (z V / λ³)^N / N ! = exp(z V / λ³)`. -/
theorem grandPartition_idealGas (V lam z : ℝ) (hV : 0 ≤ V) (hlam : 0 < lam) :
    grandPartition (idealGas V lam hV hlam) z = Real.exp (z * (V / lam ^ 3)) := by
  have hexp : Real.exp (z * (V / lam ^ 3))
      = ∑' N : ℕ, (z * (V / lam ^ 3)) ^ N / (N.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact congr_fun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (z * (V / lam ^ 3))
  rw [hexp]
  change (∑' N : ℕ, z ^ N * (idealGas V lam hV hlam).Z N)
      = ∑' N : ℕ, (z * (V / lam ^ 3)) ^ N / (N.factorial : ℝ)
  refine tsum_congr fun N => ?_
  have hZ : (idealGas V lam hV hlam).Z N = (V / lam ^ 3) ^ N / (N.factorial : ℝ) := rfl
  rw [hZ, mul_pow]
  ring

/-- `N² ≤ 4^N` for natural numbers, used to dominate the second moment series of
the ideal gas by a factorial series. -/
theorem natCast_sq_le_four_pow (N : ℕ) : (N : ℝ) ^ 2 ≤ (4 : ℝ) ^ N := by
  have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
  have h2 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  calc (N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ N) ^ 2 := pow_le_pow_left₀ h2 h1 2
    _ = (4 : ℝ) ^ N := by
        rw [← pow_mul, show N * 2 = 2 * N by ring, pow_mul]
        norm_num

/-- The second moment series of the classical ideal gas converges at every
nonnegative fugacity. -/
theorem summable_idealGas_secondMoment (V lam z' : ℝ) (hV : 0 ≤ V) (hlam : 0 < lam)
    (hz' : 0 ≤ z') :
    Summable fun N : ℕ => (N : ℝ) ^ 2 * z' ^ N * (idealGas V lam hV hlam).Z N := by
  have hc : 0 ≤ V / lam ^ 3 := div_nonneg hV (pow_pos hlam 3).le
  have hx : 0 ≤ z' * (V / lam ^ 3) := mul_nonneg hz' hc
  have hbase : Summable fun N : ℕ =>
      (4 * (z' * (V / lam ^ 3))) ^ N / (N.factorial : ℝ) :=
    Real.summable_pow_div_factorial _
  refine Summable.of_nonneg_of_le (fun N => ?_) (fun N => ?_) hbase
  · have hZ : (idealGas V lam hV hlam).Z N = (V / lam ^ 3) ^ N / (N.factorial : ℝ) := rfl
    rw [hZ]
    positivity
  · have hZ : (idealGas V lam hV hlam).Z N = (V / lam ^ 3) ^ N / (N.factorial : ℝ) := rfl
    rw [hZ]
    have hfac : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have hsq : (N : ℝ) ^ 2 ≤ (4 : ℝ) ^ N := natCast_sq_le_four_pow N
    have hpow : 0 ≤ (z' * (V / lam ^ 3)) ^ N := pow_nonneg hx N
    have hkey : (N : ℝ) ^ 2 * (z' * (V / lam ^ 3)) ^ N
        ≤ (4 * (z' * (V / lam ^ 3))) ^ N := by
      calc (N : ℝ) ^ 2 * (z' * (V / lam ^ 3)) ^ N
          ≤ (4 : ℝ) ^ N * (z' * (V / lam ^ 3)) ^ N :=
              mul_le_mul_of_nonneg_right hsq hpow
        _ = (4 * (z' * (V / lam ^ 3))) ^ N := by rw [← mul_pow]
    have hleft : (N : ℝ) ^ 2 * z' ^ N * ((V / lam ^ 3) ^ N / (N.factorial : ℝ))
        = (N : ℝ) ^ 2 * (z' * (V / lam ^ 3)) ^ N / (N.factorial : ℝ) := by
      rw [mul_pow]
      ring
    rw [hleft]
    exact div_le_div_of_nonneg_right hkey hfac.le

/-- `⟨N⟩ = z V / λ³` for the classical monatomic ideal gas. -/
theorem meanNumber_idealGas (V lam z : ℝ) (hV : 0 < V) (hlam : 0 < lam) (hz : 0 < z) :
    meanNumber (idealGas V lam hV.le hlam) z = z * (V / lam ^ 3) := by
  have hz' : z < z + 1 := by linarith
  have hB : Summable fun N : ℕ =>
      (N : ℝ) ^ 2 * (z + 1) ^ N * (idealGas V lam hV.le hlam).Z N :=
    summable_idealGas_secondMoment V lam (z + 1) hV.le hlam (by linarith)
  have hmean := (grand_canonical_identities (idealGas V lam hV.le hlam) hz hz' hB).1
  rw [hmean]
  have hfun : (fun w => Real.log (grandPartition (idealGas V lam hV.le hlam) w))
      = fun w => w * (V / lam ^ 3) := by
    funext w
    rw [grandPartition_idealGas V lam w hV.le hlam, Real.log_exp]
  rw [hfun]
  have hderiv : HasDerivAt (fun w : ℝ => w * (V / lam ^ 3)) (1 * (V / lam ^ 3)) z :=
    (hasDerivAt_id z).mul_const (V / lam ^ 3)
  rw [hderiv.deriv]
  ring

/-- `Var(N) = z V / λ³ = ⟨N⟩` for the classical monatomic ideal gas (Poisson
statistics of the ideal gas). -/
theorem numberVariance_idealGas (V lam z : ℝ) (hV : 0 < V) (hlam : 0 < lam)
    (hz : 0 < z) :
    numberVariance (idealGas V lam hV.le hlam) z = z * (V / lam ^ 3) := by
  have hz' : z < z + 1 := by linarith
  have hB : Summable fun N : ℕ =>
      (N : ℝ) ^ 2 * (z + 1) ^ N * (idealGas V lam hV.le hlam).Z N :=
    summable_idealGas_secondMoment V lam (z + 1) hV.le hlam (by linarith)
  have hvar := (grand_canonical_identities (idealGas V lam hV.le hlam) hz hz' hB).2
  rw [hvar]
  have hderiv : ∀ w : ℝ,
      deriv (fun v => Real.log (grandPartition (idealGas V lam hV.le hlam) v)) w
        = V / lam ^ 3 := by
    intro w
    have hfun : (fun v => Real.log (grandPartition (idealGas V lam hV.le hlam) v))
        = fun v => v * (V / lam ^ 3) := by
      funext v
      rw [grandPartition_idealGas V lam v hV.le hlam, Real.log_exp]
    rw [hfun]
    have hd : HasDerivAt (fun v : ℝ => v * (V / lam ^ 3)) (1 * (V / lam ^ 3)) w :=
      (hasDerivAt_id w).mul_const (V / lam ^ 3)
    rw [hd.deriv]
    ring
  have hfun2 : (fun w => w * deriv (fun v => Real.log (grandPartition (idealGas V lam hV.le hlam) v)) w)
      = fun w => w * (V / lam ^ 3) := by
    funext w
    rw [hderiv w]
  rw [hfun2]
  have hd2 : HasDerivAt (fun w : ℝ => w * (V / lam ^ 3)) (1 * (V / lam ^ 3)) z :=
    (hasDerivAt_id z).mul_const (V / lam ^ 3)
  rw [hd2.deriv]
  ring

/-- `⟨N⟩ / V = z / λ³`: the density relation of the classical monatomic ideal
gas, valid whenever the grand series converges. -/
theorem idealGas_density (V lam z : ℝ) (hV : 0 < V) (hlam : 0 < lam) (hz : 0 < z) :
    meanNumber (idealGas V lam hV.le hlam) z / V = z / lam ^ 3 := by
  rw [meanNumber_idealGas V lam z hV hlam hz]
  field_simp

/-- `p V = ⟨N⟩ k_B T` for the classical monatomic ideal gas, obtained by
combining the grand canonical pressure identity with the density relation. -/
theorem idealGas_pressure_mul_volume (C : ChemLean.Kernel.PhysicalConstants) (T V lam z : ℝ)
    (hV : 0 < V) (hlam : 0 < lam) (hz : 0 < z) :
    pressure C T V (idealGas V lam hV.le hlam) z * V
      = C.kB * T * meanNumber (idealGas V lam hV.le hlam) z := by
  rw [pressure_mul_volume C T V _ z (ne_of_gt hV),
    grandPartition_idealGas V lam z hV.le hlam, Real.log_exp,
    meanNumber_idealGas V lam z hV hlam hz]

/-- Density relation in terms of the thermal wavelength
`λ_T = h / sqrt(2 π m k_B T)`. -/
theorem idealGas_density_thermalWavelength (C : ChemLean.Kernel.PhysicalConstants)
    (m T V z : ℝ) (hm : 0 < m) (hT : 0 < T) (hV : 0 < V) (hz : 0 < z) :
    meanNumber (idealGas V (thermalWavelength C m T) hV.le
        (thermalWavelength_pos C hm hT)) z / V
      = z / (thermalWavelength C m T) ^ 3 :=
  idealGas_density V (thermalWavelength C m T) z hV (thermalWavelength_pos C hm hT) hz

/-- The card's density relation at a fixed chemical potential `μ`, with
`z = exp(μ / (k_B T))`. -/
theorem idealGas_density_at_chemicalPotential (C : ChemLean.Kernel.PhysicalConstants)
    (m T V μ : ℝ) (hm : 0 < m) (hT : 0 < T) (hV : 0 < V) :
    meanNumber (idealGas V (thermalWavelength C m T) hV.le
        (thermalWavelength_pos C hm hT)) (fugacity C T μ) / V
      = fugacity C T μ / (thermalWavelength C m T) ^ 3 :=
  idealGas_density_thermalWavelength C m T V (fugacity C T μ) hm hT hV (fugacity_pos C T μ)

/-! ### Non-triviality checks

Concrete evaluations show that the identities are not vacuous: the ideal gas at
`z = 3`, `V = 2`, `λ = 1` has `⟨N⟩ = 6` and `Var(N) = 6`, so the density is
`3`.
-/

/-- At `z = 3`, `V = 2`, `λ = 1` the ideal gas has mean particle number `6`. -/
theorem idealGas_meanNumber_six :
    meanNumber (idealGas 2 1 (by norm_num) (by norm_num)) 3 = 6 := by
  rw [meanNumber_idealGas 2 1 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- At `z = 3`, `V = 2`, `λ = 1` the ideal gas has variance `6`. -/
theorem idealGas_variance_six :
    numberVariance (idealGas 2 1 (by norm_num) (by norm_num)) 3 = 6 := by
  rw [numberVariance_idealGas 2 1 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- At `z = 3`, `V = 2`, `λ = 1` the ideal gas has density `3`. -/
theorem idealGas_density_three :
    meanNumber (idealGas 2 1 (by norm_num) (by norm_num)) 3 / 2 = 3 := by
  rw [idealGas_density 2 1 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- The general identity specialises to the ideal gas: at `z = 3`, `V = 2`,
`λ = 1` the first logarithmic fugacity derivative of `ln Ξ` equals `6 / 3`. -/
theorem grand_canonical_identities_idealGas_six :
    meanNumber (idealGas 2 1 (by norm_num) (by norm_num)) 3
      = 3 * deriv (fun w => Real.log (grandPartition (idealGas 2 1 (by norm_num) (by norm_num)) w)) 3 := by
  have hB : Summable fun N : ℕ =>
      (N : ℝ) ^ 2 * (3 + 1) ^ N * (idealGas 2 1 (by norm_num) (by norm_num)).Z N :=
    summable_idealGas_secondMoment 2 1 (3 + 1 : ℝ) (by norm_num) (by norm_num) (by norm_num)
  exact (grand_canonical_identities (idealGas 2 1 (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) hB).1

end GRAND
