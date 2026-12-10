/-
  Theory TH-000087 — Franck–Condon factors and the Huang–Rhys Poisson distribution
  Proofs module (auxiliary series lemmas).

  The Franck–Condon intensities of the card,

      P_v = e^{-S} S^v / v!,

  form a probability distribution on the final vibrational quantum number
  `v : ℕ`.  This module establishes the analytic core needed by
  `Statements.lean`:

  * `FCPOIS.hasSum_exp_series` — the exponential series `∑ x^n/n! = e^x`
    (read off from `NormedSpace.exp_eq_tsum_div` and
    `Real.summable_pow_div_factorial` of mathlib).
  * `FCPOIS.hasSum_fcIntensity` — the normalization `∑_v P_v = 1`.
  * `FCPOIS.hasSum_fcIntensity_mul_pow` — the generating function
    `∑_v P_v z^v = e^{S(z-1)}`.
  * `FCPOIS.fcIntensity_succ_mul` and `FCPOIS.fcIntensity_two_succ_mul` — the
    shift identities `(v+1) P_{v+1} = S P_v` and
    `(v+2)(v+1) P_{v+2} = S² P_v` that turn the factorial denominators into the
    falling-factorial moments.
  * `FCPOIS.hasSum_fcIntensity_mean`, `..._factorialMoment`,
    `..._secondMoment`, `..._variance` — the HasSum forms of `∑ v P_v = S`,
    `∑ v(v-1) P_v = S²`, `∑ v² P_v = S² + S` and `∑ (v-S)² P_v = S`.

  All results hold for an arbitrary real `S`; the probability interpretation
  (`0 ≤ P_v ≤ 1`) additionally assumes `0 ≤ S` and is stated in
  `Statements.lean`.

  理论卡 TH-000087 —— Franck–Condon 因子与 Huang–Rhys Poisson 分布，证明模块
  （级数辅助引理）。本模块给出 `Statements.lean` 所需的解析核心：指数级数、
  归一化 `∑_v P_v = 1`、生成函数 `∑_v P_v z^v = e^{S(z-1)}`、位移恒等式
  `(v+1) P_{v+1} = S P_v` 与 `(v+2)(v+1) P_{v+2} = S² P_v`，以及
  `∑ v P_v = S`、`∑ v(v-1) P_v = S²`、`∑ v² P_v = S² + S`、
  `∑ (v-S)² P_v = S` 的 HasSum 形式。所有结论对任意实数 `S` 成立；概率解释
  （`0 ≤ P_v ≤ 1`）额外要求 `0 ≤ S`，在 `Statements.lean` 中给出。
-/
import Definitions

namespace FCPOIS

open scoped BigOperators

noncomputable section

/-! ### The exponential series -/

/-- The exponential series: `∑_{n} x^n / n! = e^x` for real `x`.
    指数级数：对实数 `x` 有 `∑_{n} x^n / n! = e^x`。 -/
theorem hasSum_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

/-! ### Normalization and generating function -/

/-- The Franck–Condon intensities sum to one: `∑_v P_v = 1`, the card's sum rule
    in `HasSum` form.  This is the card's `∑_{v=0}^∞ P_v = 1`.
    Franck–Condon 强度归一：`∑_v P_v = 1`，即卡片求和定则的 `HasSum` 形式。 -/
theorem hasSum_fcIntensity (S : ℝ) : HasSum (fcIntensity S) 1 := by
  have h := (hasSum_exp_series S).mul_left (Real.exp (-S))
  have hv : Real.exp (-S) * Real.exp S = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rwa [hv] at h

/-- The generating function of the Franck–Condon intensities:
    `∑_v P_v z^v = e^{S(z-1)}` for every real `z` and `S`, the card's
    `∑_v P_v z^v = e^{S(z-1)}`.
    Franck–Condon 强度的生成函数：对任意实数 `z`、`S` 有
    `∑_v P_v z^v = e^{S(z-1)}`。 -/
theorem hasSum_fcIntensity_mul_pow (S z : ℝ) :
    HasSum (fun v : ℕ => fcIntensity S v * z ^ v) (Real.exp (S * (z - 1))) := by
  have h := (hasSum_exp_series (S * z)).mul_left (Real.exp (-S))
  have hfun : (fun v : ℕ => fcIntensity S v * z ^ v)
      = fun v : ℕ => Real.exp (-S) * ((S * z) ^ v / (v.factorial : ℝ)) := by
    funext v
    rw [fcIntensity, mul_pow]
    have hf : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero v
    field_simp
  have hval : Real.exp (-S) * Real.exp (S * z) = Real.exp (S * (z - 1)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hval] at h
  rw [hfun]
  exact h

/-! ### Shift identities for the factorial denominator -/

/-- Shift identity `(v+1) P_{v+1} = S P_v`: multiplying the intensity at `v+1` by
    the quantum number `v+1` cancels the extra factorial factor.
    位移恒等式 `(v+1) P_{v+1} = S P_v`：把 `v+1` 处的强度乘以量子数 `v+1`
    恰好消去多出的阶乘因子。 -/
theorem fcIntensity_succ_mul (S : ℝ) (v : ℕ) :
    ((v + 1 : ℕ) : ℝ) * fcIntensity S (v + 1) = S * fcIntensity S v := by
  rw [fcIntensity, fcIntensity, Nat.factorial_succ]
  have h1 : ((v : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero v
  push_cast
  field_simp
  rw [pow_succ]
  ring

/-- Two-step shift identity `(v+2)(v+1) P_{v+2} = S² P_v`, the falling-factorial
    form of the second moment.
    两步位移恒等式 `(v+2)(v+1) P_{v+2} = S² P_v`，即第二阶乘矩的下降阶乘形式。 -/
theorem fcIntensity_two_succ_mul (S : ℝ) (v : ℕ) :
    ((v + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) * fcIntensity S (v + 2) = S ^ 2 * fcIntensity S v := by
  rw [fcIntensity, fcIntensity, Nat.factorial_succ (v + 1), Nat.factorial_succ v]
  have h1 : ((v : ℝ) + 2) ≠ 0 := by positivity
  have h2 : ((v : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero v
  push_cast
  field_simp
  rw [pow_add]
  ring

/-! ### The moments -/

/-- The mean vibrational excitation equals the Huang–Rhys factor:
    `∑_v v P_v = S`, the card's `∑_v v P_v = S`.
    平均振动激发数等于 Huang–Rhys 因子：`∑_v v P_v = S`。 -/
theorem hasSum_fcIntensity_mean (S : ℝ) :
    HasSum (fun v : ℕ => (v : ℝ) * fcIntensity S v) S := by
  have hshift : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * fcIntensity S (n + 1)) S := by
    have h : HasSum (fun n : ℕ => S * fcIntensity S n) (S * 1) :=
      (hasSum_fcIntensity S).mul_left S
    rw [mul_one] at h
    have hfun : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * fcIntensity S (n + 1))
        = fun n : ℕ => S * fcIntensity S n := by
      funext n
      exact fcIntensity_succ_mul S n
    rw [hfun]
    exact h
  have h := (hasSum_nat_add_iff (f := fun v : ℕ => (v : ℝ) * fcIntensity S v) 1).mp hshift
  simpa using h

/-- The falling-factorial moment: `∑_v v (v-1) P_v = S²`.
    下降阶乘矩：`∑_v v (v-1) P_v = S²`。 -/
theorem hasSum_fcIntensity_factorialMoment (S : ℝ) :
    HasSum (fun v : ℕ => ((v : ℝ) * ((v : ℝ) - 1)) * fcIntensity S v) (S ^ 2) := by
  have hshift : HasSum
      (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * fcIntensity S (n + 2))
      (S ^ 2) := by
    have h : HasSum (fun n : ℕ => S ^ 2 * fcIntensity S n) (S ^ 2 * 1) :=
      (hasSum_fcIntensity S).mul_left (S ^ 2)
    rw [mul_one] at h
    have hfun : (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * fcIntensity S (n + 2))
        = fun n : ℕ => S ^ 2 * fcIntensity S n := by
      funext n
      rw [← fcIntensity_two_succ_mul S n]
      push_cast
      ring
    rw [hfun]
    exact h
  have h := (hasSum_nat_add_iff
    (f := fun v : ℕ => ((v : ℝ) * ((v : ℝ) - 1)) * fcIntensity S v) 2).mp hshift
  have hsum : (∑ i ∈ Finset.range 2, ((i : ℝ) * ((i : ℝ) - 1)) * fcIntensity S i) = 0 := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h
  simpa using h

/-- The second moment: `∑_v v² P_v = S² + S`.
    二阶矩：`∑_v v² P_v = S² + S`。 -/
theorem hasSum_fcIntensity_secondMoment (S : ℝ) :
    HasSum (fun v : ℕ => (v : ℝ) ^ 2 * fcIntensity S v) (S ^ 2 + S) := by
  have h := (hasSum_fcIntensity_factorialMoment S).add (hasSum_fcIntensity_mean S)
  have hfun : (fun v : ℕ => (v : ℝ) ^ 2 * fcIntensity S v)
      = fun v : ℕ => ((v : ℝ) * ((v : ℝ) - 1)) * fcIntensity S v + (v : ℝ) * fcIntensity S v := by
    funext v
    ring
  rw [hfun]
  exact h

/-- The variance equals the Huang–Rhys factor:
    `∑_v (v - S)² P_v = S`, so the variance and the mean of the Franck–Condon
    intensities coincide (Fano factor one, the Poisson signature).
    方差等于 Huang–Rhys 因子：`∑_v (v - S)² P_v = S`，即 Franck–Condon 强度的
    方差与均值相等（Fano 因子为一，Poisson 分布的特征）。 -/
theorem hasSum_fcIntensity_variance (S : ℝ) :
    HasSum (fun v : ℕ => ((v : ℝ) - S) ^ 2 * fcIntensity S v) S := by
  have h2 := hasSum_fcIntensity_secondMoment S
  have h1 := (hasSum_fcIntensity_mean S).mul_left (2 * S)
  have h0 := (hasSum_fcIntensity S).mul_left (S ^ 2)
  have h := (h2.sub h1).add h0
  have hval : (S ^ 2 + S) - 2 * S * S + S ^ 2 * 1 = S := by ring
  rw [hval] at h
  have hfun : (fun v : ℕ => ((v : ℝ) - S) ^ 2 * fcIntensity S v)
      = fun v : ℕ =>
          ((v : ℝ) ^ 2 * fcIntensity S v - (2 * S) * ((v : ℝ) * fcIntensity S v))
            + S ^ 2 * fcIntensity S v := by
    funext v
    ring
  rw [hfun]
  exact h

end

end FCPOIS
