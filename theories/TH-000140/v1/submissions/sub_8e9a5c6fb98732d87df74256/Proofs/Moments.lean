/-
  Theory TH-000140 — DECAYSTAT（独立核衰变的二项统计 /
  Binomial Statistics of Independent Nuclear Decays）
  Proofs/Moments.lean — 二项分布的方差。

  【中文】本模块计算 Mathlib 二项分布 `Bin(ℝ, N, p)` 的方差：
  $\operatorname{Var}[\mathrm{id};\mathrm{Bin}(\mathbb R,N,p)]=Np(1-p)$。
  证明利用 `Bin(ℝ, N, p)` 是 $N$ 个独立 Bernoulli 变量之和的前推移
  （`hasLaw_pi_bernoulli_sum`），把坐标取自然数嵌入实数后应用 Mathlib 的
  `variance_sum_pi`（乘积测度下坐标函数之和的方差等于各方差之和）与
  `variance_id_map`，而单个 Bernoulli 变量的方差 $p(1-p)$ 由
  `integral_bernoulliMeasure` 直接算出。Mathlib 目前只提供二项分布的期望，方差在此补足。

  【English】This module computes the variance of Mathlib's binomial distribution:
  $\operatorname{Var}[\mathrm{id};\mathrm{Bin}(\mathbb R,N,p)]=Np(1-p)$.
  The proof uses that `Bin(ℝ, N, p)` is the pushforward of the sum of $N$ independent
  Bernoulli variables (`hasLaw_pi_bernoulli_sum`), embeds the coordinates into the reals,
  and applies Mathlib's `variance_sum_pi` (the variance of a sum of coordinate functions
  under a product measure is the sum of the variances) and `variance_id_map`; the variance
  $p(1-p)$ of a single Bernoulli variable follows directly from
  `integral_bernoulliMeasure`. Mathlib only provides the expectation of the binomial law;
  its variance is supplied here.
-/
import Proofs.BernoulliSum

open scoped MeasureTheory ProbabilityTheory ENNReal NNReal unitInterval
open MeasureTheory Measure Set ProbabilityTheory

namespace DECAYSTAT

/-- 自然数嵌入实数在 Bernoulli 测度下平方可积（属于 $L^2$）。
    The embedding of `ℕ` into `ℝ` is square integrable (in $L^2$) under a
    Bernoulli measure. -/
theorem memLp_two_natCast_bernoulli (p : I) : MemLp (Nat.cast : ℕ → ℝ) 2 (Ber(1, 0, p)) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  simp only [Real.norm_eq_abs, sq_abs]
  exact integrable_bernoulliMeasure 1 0 p _

/-- 单个参数为 $p$ 的 Bernoulli 变量的方差为 $p(1-p)$。
    The variance of a single Bernoulli(`p`) variable is $p(1-p)$. -/
theorem variance_natCast_bernoulli (p : I) :
    Var[(Nat.cast : ℕ → ℝ); Ber(1, 0, p)] = (p : ℝ) * (1 - (p : ℝ)) := by
  have hmean : (∫ x : ℕ, (x : ℝ) ∂Ber(1, 0, p)) = (p : ℝ) := by
    rw [integral_bernoulliMeasure 1 0 p]; simp
  rw [variance_eq_integral (by fun_prop), integral_bernoulliMeasure 1 0 p]
  rw [hmean]
  push_cast
  ring

/-- 二项分布的方差：$\operatorname{Var}[\mathrm{id};\mathrm{Bin}(\mathbb R,N,p)]=Np(1-p)$。
    Variance of the binomial distribution:
    $\operatorname{Var}[\mathrm{id};\mathrm{Bin}(\mathbb R,N,p)]=Np(1-p)$. -/
theorem variance_binomial (N : ℕ) (p : I) :
    Var[id; Bin(ℝ, N, p)] = (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_nat
  have hS : AEMeasurable (fun x : Fin N → ℕ => ∑ i, x i)
      (Measure.pi fun _ : Fin N => Ber(1, 0, p)) :=
    (hasLaw_pi_bernoulli_sum N p).aemeasurable
  have e1 : Bin(ℝ, N, p) = (Measure.pi fun _ : Fin N => Ber(1, 0, p)).map
      (fun x : Fin N → ℕ => ∑ i, (x i : ℝ)) := by
    have h := BernoulliSum.pi_bernoulli_map_sum (N := N) p
    rw [← h, AEMeasurable.map_map_of_aemeasurable hcast.aemeasurable hS]
    congr 1
    funext x
    simp [Nat.cast_sum]
  have hsum := variance_sum_pi (μ := fun _ : Fin N => Ber(1, 0, p))
      (X := fun _ => (Nat.cast : ℕ → ℝ)) (fun _ => memLp_two_natCast_bernoulli p)
  have hsum' : Var[fun x : Fin N → ℕ => ∑ i, (x i : ℝ);
      Measure.pi fun _ : Fin N => Ber(1, 0, p)]
      = ∑ i : Fin N, Var[(Nat.cast : ℕ → ℝ); Ber(1, 0, p)] := by
    convert hsum using 1
    congr 1
    funext x
    simp [Finset.sum_apply]
  have hS' : AEMeasurable (fun x : Fin N → ℕ => ∑ i, (x i : ℝ))
      (Measure.pi fun _ : Fin N => Ber(1, 0, p)) := by
    have hmeas : Measurable (fun x : Fin N → ℕ => ∑ i, x i) := by fun_prop
    convert (hcast.comp hmeas).aemeasurable using 1
    funext x
    simp [Nat.cast_sum]
  calc Var[id; Bin(ℝ, N, p)]
      = Var[id; (Measure.pi fun _ : Fin N => Ber(1, 0, p)).map
          (fun x : Fin N → ℕ => ∑ i, (x i : ℝ))] := by rw [e1]
    _ = Var[fun x : Fin N → ℕ => ∑ i, (x i : ℝ); Measure.pi fun _ : Fin N => Ber(1, 0, p)] :=
        variance_id_map hS'
    _ = ∑ i : Fin N, Var[(Nat.cast : ℕ → ℝ); Ber(1, 0, p)] := hsum'
    _ = (N : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
        rw [Finset.sum_congr rfl (fun i _ => variance_natCast_bernoulli p), Finset.sum_const,
          nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- 二项分布的期望（Mathlib `integral_of_hasLaw_binomial` 的单位元形式），用于对照方差。
    Expectation of the binomial distribution (identity form of Mathlib's
    `integral_of_hasLaw_binomial`), recorded for comparison with the variance. -/
theorem integral_id_binomial (N : ℕ) (p : I) :
    (∫ x : ℝ, x ∂Bin(ℝ, N, p)) = (p : ℝ) * (N : ℝ) :=
  integral_of_hasLaw_binomial HasLaw.id

end DECAYSTAT
