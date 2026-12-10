/-
TH-000095 (G2) — 逐条陈述 / Clause-by-clause statements.

本模块把理论卡的每一款隔离成一个定理，并把矩计算所需的级数引理就地给出。
Each theorem below isolates one clause of the theory card; the series lemmas needed for
the moment computations are proved here as well.

1. 相干态 $P(n)=e^{-\bar n}\bar n^{n}/n!$，$\langle n\rangle=\bar n$，$\langle n(n-1)\rangle=\bar n^{2}$，
   故 $g^{(2)}(0)=1$；
2. 热态 $P(n)=\bar n^{n}/(1+\bar n)^{n+1}$，$\langle n\rangle=\bar n$，$\langle n(n-1)\rangle=2\bar n^{2}$，
   故 $g^{(2)}(0)=2$；
3. Fock 态 $g^{(2)}(0)=1-1/n$，$n=1$ 时为零；
4. 经典非负光强混合满足 $\langle I^{2}\rangle\ge\langle I\rangle^{2}$，故 $g^{(2)}(0)\ge1$
   （Cauchy–Schwarz）；
5. 探测损耗 $I_i\mapsto\eta I_i$ 不改变经典 $g^{(2)}(0)$；
6. 因此 $0\le g^{(2)}(0)<1$ 排除任何经典混合实现。
-/
import Definitions

open scoped BigOperators

namespace G2

/-! ### 0. Poisson 级数的阶乘矩引理 / Factorial-moment series lemmas for the Poisson law -/

/-- 单项恒等式：$(n+1)x^{n+1}/(n+1)!=x\cdot x^{n}/n!$。
Pointwise identity behind the first moment of the Poisson law. -/
theorem succ_mul_pow_succ_div_factorial (x : ℝ) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))
      = x * (x ^ n / (n.factorial : ℝ)) := by
  rw [Nat.factorial_succ, pow_succ]
  push_cast
  have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp

/-- 单项恒等式：$(n+2)(n+1)x^{n+2}/(n+2)!=x^{2}\cdot x^{n}/n!$。
Pointwise identity behind the second factorial moment of the Poisson law. -/
theorem two_mul_one_mul_pow_div_factorial (x : ℝ) (n : ℕ) :
    ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) *
        (x ^ (n + 2) / ((n + 2).factorial : ℝ))
      = x ^ 2 * (x ^ n / (n.factorial : ℝ)) := by
  rw [Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
  push_cast
  have hfac : ((n.factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have h2 : ((n : ℝ) + 1 + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- 一阶矩级数可和 / summability of the first-moment series. -/
theorem summable_poisson_mean (x : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) * (x ^ n / (n.factorial : ℝ))) := by
  have hbase : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial x
  have hshift : Summable (fun n : ℕ => x * (x ^ n / (n.factorial : ℝ))) := hbase.mul_left x
  have hfun : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      = fun n : ℕ => x * (x ^ n / (n.factorial : ℝ)) := by
    funext n
    exact succ_mul_pow_succ_div_factorial x n
  have htail : Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) * (x ^ (n + 1) / ((n + 1).factorial : ℝ))) := by
    rw [hfun]
    exact hshift
  exact (summable_nat_add_iff 1).1 htail

/-- 一阶矩级数：$\sum_n n\,x^{n}/n!=x\,e^{x}$。
The first-moment series of the Poisson law. -/
theorem tsum_poisson_mean (x : ℝ) :
    (∑' n : ℕ, (n : ℝ) * (x ^ n / (n.factorial : ℝ))) = x * Real.exp x := by
  have hsum := summable_poisson_mean x
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hfun : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * (x ^ (n + 1) / ((n + 1).factorial : ℝ)))
      = fun n : ℕ => x * (x ^ n / (n.factorial : ℝ)) := by
    funext n
    exact succ_mul_pow_succ_div_factorial x n
  rw [hfun, tsum_mul_left, tsum_exp_series]

/-- 二阶阶乘矩级数可和 / summability of the second factorial-moment series. -/
theorem summable_poisson_factorialSecond (x : ℝ) :
    Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) - 1) * (x ^ n / (n.factorial : ℝ))) := by
  have hbase : Summable (fun n : ℕ => x ^ n / (n.factorial : ℝ)) :=
    Real.summable_pow_div_factorial x
  have hshift : Summable (fun n : ℕ => x ^ 2 * (x ^ n / (n.factorial : ℝ))) :=
    hbase.mul_left (x ^ 2)
  have hfun : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) *
      (x ^ (n + 2) / ((n + 2).factorial : ℝ)))
      = fun n : ℕ => x ^ 2 * (x ^ n / (n.factorial : ℝ)) := by
    funext n
    exact two_mul_one_mul_pow_div_factorial x n
  have htail : Summable (fun n : ℕ => ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1) *
      (x ^ (n + 2) / ((n + 2).factorial : ℝ))) := by
    rw [hfun]
    exact hshift
  exact (summable_nat_add_iff 2).1 htail

/-- 二阶阶乘矩级数：$\sum_n n(n-1)x^{n}/n!=x^{2}e^{x}$。
The second factorial-moment series of the Poisson law. -/
theorem tsum_poisson_factorialSecond (x : ℝ) :
    (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * (x ^ n / (n.factorial : ℝ)))
      = x ^ 2 * Real.exp x := by
  have hsum := summable_poisson_factorialSecond x
  have hsum1 : Summable (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) - 1) *
        (x ^ (n + 1) / ((n + 1).factorial : ℝ))) :=
    (summable_nat_add_iff 1).2 hsum
  rw [hsum.tsum_eq_zero_add]
  rw [hsum1.tsum_eq_zero_add]
  simp only [Nat.cast_zero, Nat.cast_one, sub_self, mul_zero, zero_mul, zero_add]
  have hfun : (fun n : ℕ => ((n + 1 + 1 : ℕ) : ℝ) * (((n + 1 + 1 : ℕ) : ℝ) - 1) *
      (x ^ (n + 1 + 1) / ((n + 1 + 1).factorial : ℝ)))
      = fun n : ℕ => x ^ 2 * (x ^ n / (n.factorial : ℝ)) := by
    funext n
    exact two_mul_one_mul_pow_div_factorial x n
  rw [hfun, tsum_mul_left, tsum_exp_series]

/-! ### 1. 相干态 / The coherent state -/

/-- 卡片：相干态 $\langle n\rangle=\bar n$。
The coherent state has mean photon number $\bar n$. -/
theorem coherent_mean (x : ℝ) (hx : 0 < x) : (coherentState x hx).mean = x := by
  unfold PhotonNumberDistribution.mean coherentState coherentProb
  calc (∑' n : ℕ, (n : ℝ) * (Real.exp (-x) * x ^ n / (n.factorial : ℝ)))
      = ∑' n : ℕ, Real.exp (-x) * ((n : ℝ) * (x ^ n / (n.factorial : ℝ))) := by
        refine tsum_congr (fun n => ?_)
        ring
    _ = Real.exp (-x) * ∑' n : ℕ, (n : ℝ) * (x ^ n / (n.factorial : ℝ)) := tsum_mul_left
    _ = Real.exp (-x) * (x * Real.exp x) := by rw [tsum_poisson_mean]
    _ = x := by
        have hexp : Real.exp (-x) * Real.exp x = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc Real.exp (-x) * (x * Real.exp x) = x * (Real.exp (-x) * Real.exp x) := by ring
          _ = x := by rw [hexp]; ring

/-- 卡片：相干态 $\langle n(n-1)\rangle=\bar n^{2}$。
The coherent state has second factorial moment $\bar n^{2}$. -/
theorem coherent_factorialSecond (x : ℝ) (hx : 0 < x) :
    (coherentState x hx).factorialSecond = x ^ 2 := by
  unfold PhotonNumberDistribution.factorialSecond coherentState coherentProb
  calc (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * (Real.exp (-x) * x ^ n / (n.factorial : ℝ)))
      = ∑' n : ℕ, Real.exp (-x) * ((n : ℝ) * ((n : ℝ) - 1) * (x ^ n / (n.factorial : ℝ))) := by
        refine tsum_congr (fun n => ?_)
        ring
    _ = Real.exp (-x) * ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * (x ^ n / (n.factorial : ℝ)) :=
        tsum_mul_left
    _ = Real.exp (-x) * (x ^ 2 * Real.exp x) := by rw [tsum_poisson_factorialSecond]
    _ = x ^ 2 := by
        have hexp : Real.exp (-x) * Real.exp x = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc Real.exp (-x) * (x ^ 2 * Real.exp x) = x ^ 2 * (Real.exp (-x) * Real.exp x) := by ring
          _ = x ^ 2 := by rw [hexp]; ring

/-- 相干态的平均光子数为正 / positivity of the coherent mean. -/
theorem coherent_mean_pos (x : ℝ) (hx : 0 < x) : 0 < (coherentState x hx).mean := by
  rw [coherent_mean x hx]
  exact hx

/-- 卡片：相干态 $g^{(2)}(0)=1$。/ the coherent state has $g^{(2)}(0)=1$. -/
theorem coherent_g2 (x : ℝ) (hx : 0 < x) :
    (coherentState x hx).g2 (coherent_mean_pos x hx) = 1 := by
  rw [PhotonNumberDistribution.g2_eq, coherent_factorialSecond x hx, coherent_mean x hx]
  have hx0 : x ≠ 0 := ne_of_gt hx
  field_simp

/-! ### 2. 热态 / The thermal state -/

/-- 卡片：热态 $\langle n\rangle=\bar n$。/ the thermal state has mean photon number $\bar n$. -/
theorem thermal_mean (x : ℝ) (hx : 0 < x) : (thermalState x hx).mean = x := by
  have hq : ‖thermalQ x‖ < 1 := thermalQ_abs_lt_one x hx
  unfold PhotonNumberDistribution.mean thermalState
  calc (∑' n : ℕ, (n : ℝ) * thermalProb x n)
      = ∑' n : ℕ, (1 + x)⁻¹ * ((n : ℝ) * thermalQ x ^ n) := by
        refine tsum_congr (fun n => ?_)
        rw [thermalProb_eq x n]
        ring
    _ = (1 + x)⁻¹ * ∑' n : ℕ, (n : ℝ) * thermalQ x ^ n := tsum_mul_left
    _ = (1 + x)⁻¹ * (thermalQ x / (1 - thermalQ x) ^ 2) := by
        rw [tsum_coe_mul_geometric_of_norm_lt_one hq]
    _ = x := by
        rw [one_sub_thermalQ x hx]
        unfold thermalQ
        field_simp

/-- 卡片：热态 $\langle n(n-1)\rangle=2\bar n^{2}$。
The thermal state has second factorial moment $2\bar n^{2}$. -/
theorem thermal_factorialSecond (x : ℝ) (hx : 0 < x) :
    (thermalState x hx).factorialSecond = 2 * x ^ 2 := by
  have hq : ‖thermalQ x‖ < 1 := thermalQ_abs_lt_one x hx
  have hsq : Summable (fun n : ℕ => (n : ℝ) ^ 2 * thermalQ x ^ n) :=
    (hasSum_sq_mul_geometric_of_norm_lt_one hq).summable
  have hlin : Summable (fun n : ℕ => (n : ℝ) * thermalQ x ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hq).summable
  unfold PhotonNumberDistribution.factorialSecond thermalState
  calc (∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * thermalProb x n)
      = ∑' n : ℕ, (1 + x)⁻¹ *
          (((n : ℝ) ^ 2 * thermalQ x ^ n) - ((n : ℝ) * thermalQ x ^ n)) := by
        refine tsum_congr (fun n => ?_)
        rw [thermalProb_eq x n]
        ring
    _ = (1 + x)⁻¹ * ∑' n : ℕ,
          (((n : ℝ) ^ 2 * thermalQ x ^ n) - ((n : ℝ) * thermalQ x ^ n)) := tsum_mul_left
    _ = (1 + x)⁻¹ * ((∑' n : ℕ, (n : ℝ) ^ 2 * thermalQ x ^ n) -
          ∑' n : ℕ, (n : ℝ) * thermalQ x ^ n) := by
        rw [← (hsq.hasSum.sub hlin.hasSum).tsum_eq]
    _ = (1 + x)⁻¹ * ((thermalQ x * (1 + thermalQ x) / (1 - thermalQ x) ^ 3) -
          (thermalQ x / (1 - thermalQ x) ^ 2)) := by
        rw [tsum_sq_mul_geometric_of_norm_lt_one hq,
          tsum_coe_mul_geometric_of_norm_lt_one hq]
    _ = 2 * x ^ 2 := by
        rw [one_sub_thermalQ x hx]
        unfold thermalQ
        field_simp
        ring

/-- 热态的平均光子数为正 / positivity of the thermal mean. -/
theorem thermal_mean_pos (x : ℝ) (hx : 0 < x) : 0 < (thermalState x hx).mean := by
  rw [thermal_mean x hx]
  exact hx

/-- 卡片：热态 $g^{(2)}(0)=2$。/ the thermal state has $g^{(2)}(0)=2$. -/
theorem thermal_g2 (x : ℝ) (hx : 0 < x) :
    (thermalState x hx).g2 (thermal_mean_pos x hx) = 2 := by
  rw [PhotonNumberDistribution.g2_eq, thermal_factorialSecond x hx, thermal_mean x hx]
  have hx0 : x ≠ 0 := ne_of_gt hx
  field_simp

/-! ### 3. Fock 态 / Fock states -/

/-- Fock 态的光子数均值 / mean photon number of the Fock state. -/
theorem fock_mean (k : ℕ) : (fockState k).mean = (k : ℝ) := by
  unfold PhotonNumberDistribution.mean fockState
  rw [tsum_eq_single k]
  · simp [fockProb]
  · intro n hn
    simp [fockProb, hn]

/-- Fock 态的二阶阶乘矩 / second factorial moment of the Fock state. -/
theorem fock_factorialSecond (k : ℕ) :
    (fockState k).factorialSecond = (k : ℝ) * ((k : ℝ) - 1) := by
  unfold PhotonNumberDistribution.factorialSecond fockState
  rw [tsum_eq_single k]
  · simp [fockProb]
  · intro n hn
    simp [fockProb, hn]

/-- $k\ge1$ 时 Fock 态平均光子数为正 / positivity for $k\ge1$. -/
theorem fock_mean_pos (k : ℕ) (hk : 1 ≤ k) : 0 < (fockState k).mean := by
  rw [fock_mean k]
  have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  exact this

/-- 卡片：整数 $n\ge1$ 的 Fock 态满足 $g^{(2)}(0)=1-1/n$。
A Fock state with integer $n\ge1$ has $g^{(2)}(0)=1-1/n$. -/
theorem fock_g2 (k : ℕ) (hk : 1 ≤ k) :
    (fockState k).g2 (fock_mean_pos k hk) = 1 - 1 / (k : ℝ) := by
  rw [PhotonNumberDistribution.g2_eq, fock_factorialSecond k, fock_mean k]
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    exact ne_of_gt this
  field_simp

/-- 卡片：$n=1$ 的单光子 Fock 态给出 $g^{(2)}(0)=0$。
The one-photon Fock state gives $g^{(2)}(0)=0$. -/
theorem fock_g2_one : (fockState 1).g2 (fock_mean_pos 1 le_rfl) = 0 := by
  have h := fock_g2 1 le_rfl
  simpa using h

/-- 卡片：$0\le g^{(2)}(0)$ 对 Fock 态成立 / nonnegativity for Fock states. -/
theorem fock_g2_nonneg (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ (fockState k).g2 (fock_mean_pos k hk) := by
  rw [fock_g2 k hk]
  have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have : 1 / (k : ℝ) ≤ 1 := by
    rw [div_le_one hk0]
    exact_mod_cast hk
  linarith

/-- 卡片：$k\ge2$ 的 Fock 态严格反聚束 $g^{(2)}(0)<1$。
A Fock state with $k\ge2$ is strictly antibunched. -/
theorem fock_g2_lt_one (k : ℕ) (hk : 2 ≤ k) :
    (fockState k).g2 (fock_mean_pos k (le_trans (by norm_num) hk)) < 1 := by
  rw [fock_g2 k (le_trans (by norm_num) hk)]
  have hk1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have : 0 < 1 / (k : ℝ) := by positivity
  linarith

/-! ### 4. 经典混合的 Cauchy–Schwarz 下界 / The classical Cauchy–Schwarz bound -/

/-- 卡片：任意非负光强混合满足 $\langle I^{2}\rangle\ge\langle I\rangle^{2}$
（Cauchy–Schwarz，等价于方差非负）。
For any mixture with nonnegative intensities, $\langle I^{2}\rangle\ge\langle I\rangle^{2}$
(Cauchy–Schwarz, equivalently nonnegative variance). -/
theorem classical_cauchy_schwarz {ι : Type*} [Fintype ι] (C : ClassicalMixture ι) :
    C.mean ^ 2 ≤ C.secondMoment := by
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
    (r := fun i => C.weight i * C.intensity i)
    (f := C.weight) (g := fun i => C.weight i * C.intensity i ^ 2)
    (fun i _ => C.weight_nonneg i)
    (fun i _ => mul_nonneg (C.weight_nonneg i) (sq_nonneg _))
    (fun i _ => le_of_eq (by ring))
  simpa [ClassicalMixture.mean, ClassicalMixture.secondMoment, C.weight_sum] using h

/-- 卡片：经典相干模型中 $g^{(2)}(0)\ge1$。
In the classical coherence model $g^{(2)}(0)\ge1$. -/
theorem classical_g2_ge_one {ι : Type*} [Fintype ι] (C : ClassicalMixture ι)
    (hmean : 0 < C.mean) : 1 ≤ C.g2 := by
  have hcs : C.mean ^ 2 ≤ C.secondMoment := classical_cauchy_schwarz C
  have hpos : (0 : ℝ) < C.mean ^ 2 := pow_pos hmean 2
  have hone : (1 : ℝ) = C.mean ^ 2 / C.mean ^ 2 := by
    field_simp
  rw [hone, ClassicalMixture.g2]
  exact div_le_div_of_nonneg_right hcs hpos.le

/-- 经典 $g^{(2)}(0)$ 非负 / the classical $g^{(2)}(0)$ is nonnegative. -/
theorem classical_g2_nonneg {ι : Type*} [Fintype ι] (C : ClassicalMixture ι) :
    0 ≤ C.g2 := by
  unfold ClassicalMixture.g2
  exact div_nonneg (ClassicalMixture.secondMoment_nonneg C) (sq_nonneg _)

/-! ### 5. 探测损耗 / Detector loss -/

/-- 衰减后的平均光强 $\langle I\rangle\mapsto\eta\langle I\rangle$。
Attenuation scales the mean intensity by $\eta$. -/
theorem classical_mean_attenuate {ι : Type*} [Fintype ι] (C : ClassicalMixture ι)
    (η : ℝ) (hη : 0 ≤ η) : (C.attenuate η hη).mean = η * C.mean := by
  unfold ClassicalMixture.mean ClassicalMixture.attenuate
  simp only
  have hterm : ∀ i, C.weight i * (η * C.intensity i) = η * (C.weight i * C.intensity i) :=
    fun i => by ring
  simp only [hterm]
  rw [Finset.mul_sum]

/-- 衰减后的二阶光强矩 $\langle I^{2}\rangle\mapsto\eta^{2}\langle I^{2}\rangle$。
Attenuation scales the second intensity moment by $\eta^{2}$. -/
theorem classical_secondMoment_attenuate {ι : Type*} [Fintype ι] (C : ClassicalMixture ι)
    (η : ℝ) (hη : 0 ≤ η) : (C.attenuate η hη).secondMoment = η ^ 2 * C.secondMoment := by
  unfold ClassicalMixture.secondMoment ClassicalMixture.attenuate
  simp only
  have hterm : ∀ i, C.weight i * (η * C.intensity i) ^ 2 = η ^ 2 * (C.weight i * C.intensity i ^ 2) :=
    fun i => by ring
  simp only [hterm]
  rw [Finset.mul_sum]

/-- 卡片：仅有探测损耗不改变经典 $g^{(2)}(0)$（$\eta>0$）。
Detector loss alone leaves the classical $g^{(2)}(0)$ invariant ($\eta>0$). -/
theorem classical_g2_attenuate {ι : Type*} [Fintype ι] (C : ClassicalMixture ι)
    (η : ℝ) (hη : 0 < η) (hmean : 0 < C.mean) :
    (C.attenuate η hη.le).g2 = C.g2 := by
  unfold ClassicalMixture.g2
  rw [classical_mean_attenuate C η hη.le, classical_secondMoment_attenuate C η hη.le]
  have hη0 : η ≠ 0 := ne_of_gt hη
  have hM0 : C.mean ≠ 0 := ne_of_gt hmean
  field_simp

/-- 卡片：损耗后的经典场仍满足 $g^{(2)}(0)\ge1$。
An attenuated classical field still satisfies $g^{(2)}(0)\ge1$. -/
theorem classical_g2_attenuate_ge_one {ι : Type*} [Fintype ι] (C : ClassicalMixture ι)
    (η : ℝ) (hη : 0 < η) (hmean : 0 < C.mean) :
    1 ≤ (C.attenuate η hη.le).g2 := by
  rw [classical_g2_attenuate C η hη hmean]
  exact classical_g2_ge_one C hmean

/-! ### 6. 非经典性判据 / The nonclassicality criterion -/

/-- 卡片：若 $g^{(2)}(0)<1$，则不存在能复现同一、二阶矩的经典光强混合。
If $g^{(2)}(0)<1$, no classical intensity mixture reproduces the same first and second
moments. -/
theorem g2_lt_one_excludes_classical {ι : Type*} [Fintype ι] (M : PhotonMoments)
    (hlt : M.g2 < 1) (C : ClassicalMixture ι) (hm : C.mean = M.mean)
    (hs : C.secondMoment = M.factorialSecond) : False := by
  have hmean : 0 < C.mean := by rw [hm]; exact M.mean_pos
  have hge : 1 ≤ C.g2 := classical_g2_ge_one C hmean
  have heq : C.g2 = M.g2 := by
    unfold ClassicalMixture.g2 PhotonMoments.g2
    rw [hm, hs]
  linarith

/-- 分布版本的非经典性判据 / distribution-level form of the criterion. -/
theorem antibunching_nonclassical {ι : Type*} [Fintype ι] (P : PhotonNumberDistribution)
    (h : 0 < P.mean) (hlt : P.g2 h < 1) (C : ClassicalMixture ι)
    (hm : C.mean = P.mean) (hs : C.secondMoment = P.factorialSecond) : False :=
  g2_lt_one_excludes_classical (P.toMoments h) hlt C hm hs

end G2

