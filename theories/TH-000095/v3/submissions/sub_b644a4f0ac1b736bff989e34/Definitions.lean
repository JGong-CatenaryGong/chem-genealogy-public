/-
TH-000095 (G2) — 定义层 / Definitions layer.

单模光子统计与非经典反聚束的形式化定义层：光子数矩、零延迟二阶相干度 $g^{(2)}(0)$、
光子数概率分布（相干/热/Fock 三族显式分布）、经典光强混合及其衰减作用。
The definition layer for single-mode photon statistics and nonclassical antibunching:
photon-number moments, the zero-delay second-order coherence $g^{(2)}(0)$, the
photon-number distributions of the coherent, thermal and Fock families, and the
classical intensity mixture together with its attenuation action.

单位与约定 / Units and conventions:
* 光子数 $n$ 无量纲；$g^{(2)}(0)$ 无量纲；$\bar n=\langle n\rangle$ 无量纲。
  本层不引入量纲类型：全部量都是实数（见 `report.json` 的 `units_conventions`）。
  Photon numbers are dimensionless, $g^{(2)}(0)$ is dimensionless, and
  $\bar n=\langle n\rangle$ is dimensionless; no dimension type is introduced here and all
  quantities are real numbers (see `units_conventions` in `report.json`).
* 概率分布定义在 $\mathbb N$ 上（单模、光子数可数），归一化以 `tsum` 表达。
  Distributions live on $\mathbb N$ (a single mode, countable photon number) and
  normalization is expressed with `tsum`.
-/
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped BigOperators

namespace G2

/-! ### 1. 光子数矩与零延迟二阶相干度 / Photon-number moments and $g^{(2)}(0)$ -/

/-- 单模光子数统计的一、二阶阶乘矩数据：$\langle n\rangle$ 与 $\langle n(n-1)\rangle$，
附带卡片要求的 $\langle n\rangle>0$。
The first two factorial moments of a single-mode photon-number statistics,
$\langle n\rangle$ and $\langle n(n-1)\rangle$, together with the card's side condition
$\langle n\rangle>0$. -/
structure PhotonMoments where
  /-- 平均光子数 $\langle n\rangle$ / mean photon number -/
  mean : ℝ
  /-- 卡片条件 $\langle n\rangle>0$ / the card's condition $\langle n\rangle>0$ -/
  mean_pos : 0 < mean
  /-- 二阶阶乘矩 $\langle n(n-1)\rangle$ / second factorial moment -/
  factorialSecond : ℝ

namespace PhotonMoments

/-- 零延迟二阶相干度
$g^{(2)}(0)=\langle n(n-1)\rangle/\langle n\rangle^{2}$。
The zero-delay second-order coherence
$g^{(2)}(0)=\langle n(n-1)\rangle/\langle n\rangle^{2}$. -/
noncomputable def g2 (M : PhotonMoments) : ℝ := M.factorialSecond / M.mean ^ 2

/-- 阶乘矩非负时 $g^{(2)}(0)$ 非负：卡片中 "理想测量得到 $0\le g^{(2)}(0)$" 的一半。
Nonnegativity of the factorial moment gives a nonnegative $g^{(2)}(0)$: half of the
card's "an ideally measured $0\le g^{(2)}(0)$". -/
theorem g2_nonneg (M : PhotonMoments) (h : 0 ≤ M.factorialSecond) : 0 ≤ M.g2 := by
  unfold g2
  exact div_nonneg h (sq_nonneg _)

/-- $g^{(2)}(0)<1$ 等价于 $\langle n(n-1)\rangle<\langle n\rangle^{2}$（因 $\langle n\rangle>0$）。
$g^{(2)}(0)<1$ is equivalent to $\langle n(n-1)\rangle<\langle n\rangle^{2}$ because
$\langle n\rangle>0$. -/
theorem g2_lt_one_iff (M : PhotonMoments) :
    M.g2 < 1 ↔ M.factorialSecond < M.mean ^ 2 := by
  unfold g2
  have h : (0 : ℝ) < M.mean ^ 2 := pow_pos M.mean_pos 2
  rw [div_lt_one h]

end PhotonMoments

/-! ### 2. 光子数概率分布 / Photon-number probability distributions -/

/-- 单模光子数概率分布：$P(n)\ge 0$ 且 $\sum_n P(n)=1$。
A single-mode photon-number probability distribution: $P(n)\ge 0$ and
$\sum_n P(n)=1$. -/
structure PhotonNumberDistribution where
  /-- 光子数概率 $P(n)$ / photon-number probability -/
  prob : ℕ → ℝ
  /-- 非负性 / nonnegativity -/
  prob_nonneg : ∀ n, 0 ≤ prob n
  /-- 归一化 / normalization -/
  prob_sum : ∑' n, prob n = 1

namespace PhotonNumberDistribution

/-- 平均光子数 $\langle n\rangle=\sum_n n\,P(n)$。
The mean photon number $\langle n\rangle=\sum_n n\,P(n)$. -/
noncomputable def mean (P : PhotonNumberDistribution) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * P.prob n

/-- 二阶阶乘矩 $\langle n(n-1)\rangle=\sum_n n(n-1)P(n)$。
The second factorial moment $\langle n(n-1)\rangle=\sum_n n(n-1)P(n)$. -/
noncomputable def factorialSecond (P : PhotonNumberDistribution) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * ((n : ℝ) - 1) * P.prob n

/-- 把分布接到矩数据上（需要 $\langle n\rangle>0$）。
Attach a distribution to the moment data (requires $\langle n\rangle>0$). -/
noncomputable def toMoments (P : PhotonNumberDistribution) (h : 0 < P.mean) : PhotonMoments :=
  ⟨P.mean, h, P.factorialSecond⟩

/-- 分布的零延迟二阶相干度 / the distribution's zero-delay second-order coherence -/
noncomputable def g2 (P : PhotonNumberDistribution) (h : 0 < P.mean) : ℝ :=
  (P.toMoments h).g2

/-- 展开式：$g^{(2)}(0)=\langle n(n-1)\rangle/\langle n\rangle^{2}$（定义展开，供接口使用）。
Unfolding lemma used by the interface. -/
theorem g2_eq (P : PhotonNumberDistribution) (h : 0 < P.mean) :
    P.g2 h = P.factorialSecond / P.mean ^ 2 := rfl

end PhotonNumberDistribution

/-! ### 3. 相干态：Poisson 分布 / Coherent state: Poisson distribution -/

/-- 相干态的光子数分布 $P(n)=e^{-\bar n}\bar n^{n}/n!$（$\bar n$ 记作 `x`）。
The coherent state's photon-number distribution
$P(n)=e^{-\bar n}\bar n^{n}/n!$ (with $\bar n$ written `x`). -/
noncomputable def coherentProb (x : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-x) * x ^ n / (n.factorial : ℝ)

/-- $\bar n\ge 0$ 时 Poisson 概率非负 / Poisson probabilities are nonnegative for $\bar n\ge0$. -/
theorem coherentProb_nonneg (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ coherentProb x n := by
  unfold coherentProb
  have h1 : (0 : ℝ) < Real.exp (-x) := Real.exp_pos _
  have h2 : (0 : ℝ) ≤ x ^ n := pow_nonneg hx n
  have h3 : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  positivity

/-- 指数级数：$\sum_n x^{n}/n!=e^{x}$。/ the exponential series. -/
theorem tsum_exp_series (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n.factorial : ℝ)) = Real.exp x := by
  have h : Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) x
  exact h.symm

/-- Poisson 分布归一化：$\sum_n e^{-\bar n}\bar n^{n}/n!=1$。
Normalization of the Poisson distribution. -/
theorem coherentProb_sum (x : ℝ) : (∑' n : ℕ, coherentProb x n) = 1 := by
  calc (∑' n : ℕ, coherentProb x n)
      = ∑' n : ℕ, Real.exp (-x) * (x ^ n / (n.factorial : ℝ)) := by
        refine tsum_congr (fun n => ?_)
        unfold coherentProb
        ring
    _ = Real.exp (-x) * ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := tsum_mul_left
    _ = Real.exp (-x) * Real.exp x := by rw [tsum_exp_series]
    _ = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- 相干态（平均光子数 $\bar n=$ `x`，需 `x > 0`）。
The coherent state with mean photon number `x` (requiring `x > 0`). -/
noncomputable def coherentState (x : ℝ) (hx : 0 < x) : PhotonNumberDistribution where
  prob := coherentProb x
  prob_nonneg := coherentProb_nonneg x hx.le
  prob_sum := coherentProb_sum x

/-! ### 4. 热态：Bose–Einstein（几何）分布 / Thermal state: Bose–Einstein distribution -/

/-- 单模热态的光子数分布 $P(n)=\bar n^{n}/(1+\bar n)^{n+1}$。
The single-mode thermal photon-number distribution
$P(n)=\bar n^{n}/(1+\bar n)^{n+1}$. -/
noncomputable def thermalProb (x : ℝ) (n : ℕ) : ℝ := x ^ n / (1 + x) ^ (n + 1)

/-- 热分布的几何比 $q=\bar n/(1+\bar n)$。/ the geometric ratio of the thermal distribution. -/
noncomputable def thermalQ (x : ℝ) : ℝ := x / (1 + x)

/-- $\bar n>0$ 时 $q\in(-1,1)$，故几何级数收敛。/ $q\in(-1,1)$ for $\bar n>0$. -/
theorem thermalQ_abs_lt_one (x : ℝ) (hx : 0 < x) : ‖thermalQ x‖ < 1 := by
  unfold thermalQ
  rw [Real.norm_eq_abs, abs_lt]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_one (by positivity)]
    linarith

/-- $1-q=(1+\bar n)^{-1}$，用于把几何级数的和化回 $\bar n$。
$1-q=(1+\bar n)^{-1}$, used to convert geometric sums back to $\bar n$. -/
theorem one_sub_thermalQ (x : ℝ) (hx : 0 < x) : 1 - thermalQ x = (1 + x)⁻¹ := by
  unfold thermalQ
  have h : (1 + x) ≠ 0 := by positivity
  field_simp
  ring

/-- 热分布的几何形式 $P(n)=(1+\bar n)^{-1}q^{n}$。
The geometric form of the thermal distribution. -/
theorem thermalProb_eq (x : ℝ) (n : ℕ) :
    thermalProb x n = (1 + x)⁻¹ * thermalQ x ^ n := by
  unfold thermalProb thermalQ
  rw [div_pow]
  field_simp
  ring

/-- $\bar n\ge 0$ 时热分布概率非负 / thermal probabilities are nonnegative. -/
theorem thermalProb_nonneg (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ thermalProb x n := by
  unfold thermalProb
  have h1 : (0 : ℝ) ≤ x ^ n := pow_nonneg hx n
  have h2 : (0 : ℝ) < (1 + x) ^ (n + 1) := by positivity
  positivity

/-- 热分布归一化：$\sum_n \bar n^{n}/(1+\bar n)^{n+1}=1$。
Normalization of the thermal distribution. -/
theorem thermalProb_sum (x : ℝ) (hx : 0 < x) : (∑' n : ℕ, thermalProb x n) = 1 := by
  have hq : ‖thermalQ x‖ < 1 := thermalQ_abs_lt_one x hx
  calc (∑' n : ℕ, thermalProb x n)
      = ∑' n : ℕ, (1 + x)⁻¹ * thermalQ x ^ n :=
        tsum_congr (fun n => thermalProb_eq x n)
    _ = (1 + x)⁻¹ * ∑' n : ℕ, thermalQ x ^ n := tsum_mul_left
    _ = (1 + x)⁻¹ * (1 - thermalQ x)⁻¹ := by rw [tsum_geometric_of_norm_lt_one hq]
    _ = 1 := by
        rw [one_sub_thermalQ x hx]
        field_simp

/-- 单模热态（平均光子数 $\bar n=$ `x`，需 `x > 0`）。
The single-mode thermal state with mean photon number `x` (requiring `x > 0`). -/
noncomputable def thermalState (x : ℝ) (hx : 0 < x) : PhotonNumberDistribution where
  prob := thermalProb x
  prob_nonneg := thermalProb_nonneg x hx.le
  prob_sum := thermalProb_sum x hx

/-! ### 5. Fock（光子数）态 / Fock (photon-number) states -/

/-- Fock 态的光子数分布 $P(n)=\delta_{n,k}$。/ the Fock state's distribution. -/
noncomputable def fockProb (k : ℕ) (n : ℕ) : ℝ := if n = k then 1 else 0

/-- Fock 分布非负 / Fock probabilities are nonnegative. -/
theorem fockProb_nonneg (k n : ℕ) : 0 ≤ fockProb k n := by
  unfold fockProb
  split <;> norm_num

/-- Fock 分布归一化 / normalization of the Fock distribution. -/
theorem fockProb_sum (k : ℕ) : (∑' n : ℕ, fockProb k n) = 1 := by
  rw [tsum_eq_single k]
  · simp [fockProb]
  · intro n hn
    simp [fockProb, hn]

/-- 含 $k$ 个光子的 Fock 态 / the Fock state with $k$ photons. -/
noncomputable def fockState (k : ℕ) : PhotonNumberDistribution where
  prob := fockProb k
  prob_nonneg := fockProb_nonneg k
  prob_sum := fockProb_sum k

/-! ### 6. 经典光强混合 / Classical intensity mixtures -/

/-- 经典统计混合：有限个非负光强分量 $I_i$ 配非负归一化权重 $w_i$（普通经典相干场混合的
离散化模型）。A classical statistical mixture: finitely many nonnegative intensity
components $I_i$ with nonnegative normalized weights $w_i$ (a discrete model of an ordinary
classical mixture of coherent fields). -/
structure ClassicalMixture (ι : Type*) [Fintype ι] where
  /-- 权重 $w_i$ / weights -/
  weight : ι → ℝ
  /-- 光强 $I_i$ / intensities -/
  intensity : ι → ℝ
  /-- 权重非负 / nonnegative weights -/
  weight_nonneg : ∀ i, 0 ≤ weight i
  /-- 权重归一 / normalized weights -/
  weight_sum : ∑ i, weight i = 1
  /-- 光强非负（经典光强的核心假设）/ nonnegative intensities -/
  intensity_nonneg : ∀ i, 0 ≤ intensity i

namespace ClassicalMixture

variable {ι : Type*} [Fintype ι]

/-- 经典平均光强 $\langle I\rangle=\sum_i w_iI_i$。
The classical mean intensity. -/
noncomputable def mean (C : ClassicalMixture ι) : ℝ :=
  ∑ i, C.weight i * C.intensity i

/-- 经典二阶光强矩 $\langle I^{2}\rangle=\sum_i w_iI_i^{2}$。
The classical second intensity moment. -/
noncomputable def secondMoment (C : ClassicalMixture ι) : ℝ :=
  ∑ i, C.weight i * C.intensity i ^ 2

/-- 经典相干模型中的零延迟二阶相干度 $g^{(2)}(0)=\langle I^{2}\rangle/\langle I\rangle^{2}$。
The zero-delay second-order coherence in the classical coherence model,
$g^{(2)}(0)=\langle I^{2}\rangle/\langle I\rangle^{2}$. -/
noncomputable def g2 (C : ClassicalMixture ι) : ℝ :=
  C.secondMoment / C.mean ^ 2

/-- 展开式（定义展开，供接口使用）。Unfolding lemma used by the interface. -/
theorem g2_eq (C : ClassicalMixture ι) : C.g2 = C.secondMoment / C.mean ^ 2 := rfl

/-- 平均光强非负 / the mean intensity is nonnegative. -/
theorem mean_nonneg (C : ClassicalMixture ι) : 0 ≤ C.mean :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (C.weight_nonneg i) (C.intensity_nonneg i))

/-- 二阶光强矩非负 / the second intensity moment is nonnegative. -/
theorem secondMoment_nonneg (C : ClassicalMixture ι) : 0 ≤ C.secondMoment :=
  Finset.sum_nonneg (fun i _ => mul_nonneg (C.weight_nonneg i) (sq_nonneg _))

/-- 探测损耗（透射率 $\eta$）作用：$I_i\mapsto\eta I_i$，权重不变。
Detector loss (transmissivity $\eta$): $I_i\mapsto\eta I_i$ with unchanged weights. -/
noncomputable def attenuate (C : ClassicalMixture ι) (η : ℝ) (hη : 0 ≤ η) :
    ClassicalMixture ι where
  weight := C.weight
  intensity := fun i => η * C.intensity i
  weight_nonneg := C.weight_nonneg
  weight_sum := C.weight_sum
  intensity_nonneg := fun i => mul_nonneg hη (C.intensity_nonneg i)

end ClassicalMixture

end G2

