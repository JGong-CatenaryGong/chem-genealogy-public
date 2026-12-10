/-
TH-000160 (VIR) — 齐次势的 Virial 定理：逐条陈述 / clause-by-clause statements.

本模块逐条隔离理论卡的每一款 / Each theorem isolates one clause of the theory card:

1. 齐次性本身的两条推论（零次以外齐次势在原点的值、非零常数平移破坏齐次性）;
2. 标度律 `⟨V⟩_λ = λ^n ⟨V⟩` 与 `⟨T⟩_λ = λ^(-2) ⟨T⟩`;
3. 标度路径上平均能量的导数 `dE/dλ|_{λ=1} = n⟨V⟩ - 2⟨T⟩`;
4. 驻定性 / 变分极小性 ⟹ `2⟨T⟩ = n⟨V⟩`;
5. 库仑情形 `n = -1`: `⟨T⟩ = -E`, `⟨V⟩ = 2E`;
6. 谐振情形 `n = 2`: `⟨T⟩ = ⟨V⟩ = E/2`;
7. 加入非零常数破坏齐次性，故不得直接套用同一关系。
-/
import Definitions

namespace VIR

open scoped BigOperators

open Filter

open scoped Topology

variable {ι : Type*} [Fintype ι]

/-! ### 齐次性的基本推论 / Elementary consequences of homogeneity -/

/-- `2 ^ n ≠ 1`（`n : ℤ` 非零时）。用于把齐次性在标度 `λ = 2` 处的等式化为非平凡约束。
    `2 ^ n ≠ 1` for nonzero `n : ℤ`; this turns the homogeneity identity at
    `λ = 2` into a nontrivial constraint. -/
theorem two_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : (2 : ℝ) ^ n ≠ 1 := fun h =>
  hn ((zpow_eq_one_iff_right₀ (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) ≠ 1)).mp h)

/-- 非零次齐次势在原点取零值：`V(0) = λ^n V(0)` 对 `λ = 2` 强制 `V(0) = 0`。
    A homogeneous potential of nonzero degree vanishes at the origin, because
    `V 0 = 2 ^ n * V 0` and `2 ^ n ≠ 1`. -/
theorem IsHomogeneous.zero {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℤ} {V : E → ℝ}
    (hV : IsHomogeneous n V) (hn : n ≠ 0) : V 0 = 0 := by
  have h := hV 2 (by norm_num) 0
  rw [smul_zero] at h
  have hne : (2 : ℝ) ^ n - 1 ≠ 0 := by
    intro hzero
    exact two_zpow_ne_one hn (by linarith)
  have : ((2 : ℝ) ^ n - 1) * V 0 = 0 := by linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hne
  · exact h'

/-- 给齐次势加上非零常数会破坏同一齐次性（`n ≠ 0` 时）。
    Adding a nonzero constant to a homogeneous potential of degree `n ≠ 0`
    destroys homogeneity of that degree: the shifted potential no longer
    vanishes at the origin. -/
theorem add_const_not_homogeneous {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℤ}
    {V : E → ℝ} (hV : IsHomogeneous n V) (hn : n ≠ 0) (c : ℝ) (hc : c ≠ 0) :
    ¬ IsHomogeneous n (fun x => V x + c) := by
  intro hW
  have h0 := hW.zero hn
  have hV0 := hV.zero hn
  simp only [hV0, zero_add] at h0
  exact hc h0

/-! ### 平均动能的标度律 / Scaling law of the mean kinetic energy -/

/-- 位形放大 `λ` 倍、速率收缩 `λ⁻¹` 倍时，平均动能按 `λ^(-2)` 缩放。
    Dilating the configuration by `λ` and contracting the speeds by `λ⁻¹`
    scales the mean kinetic energy by `λ ^ (-2)`. -/
theorem kineticEnergy_scale {mass : ℝ} (w : ι → ℝ) (speed : ι → ℝ) {lam : ℝ}
    (hlam : 0 < lam) :
    kineticEnergy w mass (scaledSpeed lam speed) = lam ^ (-2 : ℤ) * kineticEnergy w mass speed := by
  have hne : lam ≠ 0 := ne_of_gt hlam
  have hpow : lam ^ (-2 : ℤ) = (lam * lam)⁻¹ := by
    rw [show (-2 : ℤ) = -(2 : ℤ) by norm_num, zpow_neg]
    simp [pow_two]
  unfold kineticEnergy scaledSpeed
  rw [hpow]
  calc ∑ i, w i * (mass * (lam⁻¹ * speed i) ^ 2 / 2)
      = ∑ i, (lam * lam)⁻¹ * (w i * (mass * speed i ^ 2 / 2)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        field_simp
    _ = (lam * lam)⁻¹ * ∑ i, w i * (mass * speed i ^ 2 / 2) :=
        (Finset.mul_sum Finset.univ (fun i => w i * (mass * speed i ^ 2 / 2)) (lam * lam)⁻¹).symm

/-! ### 平均势能的标度律 / Scaling law of the mean potential energy -/

/-- `n` 次齐次势的平均值在标度 `λ > 0` 下按 `λ^n` 缩放。
    The mean of a homogeneous potential of degree `n` scales by `λ ^ n`
    under the dilation `λ > 0`. -/
theorem potentialEnergy_scale {E : Type*} [SMul ℝ E] {n : ℤ} {V : E → ℝ}
    (hV : IsHomogeneous n V) {lam : ℝ} (hlam : 0 < lam) (w : ι → ℝ) (pos : ι → E) :
    potentialEnergy w V (scaledPosition lam pos) = lam ^ n * potentialEnergy w V pos := by
  unfold potentialEnergy scaledPosition
  calc ∑ i, w i * V (lam • pos i)
      = ∑ i, w i * (lam ^ n * V (pos i)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hV lam hlam (pos i)]
    _ = ∑ i, lam ^ n * (w i * V (pos i)) := by
        refine Finset.sum_congr rfl ?_
        intro i _
        ring
    _ = lam ^ n * ∑ i, w i * V (pos i) :=
        (Finset.mul_sum Finset.univ (fun i => w i * V (pos i)) (lam ^ n)).symm

/-- 沿标度路径的总平均能量的显式形式：`E(λ) = λ^(-2) ⟨T⟩ + λ^n ⟨V⟩`。
    The exact form of the mean energy along the scaling path:
    `E(λ) = λ^(-2) ⟨T⟩ + λ^n ⟨V⟩`. -/
theorem totalEnergy_scale {E : Type*} [SMul ℝ E] {n : ℤ} {V : E → ℝ}
    (hV : IsHomogeneous n V) {lam : ℝ} (hlam : 0 < lam) (w : ι → ℝ) (mass : ℝ)
    (speed : ι → ℝ) (pos : ι → E) :
    totalEnergy w mass (scaledSpeed lam speed) V (scaledPosition lam pos) =
      virialProfile n (kineticEnergy w mass speed) (potentialEnergy w V pos) lam := by
  unfold totalEnergy virialProfile
  rw [potentialEnergy_scale hV hlam, kineticEnergy_scale w speed hlam]

/-! ### 标度剖面的导数 / Derivative of the scaling profile -/

/-- 标度剖面在 `λ = 1` 处的导数：`dE/dλ|_{λ=1} = n⟨V⟩ - 2⟨T⟩`。
    The derivative of the scaling profile at `λ = 1`:
    `dE/dλ = n⟨V⟩ - 2⟨T⟩`. -/
theorem hasDerivAt_virialProfile (n : ℤ) (T V : ℝ) :
    HasDerivAt (virialProfile n T V) ((n : ℝ) * V - 2 * T) 1 := by
  have h1 : HasDerivAt (fun lam : ℝ => lam ^ (-2 : ℤ) * T) ((-2 : ℝ) * T) 1 := by
    have h := (hasDerivAt_zpow (-2) (1 : ℝ) (Or.inl one_ne_zero)).mul_const T
    simpa using h
  have h2 : HasDerivAt (fun lam : ℝ => lam ^ n * V) ((n : ℝ) * V) 1 := by
    have h := (hasDerivAt_zpow n (1 : ℝ) (Or.inl one_ne_zero)).mul_const V
    simpa using h
  have h := h1.add h2
  have hval : (-2 : ℝ) * T + (n : ℝ) * V = (n : ℝ) * V - 2 * T := by ring
  rw [hval] at h
  exact h

/-! ### 主恒等式 / The virial identity -/

/-- 标度驻定性 ⟹ Virial 恒等式 `2⟨T⟩ = n⟨V⟩`（抽象形式）。
    Scale stationarity implies the virial identity `2⟨T⟩ = n⟨V⟩`
    in its abstract two-component form. -/
theorem virial_identity_of_stationary {n : ℤ} {T V : ℝ} (hstat : IsStationaryScale n T V) :
    2 * T = (n : ℝ) * V := by
  have huniq := (hasDerivAt_virialProfile n T V).unique hstat
  linarith

/-- 标度路径的变分极小性 ⟹ `2⟨T⟩ = n⟨V⟩`（Fermat 定理）。
    Variational minimality of the scaling path implies `2⟨T⟩ = n⟨V⟩`
    (Fermat's rule). -/
theorem virial_identity_of_scale_min {n : ℤ} {T V : ℝ} (hmin : IsScaleMinimum n T V) :
    2 * T = (n : ℝ) * V := by
  have h0 := hmin.hasDerivAt_eq_zero (hasDerivAt_virialProfile n T V)
  linarith

/-- 模型层面的 Virial 恒等式：齐次势 + 标度驻定性给出 `2⟨T⟩ = n⟨V⟩`。
    Model-level virial identity: a homogeneous potential plus scale stationarity
    gives `2⟨T⟩ = n⟨V⟩`. -/
theorem virial_identity {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℤ} {V : E → ℝ} (hV : IsHomogeneous n V)
    {w : ι → ℝ} {mass : ℝ} {speed : ι → ℝ} {pos : ι → E}
    (hstat : ScaleStationary w mass speed V pos) :
    2 * kineticEnergy w mass speed = (n : ℝ) * potentialEnergy w V pos := by
  have hev : (fun lam => totalEnergy w mass (scaledSpeed lam speed) V (scaledPosition lam pos))
      =ᶠ[𝓝 1]
        (virialProfile n (kineticEnergy w mass speed) (potentialEnergy w V pos)) := by
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam
    exact totalEnergy_scale hV hlam w mass speed pos
  exact virial_identity_of_stationary (hev.hasDerivAt_iff.mp hstat)

/-- 模型层面由变分极小性得到的 Virial 恒等式。
    Model-level virial identity obtained from variational minimality. -/
theorem virial_identity_of_minimal {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℤ} {V : E → ℝ}
    (hV : IsHomogeneous n V) {w : ι → ℝ} {mass : ℝ} {speed : ι → ℝ} {pos : ι → E}
    (hmin : ScaleMinimal w mass speed V pos) :
    2 * kineticEnergy w mass speed = (n : ℝ) * potentialEnergy w V pos := by
  have hev : (fun lam => totalEnergy w mass (scaledSpeed lam speed) V (scaledPosition lam pos))
      =ᶠ[𝓝 1]
        (virialProfile n (kineticEnergy w mass speed) (potentialEnergy w V pos)) := by
    filter_upwards [eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)] with lam hlam
    exact totalEnergy_scale hV hlam w mass speed pos
  exact virial_identity_of_scale_min (hev.isLocalMin_iff.mp hmin)

/-! ### 库仑情形 `n = -1` / Coulomb case `n = -1` -/

/-- 库仑情形 `2⟨T⟩ = -⟨V⟩` 蕴含 `⟨T⟩ = -E` 与 `⟨V⟩ = 2E`（抽象形式）。
    In the Coulomb case `2⟨T⟩ = -⟨V⟩` implies `⟨T⟩ = -E` and `⟨V⟩ = 2E`. -/
theorem coulomb_partition {T V : ℝ} (h : 2 * T = (-1 : ℝ) * V) :
    T = -(T + V) ∧ V = 2 * (T + V) := by
  constructor <;> linarith

/-- 库仑势（`n = -1`）的精确定态：`⟨T⟩ = -E` 且 `⟨V⟩ = 2E`。
    For a Coulomb potential (`n = -1`) in an exact stationary state:
    `⟨T⟩ = -E` and `⟨V⟩ = 2E`. -/
theorem coulomb_energy_partition {E : Type*} [AddCommGroup E] [Module ℝ E] {V : E → ℝ}
    (hV : IsHomogeneous (-1) V) {w : ι → ℝ} {mass : ℝ} {speed : ι → ℝ} {pos : ι → E}
    (hstat : ScaleStationary w mass speed V pos) :
    kineticEnergy w mass speed = -totalEnergy w mass speed V pos ∧
      potentialEnergy w V pos = 2 * totalEnergy w mass speed V pos := by
  have h := virial_identity hV hstat
  rw [show ((-1 : ℤ) : ℝ) = -1 by norm_num] at h
  have hE : totalEnergy w mass speed V pos
      = kineticEnergy w mass speed + potentialEnergy w V pos := rfl
  rw [hE]
  constructor <;> linarith

/-! ### 谐振情形 `n = 2` / Harmonic case `n = 2` -/

/-- 谐振情形 `2⟨T⟩ = 2⟨V⟩` 蕴含 `⟨T⟩ = ⟨V⟩` 与 `⟨T⟩ = E/2`（抽象形式）。
    In the harmonic case `2⟨T⟩ = 2⟨V⟩` implies `⟨T⟩ = ⟨V⟩` and `⟨T⟩ = E/2`. -/
theorem harmonic_partition {T V : ℝ} (h : 2 * T = (2 : ℝ) * V) :
    T = V ∧ T = (T + V) / 2 := by
  constructor <;> linarith

/-- 谐振势（`n = 2`）的精确定态：`⟨T⟩ = ⟨V⟩ = E/2`。
    For a harmonic potential (`n = 2`) in an exact stationary state:
    `⟨T⟩ = ⟨V⟩ = E/2`. -/
theorem harmonic_energy_partition {E : Type*} [AddCommGroup E] [Module ℝ E] {V : E → ℝ}
    (hV : IsHomogeneous 2 V) {w : ι → ℝ} {mass : ℝ} {speed : ι → ℝ} {pos : ι → E}
    (hstat : ScaleStationary w mass speed V pos) :
    kineticEnergy w mass speed = potentialEnergy w V pos ∧
      kineticEnergy w mass speed = totalEnergy w mass speed V pos / 2 := by
  have h := virial_identity hV hstat
  rw [show ((2 : ℤ) : ℝ) = 2 by norm_num] at h
  have hE : totalEnergy w mass speed V pos
      = kineticEnergy w mass speed + potentialEnergy w V pos := rfl
  rw [hE]
  constructor <;> linarith

/-! ### 常数平移对平均值的作用 / Effect of a constant shift on the mean -/

/-- 归一化权重下，给势能加常数 `c` 只把平均值平移 `c`：`⟨V + c⟩ = ⟨V⟩ + c`。
    With normalized weights, shifting the potential by a constant `c` shifts its
    mean by exactly `c`. -/
theorem StateWeights.potentialEnergy_shift {E : Type*} (S : StateWeights ι) (V : E → ℝ)
    (c : ℝ) (pos : ι → E) :
    potentialEnergy S.weight (fun x => V x + c) pos = potentialEnergy S.weight V pos + c := by
  unfold potentialEnergy
  have hsplit : ∑ i, S.weight i * (V (pos i) + c)
      = ∑ i, (S.weight i * V (pos i) + S.weight i * c) :=
    Finset.sum_congr rfl (fun i _ => by ring)
  rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, S.weight_sum, one_mul]

end VIR