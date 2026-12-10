/-
  Theory TH-000069 — Coupled-Cluster Intermediate Normalization
  Core proof module.

  Contains the derivations behind the public results of `Statements.lean`:

  * excitation operators: `CCNORM.rankOneExcitation_apply`,
    `CCNORM.IsExcitationOperator.inner_pow_ref_eq_zero`,
    `CCNORM.isExcitationOperator_rankOne`,
    `CCNORM.IsExcitationOperator.sum`;
  * the exponential series: `CCNORM.hasSum_exp_apply`,
    `CCNORM.inner_exp_ref_eq_one`,
    `CCNORM.exp_eq_one_add_of_sq_eq_zero`;
  * intermediate normalization: `CCNORM.ClusterSystem.referenceOverlap_eq_one`,
    `CCNORM.referenceOverlap_excitationSum_eq_one`,
    `CCNORM.ClusterSystem.ofExcitationOperator`,
    `CCNORM.ClusterSystem.ofExcitationSum`;
  * full normalization: `CCNORM.ClusterSystem.selfOverlap_eq_one_add`,
    `CCNORM.norm_sq_ccWavefunction`, `CCNORM.norm_sq_ccWavefunction_eq_one_iff`,
    `CCNORM.selfOverlap_rankOne_eq`, `CCNORM.selfOverlap_rankOne_ne_one`;
  * phase conventions: `CCNORM.overlap_phase_general`,
    `CCNORM.referenceOverlap_phase`;
  * projected expectation: `CCNORM.projected_eq_of_intermediate_normalization`.

  理论卡 TH-000069 —— 耦合簇中间归一化，核心证明模块。

  包含 `Statements.lean` 中公开结果背后的推导：激发算符
  （`CCNORM.rankOneExcitation_apply`、`CCNORM.IsExcitationOperator.inner_pow_ref_eq_zero`、
  `CCNORM.isExcitationOperator_rankOne`、`CCNORM.IsExcitationOperator.sum`）、
  指数级数（`CCNORM.hasSum_exp_apply`、`CCNORM.inner_exp_ref_eq_one`、
  `CCNORM.exp_eq_one_add_of_sq_eq_zero`）、中间归一化
  （`CCNORM.ClusterSystem.referenceOverlap_eq_one`、
  `CCNORM.referenceOverlap_excitationSum_eq_one`、
  `CCNORM.ClusterSystem.ofExcitationOperator`、
  `CCNORM.ClusterSystem.ofExcitationSum`）、完整归一化
  （`CCNORM.ClusterSystem.selfOverlap_eq_one_add`、`CCNORM.norm_sq_ccWavefunction`、
  `CCNORM.norm_sq_ccWavefunction_eq_one_iff`、`CCNORM.selfOverlap_rankOne_eq`、
  `CCNORM.selfOverlap_rankOne_ne_one`）、相位约定
  （`CCNORM.overlap_phase_general`、`CCNORM.referenceOverlap_phase`）以及投影期望
  （`CCNORM.projected_eq_of_intermediate_normalization`）。
-/
import Definitions

namespace CCNORM

open scoped InnerProductSpace ComplexInnerProductSpace ComplexConjugate

/-! ### Excitation operators -/

section Structure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The single-excitation cluster term acts as `T̂ x = ⟨Φ₀|x⟩ · v`.

    单激发簇算符项的作用为 `T̂ x = ⟨Φ₀|x⟩ · v`。 -/
theorem rankOneExcitation_apply (ref v x : E) :
    rankOneExcitation ref v x = ⟪ref, x⟫ • v := by
  simp [rankOneExcitation, innerSL_apply_apply]

/-- An excitation operator has vanishing reference moments: if `T̂` sends `Φ₀`
into the excited-determinant subspace and leaves that subspace invariant, then
`⟨Φ₀|T̂^k|Φ₀⟩ = 0` for every `k ≥ 1`.

    激发算符的参考矩为零：若 `T̂` 把 `Φ₀` 送入激发行列式子空间并保持该子空间不变，
    则对任意 `k ≥ 1` 有 `⟨Φ₀|T̂^k|Φ₀⟩ = 0`。 -/
theorem IsExcitationOperator.inner_pow_ref_eq_zero {ref : E} {T : E →L[ℂ] E}
    (hT : IsExcitationOperator ref T) : ∀ k : ℕ, 1 ≤ k → ⟪ref, (T ^ k) ref⟫ = 0 := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hk with h1 | h2
    · have hk0 : k = 0 := by omega
      subst hk0
      exact hT.1
    · have hk1 : 1 ≤ k := by omega
      have ih' : (T ^ k) ref ∈ excitedSpace ref := ih hk1
      have hmem : (T ^ (k + 1)) ref ∈ excitedSpace ref := by
        have hpow : (T ^ (k + 1)) ref = T ((T ^ k) ref) := by
          rw [pow_succ', mul_apply_eq_comp]
        rw [hpow]
        exact hT.2 _ ih'
      exact hmem

/-- A single-excitation cluster term built from a determinant orthogonal to
`Φ₀` is an excitation operator.

    由与 `Φ₀` 正交的行列式构成的单激发簇算符项是激发算符。 -/
theorem isExcitationOperator_rankOne {ref v : E} (hv : ⟪ref, v⟫ = 0) :
    IsExcitationOperator ref (rankOneExcitation ref v) := by
  refine ⟨?_, ?_⟩
  · change ⟪ref, rankOneExcitation ref v ref⟫ = 0
    rw [rankOneExcitation_apply, inner_smul_right, hv, mul_zero]
  · intro x hx
    change ⟪ref, x⟫ = 0 at hx
    change ⟪ref, rankOneExcitation ref v x⟫ = 0
    rw [rankOneExcitation_apply, inner_smul_right, hv, mul_zero]

/-- A finite sum of excitation operators is an excitation operator.  This is
the excitation-truncated cluster operator `T̂ = T̂₁ + ⋯ + T̂_n`.

    激发算符的有限和仍是激发算符；这正是按激发级次截断的簇算符
    `T̂ = T̂₁ + ⋯ + T̂_n`。 -/
theorem IsExcitationOperator.sum {ι : Type*} (ref : E) (s : Finset ι) (T : ι → E →L[ℂ] E)
    (hT : ∀ i ∈ s, IsExcitationOperator ref (T i)) :
    IsExcitationOperator ref (∑ i ∈ s, T i) := by
  refine ⟨?_, ?_⟩
  · change ⟪ref, (∑ i ∈ s, T i) ref⟫ = 0
    rw [sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    exact (hT i hi).1
  · intro x hx
    change ⟪ref, x⟫ = 0 at hx
    change ⟪ref, (∑ i ∈ s, T i) x⟫ = 0
    rw [sum_apply, inner_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    exact (hT i hi).2 x hx

/-- A single-excitation cluster term is nilpotent of index two.

    单激发簇算符项是二次幂零的。 -/
theorem rankOneExcitation_sq_eq_zero {ref v : E} (hv : ⟪ref, v⟫ = 0) :
    rankOneExcitation ref v ^ 2 = 0 := by
  ext x
  have h1 : (rankOneExcitation ref v ^ 2) x =
      rankOneExcitation ref v (rankOneExcitation ref v x) := by
    rw [pow_two, mul_apply_eq_comp]
  rw [h1, rankOneExcitation_apply, rankOneExcitation_apply, inner_smul_right, hv, mul_zero,
    zero_smul]
  rfl

/-- Adding an excited determinant to the reference determinant changes the
squared norm by the squared norm of the excited determinant.

    在参考行列式上加上激发行列式后，平方范数只增加该激发行列式的平方范数。 -/
theorem inner_self_add_orthogonal {ref v : E} (href : ‖ref‖ = 1) (hv : ⟪ref, v⟫ = 0) :
    ⟪ref + v, ref + v⟫ = 1 + (‖v‖ : ℂ) ^ 2 := by
  have h2 : ⟪ref, ref⟫ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, href]
    simp
  have h4 : ⟪v, ref⟫ = 0 := by rw [← inner_conj_symm, hv, map_zero]
  rw [inner_add_left, inner_add_right, inner_add_right, h2, hv, h4,
    inner_self_eq_norm_sq_to_K]
  simp

end Structure

/-! ### The exponential series -/

section Complete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The reference moments of the exponential series converge to the reference
overlap: the inner product with `Φ₀` may be pushed through the absolutely
convergent series `e^{T̂} = Σ_k T̂^k/k!`.

    指数级数的参考矩收敛到参考重叠：内积 `⟨Φ₀|·⟩` 可以穿过绝对收敛级数
    `e^{T̂} = Σ_k T̂^k/k!`。 -/
theorem hasSum_exp_apply (T : E →L[ℂ] E) (ref : E) :
    HasSum (fun k : ℕ => ⟪ref, ((k.factorial : ℂ)⁻¹ • T ^ k) ref⟫)
      ⟪ref, NormedSpace.exp T ref⟫ := by
  have h1 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • T ^ k)) (NormedSpace.exp T) :=
    NormedSpace.exp_series_hasSum_exp' T
  have h2 := (ContinuousLinearMap.apply ℂ E ref).hasSum h1
  exact (innerSL ℂ ref).hasSum h2

/-- Intermediate normalization: if the reference determinant is normalized and
all reference moments `⟨Φ₀|T̂^k|Φ₀⟩` vanish for `k ≥ 1`, then
`⟨Φ₀|e^{T̂}|Φ₀⟩ = 1`.  Only the `k = 0` term of the exponential series survives.

    中间归一化：若参考行列式已归一化且所有 `k ≥ 1` 的参考矩
    `⟨Φ₀|T̂^k|Φ₀⟩` 为零，则 `⟨Φ₀|e^{T̂}|Φ₀⟩ = 1`。指数级数中只有 `k = 0` 项留存。 -/
theorem inner_exp_ref_eq_one (ref : E) (href : ‖ref‖ = 1) (T : E →L[ℂ] E)
    (hT : ∀ k : ℕ, 1 ≤ k → ⟪ref, (T ^ k) ref⟫ = 0) :
    ⟪ref, NormedSpace.exp T ref⟫ = 1 := by
  have h := hasSum_exp_apply T ref
  have hfun : (fun k : ℕ => ⟪ref, ((k.factorial : ℂ)⁻¹ • T ^ k) ref⟫) =
      fun k : ℕ => if k = 0 then (1 : ℂ) else 0 := by
    ext k
    simp only [smul_apply, inner_smul_right]
    by_cases hk : k = 0
    · subst hk
      simp [inner_self_eq_norm_sq_to_K, href]
    · have hk1 : 1 ≤ k := by omega
      rw [hT k hk1, mul_zero]
      simp [hk]
  rw [hfun] at h
  exact ((hasSum_ite_eq 0 (1 : ℂ)).unique h).symm

/-- The exponential of a square-zero cluster operator is `1 + T̂`, because all
terms of the series beyond the linear one vanish.

    二次幂零簇算符的指数为 `1 + T̂`，因为级数中线性项之后的各项全部为零。 -/
theorem exp_eq_one_add_of_sq_eq_zero (T : E →L[ℂ] E) (hT : T ^ 2 = 0) :
    NormedSpace.exp T = 1 + T := by
  have hsum : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • T ^ k)) (NormedSpace.exp T) :=
    NormedSpace.exp_series_hasSum_exp' T
  have hfun : (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • T ^ k)) =
      fun k : ℕ => if k = 0 then (1 : E →L[ℂ] E) else if k = 1 then T else 0 := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · have hk : T ^ (k + 2) = 0 := by
        rw [pow_add, hT, mul_zero]
      simp [hk]
  rw [hfun] at hsum
  have h0 : HasSum (fun k : ℕ => if k = 0 then (1 : E →L[ℂ] E) else 0) 1 := hasSum_ite_eq 0 1
  have h1 : HasSum (fun k : ℕ => if k = 1 then T else 0) T := hasSum_ite_eq 1 T
  refine hsum.unique ?_
  refine (h0.add h1).congr_fun fun k => ?_
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · by_cases hk1 : k = 1
    · subst hk1
      simp
    · simp [hk0, hk1]

/-- Build a coupled-cluster setup from a normalized reference determinant and a
single excitation operator.

    由归一化参考行列式与单个激发算符构造耦合簇设定。 -/
noncomputable def ClusterSystem.ofExcitationOperator (ref : E) (href : ‖ref‖ = 1)
    (T : E →L[ℂ] E) (hT : IsExcitationOperator ref T) : ClusterSystem E where
  ref := ref
  ref_norm := href
  cluster := T
  moments_vanish := hT.inner_pow_ref_eq_zero

/-- Build a coupled-cluster setup from a normalized reference determinant and an
excitation-truncated cluster operator `T̂ = Σ_{i ∈ s} T̂_i`.

    由归一化参考行列式与按激发级次截断的簇算符 `T̂ = Σ_{i ∈ s} T̂_i` 构造耦合簇
    设定。 -/
noncomputable def ClusterSystem.ofExcitationSum {ι : Type*} (ref : E) (href : ‖ref‖ = 1)
    (s : Finset ι) (T : ι → E →L[ℂ] E) (hT : ∀ i ∈ s, IsExcitationOperator ref (T i)) :
    ClusterSystem E where
  ref := ref
  ref_norm := href
  cluster := ∑ i ∈ s, T i
  moments_vanish := (IsExcitationOperator.sum ref s T hT).inner_pow_ref_eq_zero

/-- **Intermediate normalization.**  For every coupled-cluster setup the
reference coefficient is one: `⟨Φ₀|Ψ_CC⟩ = ⟨Φ₀|e^{T̂}|Φ₀⟩ = 1`.

    **中间归一化**：对任意耦合簇设定，参考组态系数恒为 1，即
    `⟨Φ₀|Ψ_CC⟩ = ⟨Φ₀|e^{T̂}|Φ₀⟩ = 1`。 -/
theorem ClusterSystem.referenceOverlap_eq_one (S : ClusterSystem E) :
    S.referenceOverlap = 1 :=
  inner_exp_ref_eq_one S.ref S.ref_norm S.cluster S.moments_vanish

/-- Intermediate normalization for an excitation-truncated cluster operator
`T̂ = Σ_{i ∈ s} T̂_i` whose terms all generate at least one excitation.

    按激发级次截断的簇算符 `T̂ = Σ_{i ∈ s} T̂_i`（每项至少产生一个激发）的中间
    归一化。 -/
theorem referenceOverlap_excitationSum_eq_one (ref : E) (href : ‖ref‖ = 1)
    {ι : Type*} (s : Finset ι) (T : ι → E →L[ℂ] E)
    (hT : ∀ i ∈ s, IsExcitationOperator ref (T i)) :
    ⟪ref, NormedSpace.exp (∑ i ∈ s, T i) ref⟫ = 1 :=
  inner_exp_ref_eq_one ref href (∑ i ∈ s, T i)
    (IsExcitationOperator.sum ref s T hT).inner_pow_ref_eq_zero

/-- The full normalization integral splits into the reference contribution `1`
and the squared norm of the correlation correction `Ψ_CC - Φ₀`.

    完整归一化积分分解为参考贡献 `1` 与相关修正 `Ψ_CC - Φ₀` 的平方范数。 -/
theorem ClusterSystem.selfOverlap_eq_one_add (S : ClusterSystem E) :
    S.selfOverlap = 1 + (‖S.ccWavefunction - S.ref‖ : ℂ) ^ 2 := by
  have h1 : ⟪S.ref, S.ccWavefunction⟫ = 1 := S.referenceOverlap_eq_one
  have h2 : ⟪S.ref, S.ref⟫ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, S.ref_norm]
    simp
  have h3 : ⟪S.ref, S.ccWavefunction - S.ref⟫ = 0 := by
    rw [inner_sub_right, h1, h2, sub_self]
  have h4 : ⟪S.ccWavefunction - S.ref, S.ref⟫ = 0 := by
    rw [← inner_conj_symm, h3, map_zero]
  have hsplit : S.ccWavefunction = S.ref + (S.ccWavefunction - S.ref) := by abel
  unfold ClusterSystem.selfOverlap
  conv_lhs => rw [hsplit]
  rw [inner_add_left, inner_add_right, inner_add_right, h2, h3, h4,
    inner_self_eq_norm_sq_to_K]
  simp

/-- The squared norm of the coupled-cluster wavefunction is `1` plus the
squared norm of the correlation correction.

    耦合簇波函数的平方范数等于 `1` 加上相关修正的平方范数。 -/
theorem norm_sq_ccWavefunction (S : ClusterSystem E) :
    ‖S.ccWavefunction‖ ^ 2 = 1 + ‖S.ccWavefunction - S.ref‖ ^ 2 := by
  have h := S.selfOverlap_eq_one_add
  unfold ClusterSystem.selfOverlap at h
  rw [inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective ?_
  push_cast
  exact h

/-- The coupled-cluster wavefunction is normalized to unity exactly when it
coincides with the reference determinant; any nonzero correlation correction
makes `⟨Ψ_CC|Ψ_CC⟩ ≠ 1`.

    耦合簇波函数恰好在等于参考行列式时才归一化到 1；只要相关修正非零，就有
    `⟨Ψ_CC|Ψ_CC⟩ ≠ 1`。 -/
theorem norm_sq_ccWavefunction_eq_one_iff (S : ClusterSystem E) :
    ‖S.ccWavefunction‖ ^ 2 = 1 ↔ S.ccWavefunction = S.ref := by
  rw [norm_sq_ccWavefunction]
  constructor
  · intro h
    have h2 : ‖S.ccWavefunction - S.ref‖ ^ 2 = 0 := by linarith
    have h3 : ‖S.ccWavefunction - S.ref‖ = 0 := sq_eq_zero_iff.mp h2
    exact sub_eq_zero.mp (norm_eq_zero.mp h3)
  · intro h
    simp [h]

/-- Phase conventions: if the bra uses `c₁ Φ₀` and the ket is built from
`c₂ Φ₀` with the same cluster operator, the reference coefficient is
`conj c₁ · c₂`.

    相位约定：若左矢取 `c₁ Φ₀` 而右矢由 `c₂ Φ₀` 经同一簇算符构造，则参考系数为
    `conj c₁ · c₂`。 -/
theorem overlap_phase_general (S : ClusterSystem E) (c₁ c₂ : ℂ) :
    ⟪c₁ • S.ref, NormedSpace.exp S.cluster (c₂ • S.ref)⟫ = conj c₁ * c₂ := by
  have h1 : NormedSpace.exp S.cluster (c₂ • S.ref) = c₂ • NormedSpace.exp S.cluster S.ref := by
    rw [map_smul]
  rw [h1, inner_smul_left, inner_smul_right]
  have h2 : ⟪S.ref, NormedSpace.exp S.cluster S.ref⟫ = 1 := S.referenceOverlap_eq_one
  rw [h2, mul_one]

/-- Consistent phase convention: a global rephasing `Φ₀ ↦ c Φ₀` with `‖c‖ = 1`
applied to both the bra and the ket leaves the reference coefficient equal to
one.

    一致的相位约定：对左矢与右矢同时做整体相位变换 `Φ₀ ↦ c Φ₀`（`‖c‖ = 1`）后，
    参考系数仍等于 1。 -/
theorem referenceOverlap_phase (S : ClusterSystem E) (c : ℂ) (hc : ‖c‖ = 1) :
    ⟪c • S.ref, NormedSpace.exp S.cluster (c • S.ref)⟫ = 1 := by
  rw [overlap_phase_general, RCLike.conj_mul, hc]
  simp

/-- For the single-excitation cluster term `T̂ x = ⟨Φ₀|x⟩ · v` the wavefunction
is `Ψ_CC = Φ₀ + v`, so `⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖v‖²`.

    对单激发簇算符项 `T̂ x = ⟨Φ₀|x⟩ · v`，波函数为 `Ψ_CC = Φ₀ + v`，因此
    `⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖v‖²`。 -/
theorem selfOverlap_rankOne_eq (ref v : E) (href : ‖ref‖ = 1) (hv : ⟪ref, v⟫ = 0) :
    (ClusterSystem.ofExcitationOperator ref href (rankOneExcitation ref v)
      (isExcitationOperator_rankOne hv)).selfOverlap = 1 + (‖v‖ : ℂ) ^ 2 := by
  have hexp : NormedSpace.exp (rankOneExcitation ref v) = 1 + rankOneExcitation ref v :=
    exp_eq_one_add_of_sq_eq_zero _ (rankOneExcitation_sq_eq_zero hv)
  have hTref : rankOneExcitation ref v ref = v := by
    rw [rankOneExcitation_apply, inner_self_eq_norm_sq_to_K, href]
    simp
  have href2 : ⟪ref, ref⟫ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, href]
    simp
  have hwave : (ClusterSystem.ofExcitationOperator ref href (rankOneExcitation ref v)
      (isExcitationOperator_rankOne hv)).ccWavefunction = ref + v := by
    change NormedSpace.exp (rankOneExcitation ref v) ref = ref + v
    rw [hexp, add_apply, one_apply_eq_self, hTref]
  unfold ClusterSystem.selfOverlap
  rw [hwave]
  exact inner_self_add_orthogonal href hv

/-- In general the coupled-cluster wavefunction is not normalized: with a
nonzero excited determinant `v ⟂ Φ₀` the single-excitation term gives
`⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖v‖² ≠ 1`.

    通常耦合簇波函数并不归一化：取非零激发行列式 `v ⟂ Φ₀` 时，单激发项给出
    `⟨Ψ_CC|Ψ_CC⟩ = 1 + ‖v‖² ≠ 1`。 -/
theorem selfOverlap_rankOne_ne_one {ref v : E} (href : ‖ref‖ = 1) (hv : ⟪ref, v⟫ = 0)
    (hne : v ≠ 0) :
    (ClusterSystem.ofExcitationOperator ref href (rankOneExcitation ref v)
      (isExcitationOperator_rankOne hv)).selfOverlap ≠ 1 := by
  rw [selfOverlap_rankOne_eq ref v href hv]
  intro h
  have h2 : (‖v‖ : ℂ) ^ 2 = 0 := add_eq_left.mp h
  have h3 : (‖v‖ : ℂ) = 0 := eq_zero_of_pow_eq_zero h2
  have h4 : ‖v‖ = 0 := Complex.ofReal_eq_zero.mp h3
  exact hne (norm_eq_zero.mp h4)

/-- Intermediate normalization removes the denominator of a projected
expectation value: for any operator `Â`, `⟨Φ₀|Â|Ψ_CC⟩ / ⟨Φ₀|Ψ_CC⟩ = ⟨Φ₀|Â|Ψ_CC⟩`.

    中间归一化消去投影期望值中的分母：对任意算符 `Â`，
    `⟨Φ₀|Â|Ψ_CC⟩ / ⟨Φ₀|Ψ_CC⟩ = ⟨Φ₀|Â|Ψ_CC⟩`。 -/
theorem projected_eq_of_intermediate_normalization (S : ClusterSystem E) (A : E →L[ℂ] E) :
    ⟪S.ref, A S.ccWavefunction⟫ / S.referenceOverlap = ⟪S.ref, A S.ccWavefunction⟫ := by
  rw [S.referenceOverlap_eq_one, div_one]

end Complete

end CCNORM
