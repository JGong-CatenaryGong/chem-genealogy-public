/-
  Theory TH-000125 — Nernst Heat Theorem and the Third Law
  Concrete witnesses and non-vacuity checks.

  Three explicit phases are used:

  * `flatTwoState` — two microstates at the same (zero) energy.  Its ground
    degeneracy is `g₀ = 2`, and the occupation distribution is uniform at every
    inverse temperature, so its entropy is exactly `k_B ln 2` at every
    temperature.  This shows that the limiting value `k_B ln g₀` of the
    residual-entropy theorem is attained and non-zero, and that the hypotheses
    of the perfect-crystal statement genuinely fail here.
  * `gappedTwoState` — two microstates at energies `0` and `1`.  Its ground
    degeneracy is `g₀ = 1`, the limiting entropy is `0`, and yet its entropy is
    strictly positive at every positive inverse temperature.  This shows that
    the perfect-crystal zero-entropy value is a genuine limit, not a value
    attained at finite temperature in the model, which is the analytic content
    of the card's remark that the law supplies no finite-temperature state at
    `T = 0`.
  * `singleState` — one microstate.  Its entropy vanishes identically, giving a
    degenerate (but honest) instantiation of the perfect-crystal statement and a
    second perfect crystal for the Nernst statement.

  Together these checks verify that the hypotheses of the main theorems are
  satisfiable and that the main conclusions have non-trivial content.  They do
  not model glasses or frozen-in disorder dynamically: those remain outside the
  equilibrium model and are recorded as premise gaps.

  理论卡 TH-000125 —— Nernst 热定理与热力学第三定律，具体见证与非空性检验。

  使用三个显式相：

  * `flatTwoState` —— 两个微观态能量同为零。基态简并度 `g₀ = 2`，任意逆温度下
    占据分布均匀，故熵在任意温度下恰为 `k_B ln 2`。这表明剩余熵定理的极限值
    `k_B ln g₀` 确实被取到且非零，同时完美晶体表述的前提在此确实失效。
  * `gappedTwoState` —— 两个微观态能量分别为 `0` 与 `1`。基态简并度 `g₀ = 1`，
    极限熵为 `0`，但在任意正逆温度下其熵严格为正。这表明完美晶体零熵值是真正的
    极限值，而不是模型在有限温度下取到的值；这正是理论卡"该定律不提供 T=0 的
    有限温度状态"这一注记的解析内容。
  * `singleState` —— 单个微观态。其熵恒为零，给出完美晶体表述的一个退化但诚实的
    实例，并为 Nernst 陈述提供第二个完美晶体。

  这些检验确认主定理的前提可满足、主结论具有非平凡内容。它们不以动力学方式建模
  玻璃或冻结无序：那些在平衡模型之外，记录为前提缺口。
-/
import Proofs.Core

noncomputable section

namespace THIRD

open ChemLean.Kernel Filter
open scoped Topology BigOperators

/-! ## A unit-constant witness for the physical constants
    物理常数的单位常数见证 -/

/-- A concrete `PhysicalConstants` instance with all constants set to one, used
only to evaluate witness expressions.

所有常数取 1 的具体 `PhysicalConstants` 实例，仅用于计算见证表达式。 -/
def kBone : PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

/-- The Boltzmann constant of the concrete witness equals one.
具体见证的 Boltzmann 常数等于 1。 -/
theorem kBone_kB : kBone.kB = 1 := rfl

/-- The entropy weight `-x ln x` is strictly positive for `0 < x < 1`.

当 `0 < x < 1` 时熵权重 `-x ln x` 严格为正。 -/
theorem negMulLog_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < Real.negMulLog x := by
  simp only [Real.negMulLog_def]
  exact mul_pos_of_neg_of_neg (neg_neg_of_pos h0) (Real.log_neg h0 h1)

/-! ## The flat two-state phase
    平坦两态相 -/

/-- Two microstates at zero energy: ground degeneracy `g₀ = 2`.

两个零能微观态：基态简并度 `g₀ = 2`。 -/
def flatTwoState : Phase (Fin 2) where
  energy := fun _ => 0
  nonempty := ⟨0⟩
  groundEnergy := 0
  ground_le := fun _ => le_refl 0
  attains_ground := ⟨0, rfl⟩

/-- Every Boltzmann weight of the flat phase equals one.
平坦相的每个 Boltzmann 权重都等于 1。 -/
theorem flat_weight (β : ℝ) (i : Fin 2) : flatTwoState.weightAt β i = 1 := by
  simp [Phase.weightAt, flatTwoState]

/-- The flat-phase partition function equals two. 平坦相配分函数等于 2。 -/
theorem flat_partition (β : ℝ) : flatTwoState.partitionAt β = 2 := by
  calc flatTwoState.partitionAt β = ∑ i : Fin 2, (1 : ℝ) := by
        unfold Phase.partitionAt
        exact Finset.sum_congr rfl (fun i _ => flat_weight β i)
    _ = 2 := by rw [Fin.sum_univ_two]; norm_num

/-- The flat-phase occupation probability is `1/2`. 平坦相占据概率为 `1/2`。 -/
theorem flat_prob (β : ℝ) (i : Fin 2) : flatTwoState.probAt β i = 1 / 2 := by
  unfold Phase.probAt
  rw [flat_weight, flat_partition]

/-- The ground degeneracy of the flat phase is two. 平坦相的基态简并度为 2。 -/
theorem flat_groundCount : flatTwoState.groundCount = 2 := by
  have hset : flatTwoState.groundSet = Finset.univ := by
    ext i
    simp only [Phase.groundSet, Finset.mem_filter, Finset.mem_univ, true_and]
    change ((0 : ℝ) = (0 : ℝ)) ↔ True
    simp
  unfold Phase.groundCount
  rw [hset]
  simp

/-- The limiting entropy of the flat phase is `k_B ln 2`. 平坦相的极限熵为 `k_B ln 2`。 -/
theorem flat_limitEntropy : flatTwoState.limitEntropy kBone = Real.log 2 := by
  unfold Phase.limitEntropy Phase.groundCountR
  rw [flat_groundCount, kBone_kB, one_mul]
  norm_num

/-- The flat-phase Gibbs entropy equals `ln 2` at every inverse temperature.
平坦相的 Gibbs 熵在任意逆温度下都等于 `ln 2`。 -/
theorem flat_entropy (β : ℝ) : flatTwoState.entropyAt kBone β = Real.log 2 := by
  have hsum : (∑ i, Real.negMulLog (flatTwoState.probAt β i)) = Real.log 2 := by
    rw [Finset.sum_congr rfl (fun i _ => by rw [flat_prob β i])]
    rw [Fin.sum_univ_two]
    have h2 : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [h2, negMulLog_inv_eq]
    ring
  unfold Phase.entropyAt
  rw [hsum, kBone_kB, one_mul]

/-- Non-vacuity check: the residual-entropy limit equals the actual entropy of
the flat phase, so `k_B ln g₀` is an attained, non-zero value.

非空性检验：剩余熵极限等于平坦相的实际熵，故 `k_B ln g₀` 是可取到的非零值。 -/
theorem witness_flat_attains_limit :
    flatTwoState.entropyAt kBone 1 = flatTwoState.limitEntropy kBone := by
  rw [flat_entropy, flat_limitEntropy]

/-- Non-vacuity check: the residual entropy of the flat phase is strictly
positive and the perfect-crystal zero-entropy conclusion fails for it.

非空性检验：平坦相的剩余熵严格为正，完美晶体零熵结论对其不成立。 -/
theorem witness_flat_residual_positive :
    0 < flatTwoState.limitEntropy kBone ∧ flatTwoState.limitEntropy kBone ≠ 0 := by
  rw [flat_limitEntropy]
  constructor
  · exact Real.log_pos (by norm_num)
  · exact ne_of_gt (Real.log_pos (by norm_num))

/-! ## The gapped two-state phase
    有能隙两态相 -/

/-- Two microstates at energies `0` and `1`: ground degeneracy `g₀ = 1`.

两个微观态能量分别为 `0` 与 `1`：基态简并度 `g₀ = 1`。 -/
def gappedTwoState : Phase (Fin 2) where
  energy := fun i => (i : ℕ)
  nonempty := ⟨0⟩
  groundEnergy := 0
  ground_le := by intro i; exact_mod_cast Nat.zero_le _
  attains_ground := ⟨0, rfl⟩

/-- The ground-state energy microstate of the gapped phase has unit weight.
有能隙相基态微观态的权重为 1。 -/
theorem gapped_weight_zero (β : ℝ) : gappedTwoState.weightAt β 0 = 1 := by
  simp [Phase.weightAt, gappedTwoState]

/-- The excited microstate of the gapped phase has weight `exp(-β)`.
有能隙相激发态的权重为 `exp(-β)`。 -/
theorem gapped_weight_one (β : ℝ) : gappedTwoState.weightAt β 1 = Real.exp (-β) := by
  simp [Phase.weightAt, gappedTwoState]

/-- The gapped-phase partition function is `1 + exp(-β)`.
有能隙相配分函数为 `1 + exp(-β)`。 -/
theorem gapped_partition (β : ℝ) :
    gappedTwoState.partitionAt β = 1 + Real.exp (-β) := by
  unfold Phase.partitionAt
  rw [Fin.sum_univ_two]
  rw [gapped_weight_zero, gapped_weight_one]

/-- The ground-state occupation probability of the gapped phase.
有能隙相基态占据概率。 -/
theorem gapped_prob_zero (β : ℝ) :
    gappedTwoState.probAt β 0 = 1 / (1 + Real.exp (-β)) := by
  unfold Phase.probAt
  rw [gapped_weight_zero, gapped_partition]

/-- The excited-state occupation probability of the gapped phase.
有能隙相激发态占据概率。 -/
theorem gapped_prob_one (β : ℝ) :
    gappedTwoState.probAt β 1 = Real.exp (-β) / (1 + Real.exp (-β)) := by
  unfold Phase.probAt
  rw [gapped_weight_one, gapped_partition]

/-- The ground degeneracy of the gapped phase is one. 有能隙相基态简并度为 1。 -/
theorem gapped_groundCount : gappedTwoState.groundCount = 1 := by
  have hset : gappedTwoState.groundSet = {0} := by
    ext i
    simp only [Phase.groundSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    change (((i : ℕ) : ℝ) = (0 : ℝ)) ↔ i = 0
    rw [Nat.cast_eq_zero, Fin.ext_iff]
    simp
  unfold Phase.groundCount
  rw [hset]
  simp

/-- The limiting entropy of the gapped phase vanishes. 有能隙相极限熵为零。 -/
theorem gapped_limitEntropy : gappedTwoState.limitEntropy kBone = 0 := by
  unfold Phase.limitEntropy Phase.groundCountR
  rw [gapped_groundCount]
  simp

/-- The ground-state occupation probability of the gapped phase is below one at
positive inverse temperature.

正逆温度下有能隙相基态占据概率小于 1。 -/
theorem gapped_prob_zero_lt_one (β : ℝ) : gappedTwoState.probAt β 0 < 1 := by
  rw [gapped_prob_zero, div_lt_one (by positivity)]
  linarith [Real.exp_pos (-β)]

/-- The excited-state occupation probability of the gapped phase is below one.
有能隙相激发态占据概率小于 1。 -/
theorem gapped_prob_one_lt_one (β : ℝ) : gappedTwoState.probAt β 1 < 1 := by
  rw [gapped_prob_one, div_lt_one (by positivity)]
  linarith [Real.exp_pos (-β)]

/-- The Gibbs entropy of the gapped phase is strictly positive at every
positive inverse temperature.

有能隙相的 Gibbs 熵在任意正逆温度下严格为正。 -/
theorem gapped_entropy_pos (β : ℝ) (hβ : 0 < β) :
    0 < gappedTwoState.entropyAt kBone β := by
  have hp0 : 0 < gappedTwoState.probAt β 0 := gappedTwoState.probAt_pos β hβ 0
  have hp1 : 0 < gappedTwoState.probAt β 1 := gappedTwoState.probAt_pos β hβ 1
  have hpos : 0 < Real.negMulLog (gappedTwoState.probAt β 0) +
      Real.negMulLog (gappedTwoState.probAt β 1) :=
    add_pos (negMulLog_pos hp0 (gapped_prob_zero_lt_one β))
      (negMulLog_pos hp1 (gapped_prob_one_lt_one β))
  unfold Phase.entropyAt
  rw [Fin.sum_univ_two, kBone_kB, one_mul]
  exact hpos

/-- Non-vacuity check: at `β = 1` the gapped phase has positive entropy while
its limiting entropy is zero.

非空性检验：在 `β = 1` 时有能隙相熵为正，而极限熵为零。 -/
theorem witness_gapped_positive_and_zero_limit :
    0 < gappedTwoState.entropyAt kBone 1 ∧ gappedTwoState.limitEntropy kBone = 0 :=
  ⟨gapped_entropy_pos 1 one_pos, gapped_limitEntropy⟩

/-- **Non-attainment of the zero-entropy value.**  In the perfect-crystal
(gapped, nondegenerate) model the entropy is strictly positive at every positive
temperature, so the limiting value `S(0) = 0` is not attained at any `T > 0`.
This is the analytic content of the card's statement that the law supplies no
finite-temperature state at `T = 0`; the dynamical unattainability statement
itself is not modelled.

**零熵值不可达到。** 在完美晶体（有能隙、非简并）模型中，任意正温度下熵严格为正，
故极限值 `S(0) = 0` 在任何 `T > 0` 处都取不到。这是理论卡"该定律不提供 T=0 的
有限温度状态"的解析内容；动力学不可达到性本身未被建模。 -/
theorem witness_gapped_nonattainment (T : ℝ) (hT : 0 < T) :
    gappedTwoState.entropyAt kBone (betaOfTemperature kBone T) ≠ 0 := by
  have hβ : 0 < betaOfTemperature kBone T := by
    unfold betaOfTemperature
    exact inv_pos.mpr (mul_pos kBone.kB_pos hT)
  exact ne_of_gt (gapped_entropy_pos _ hβ)

/-! ## The one-state phase
    单态相 -/

/-- A single microstate at zero energy. 单个零能微观态。 -/
def singleState : Phase (Fin 1) where
  energy := fun _ => 0
  nonempty := ⟨0⟩
  groundEnergy := 0
  ground_le := fun _ => le_refl 0
  attains_ground := ⟨0, rfl⟩

/-- The single-state ground degeneracy is one. 单态相基态简并度为 1。 -/
theorem single_groundCount : singleState.groundCount = 1 := by
  have hset : singleState.groundSet = Finset.univ := by
    ext i
    simp only [Phase.groundSet, Finset.mem_filter, Finset.mem_univ, true_and]
    change ((0 : ℝ) = (0 : ℝ)) ↔ True
    simp
  unfold Phase.groundCount
  rw [hset]
  simp

/-- The single-state limiting entropy vanishes. 单态相极限熵为零。 -/
theorem single_limitEntropy : singleState.limitEntropy kBone = 0 := by
  unfold Phase.limitEntropy Phase.groundCountR
  rw [single_groundCount]
  simp

/-- The single-state entropy vanishes identically. 单态相熵恒为零。 -/
theorem single_entropy (β : ℝ) : singleState.entropyAt kBone β = 0 := by
  have hprob : ∀ i : Fin 1, singleState.probAt β i = 1 := by
    intro i
    have hpart : singleState.partitionAt β = 1 := by
      calc singleState.partitionAt β = ∑ i : Fin 1, (1 : ℝ) := by
            unfold Phase.partitionAt
            exact Finset.sum_congr rfl (fun i _ => by
              simp [Phase.weightAt, singleState])
        _ = 1 := by rw [Fin.sum_univ_one]
    unfold Phase.probAt
    rw [show singleState.weightAt β i = 1 by simp [Phase.weightAt, singleState], hpart]
    norm_num
  have hsum : (∑ i, Real.negMulLog (singleState.probAt β i)) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => by rw [hprob i])]
    simp
  unfold Phase.entropyAt
  rw [hsum]
  norm_num

/-- Non-vacuity check: the perfect-crystal hypothesis `g₀ = 1` is satisfiable
and the entropy of the single-state phase equals its zero limit.

非空性检验：完美晶体假设 `g₀ = 1` 可满足，且单态相熵等于其零极限。 -/
theorem witness_single_zero :
    singleState.groundCount = 1 ∧ singleState.entropyAt kBone 1 = 0 :=
  ⟨single_groundCount, single_entropy 1⟩

/-! ## Instantiating the Nernst statement
    Nernst 陈述的实例化 -/

/-- Non-vacuity check: the hypotheses of the Nernst heat theorem are satisfiable
for the concrete perfect crystals `singleState` and `gappedTwoState`, and the
entropy change of their isothermal transformation tends to zero.

非空性检验：Nernst 热定理的前提对具体完美晶体 `singleState` 与 `gappedTwoState`
可满足，且其等温转变的熵变趋于零。 -/
theorem witness_nernst_instantiated :
    Tendsto (fun T : ℝ => deltaEntropyAtTemperature kBone singleState gappedTwoState T)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  third_nernst_delta_entropy kBone singleState gappedTwoState single_groundCount
    gapped_groundCount

end THIRD
