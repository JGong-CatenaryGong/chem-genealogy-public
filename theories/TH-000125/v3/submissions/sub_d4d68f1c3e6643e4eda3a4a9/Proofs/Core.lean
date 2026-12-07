/-
  Theory TH-000125 — Nernst Heat Theorem and the Third Law
  Proof core.

  This module proves the low-temperature limiting statements of the card for the
  finite-spectrum equilibrium model of `Definitions.lean`.  The chain of results
  is:

  * the Boltzmann weights factor as `exp(-β E_0) * exp(-β (E_i - E_0))`, so the
    normalized probabilities can be written with the ground level removed from
    the exponent;
  * as `β → ∞`, `exp(-β c)` tends to `1` for `c = 0` and to `0` for `c > 0`;
  * therefore each occupation probability tends to `1/g₀` on the ground-state
    manifold and to `0` elsewhere;
  * continuity of `x ↦ -x ln x` (`Real.continuous_negMulLog`) together with
    finite-sum limits gives `-∑_i p_i ln p_i → ln g₀`, hence
    `S(β) = -k_B ∑_i p_i ln p_i → k_B ln g₀`;
  * transporting along `β = 1/(k_B T) → atTop` as `T → 0⁺` yields the
    temperature-form limits: the residual-entropy statement `S(0) = k_B ln g₀`,
    the perfect-crystal statement `S(T) → 0` when `g₀ = 1`, and the Nernst
    statement `ΔS_T → 0` for an isothermal transformation between two perfect
    crystals.

  The proofs use no physical input beyond the canonical equilibrium
  distribution itself: the identification of the model with a real condensed
  phase, the assumption that the ground-state manifold stays in equilibrium up
  to the limit, and the exclusion of frozen-in disorder are premises recorded in
  `report.json`, not derived here.

  理论卡 TH-000125 —— Nernst 热定理与热力学第三定律，证明核心。

  本模块在 `Definitions.lean` 的有限谱平衡模型上证明理论卡的低温极限陈述，链条为：

  * Boltzmann 权重分解为 `exp(-β E_0) * exp(-β (E_i - E_0))`，从而归一化概率可写成
    从指数中消去基态能级的形式；
  * 当 `β → ∞` 时，`exp(-β c)` 在 `c = 0` 时趋于 `1`、在 `c > 0` 时趋于 `0`；
  * 因此每个占据概率在基态流形上趋于 `1/g₀`，其余处趋于 `0`；
  * `x ↦ -x ln x` 的连续性（`Real.continuous_negMulLog`）与有限和极限给出
    `-∑_i p_i ln p_i → ln g₀`，从而 `S(β) = -k_B ∑_i p_i ln p_i → k_B ln g₀`；
  * 沿 `β = 1/(k_B T) → atTop`（`T → 0⁺`）搬运，得到温度形式的极限：剩余熵表述
    `S(0) = k_B ln g₀`、`g₀ = 1` 时的完美晶体表述 `S(T) → 0`，以及两个完美晶体
    之间等温转变的 Nernst 陈述 `ΔS_T → 0`。

  除正则平衡分布本身外，证明不使用任何物理输入：模型与实际凝聚相的对应、基态流形
  直到极限仍保持平衡的假设，以及冻结无序的排除，都是记录在 `report.json` 中的前提，
  而非此处推导的结论。
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Order.Filter.AtTopBot.Tendsto

noncomputable section

namespace THIRD

open ChemLean.Kernel Filter
open scoped Topology BigOperators

variable {ι : Type*} [Fintype ι]

/-! ## Generic limit lemmas
    通用极限引理 -/

/-- A finite sum of convergent real functions converges to the sum of the
limits.

收敛实函数的有限和收敛到极限之和。 -/
theorem tendsto_finset_sum {α : Type*} {l : Filter α} {β : Type*}
    (s : Finset β) {f : β → α → ℝ} {a : β → ℝ}
    (h : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro h
    simpa using tendsto_const_nhds (x := (0 : ℝ)) (f := l)
  · intro i s hi ih h
    have hi' : Tendsto (f i) l (nhds (a i)) :=
      h i (Finset.mem_insert_self i s)
    have hs' : ∀ j ∈ s, Tendsto (f j) l (nhds (a j)) :=
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using hi'.add (ih hs')

/-- A sum of a constant over a decidable predicate equals the cardinality of the
filtered set times the constant.

"判定谓词上的常数和"等于筛选集合的基数乘以该常数。 -/
theorem sum_ite_const {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (c : ℝ) :
    (∑ i, if p i then c else 0)
      = ((Finset.univ.filter p).card : ℝ) * c := by
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The exponential of a strictly negative slope decays to zero as `β → ∞`.

斜率严格为负时，指数函数在 `β → ∞` 时衰减到零。 -/
theorem tendsto_exp_neg_mul_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun β : ℝ => Real.exp (-(β * c))) atTop (nhds 0) := by
  have hmul : Tendsto (fun β : ℝ => β * c) atTop atTop :=
    Tendsto.atTop_mul_const hc tendsto_id
  have hneg : Tendsto (fun β : ℝ => -(β * c)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hmul
  exact Real.tendsto_exp_atBot.comp hneg

/-- The exponential of a non-positive slope converges, with limit `1` at zero
slope and `0` at strictly negative slope.

斜率为非正时指数函数收敛：斜率为零时极限为 `1`，严格为负时极限为 `0`。 -/
theorem tendsto_exp_neg_mul_atTop_ite {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun β : ℝ => Real.exp (-(β * c))) atTop
      (nhds (if c = 0 then 1 else 0)) := by
  rcases eq_or_lt_of_le hc with h | h
  · subst h
    simp
  · rw [if_neg (ne_of_gt h)]
    exact tendsto_exp_neg_mul_atTop h

/-- `β = 1/(k_B T)` diverges to `atTop` as `T → 0⁺`.

当 `T → 0⁺` 时 `β = 1/(k_B T)` 发散到 `atTop`。 -/
theorem tendsto_betaOfTemperature (C : PhysicalConstants) :
    Tendsto (fun T : ℝ => betaOfTemperature C T) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hlin : Tendsto (fun T : ℝ => C.kB * T) (nhdsWithin 0 (Set.Ioi 0))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous fun T : ℝ => C.kB * T := continuous_const.mul continuous_id
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with T hT
      exact mul_pos C.kB_pos hT
  have hcomp : Tendsto ((fun x : ℝ => x⁻¹) ∘ fun T : ℝ => C.kB * T)
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp hlin
  simpa [betaOfTemperature, Function.comp_def] using hcomp

/-- The entropy weight of the reciprocal `g⁻¹` equals `ln g / g`.
倒数 `g⁻¹` 的熵权重等于 `ln g / g`。 -/
theorem negMulLog_inv_eq (g : ℝ) : Real.negMulLog g⁻¹ = Real.log g / g := by
  simp only [Real.negMulLog_def, Real.log_inv]
  ring

/-! ## Ground-state bookkeeping
    基态计数 -/

namespace Phase

variable (P : Phase ι)

/-- A phase has at least one ground microstate, since the ground level is
attained.

由于基态能级被取到，一个相至少有一个基态微观态。 -/
theorem groundSet_nonempty : P.groundSet.Nonempty := by
  classical
  obtain ⟨i, hi⟩ := P.attains_ground
  exact ⟨i, by simp [Phase.groundSet, hi]⟩

/-- The ground-state degeneracy is positive. 基态简并度为正。 -/
theorem groundCount_pos : 0 < P.groundCount := by
  classical
  rw [Phase.groundCount, Finset.card_pos]
  exact P.groundSet_nonempty

/-- The ground-state degeneracy, as a real number, is positive. 以实数表示的基态简并度为正。 -/
theorem groundCountR_pos : 0 < P.groundCountR := by
  rw [Phase.groundCountR, Nat.cast_pos]
  exact P.groundCount_pos

/-- The ground-state degeneracy, as a real number, is non-zero.
以实数表示的基态简并度非零。 -/
theorem groundCountR_ne_zero : P.groundCountR ≠ 0 := ne_of_gt P.groundCountR_pos

/-! ## Factorization of the Boltzmann weights
    Boltzmann 权重的分解 -/

/-- The Boltzmann weight factors through the ground energy level.
Boltzmann 权重可经基态能级分解。 -/
theorem weightAt_eq_exp_shift (β : ℝ) (i : ι) :
    P.weightAt β i = Real.exp (-(β * P.groundEnergy)) *
      Real.exp (-(β * (P.energy i - P.groundEnergy))) := by
  unfold Phase.weightAt
  rw [← Real.exp_add]
  congr 1
  ring

/-- The normalized probability depends only on the excitation energies
`E_i - E_0`.

归一化概率只依赖于激发能 `E_i - E_0`。 -/
theorem probAt_eq_shift (β : ℝ) (i : ι) :
    P.probAt β i = Real.exp (-(β * (P.energy i - P.groundEnergy))) /
      ∑ j, Real.exp (-(β * (P.energy j - P.groundEnergy))) := by
  set e0 : ℝ := Real.exp (-(β * P.groundEnergy)) with he0
  set sh : ι → ℝ := fun j => Real.exp (-(β * (P.energy j - P.groundEnergy))) with hsh
  have hw : ∀ j, P.weightAt β j = e0 * sh j := fun j => P.weightAt_eq_exp_shift β j
  have hpart : P.partitionAt β = e0 * ∑ j, sh j := by
    unfold Phase.partitionAt
    rw [Finset.sum_congr rfl (fun j _ => hw j)]
    rw [Finset.mul_sum]
  unfold Phase.probAt
  rw [hpart, hw i]
  exact mul_div_mul_left _ _ (ne_of_gt (Real.exp_pos _))

/-! ## Instantaneous equilibrium data
    瞬时平衡数据 -/

/-- The local weights agree with the kernel canonical ensemble weights (unit
degeneracies).

本地权重与 kernel 正则系综（单位简并度）的权重一致。 -/
theorem weightAt_eq_boltzmannWeight (β : ℝ) (hβ : 0 < β) (i : ι) :
    P.weightAt β i = (P.ensembleAt β hβ).boltzmannWeight i := by
  simp [Phase.weightAt, Phase.ensembleAt, DiscreteEnsemble.boltzmannWeight]

/-- The partition function is the kernel partition function of the instantiated
ensemble.

配分函数等于所实例化系综的 kernel 配分函数。 -/
theorem partitionAt_eq_kernel (β : ℝ) (hβ : 0 < β) :
    P.partitionAt β = (P.ensembleAt β hβ).partitionFunction := by
  unfold Phase.partitionAt DiscreteEnsemble.partitionFunction
  exact Finset.sum_congr rfl (fun i _ => P.weightAt_eq_boltzmannWeight β hβ i)

/-- The local Boltzmann probabilities are the kernel probabilities of the
instantiated ensemble.

本地 Boltzmann 概率等于所实例化系综的 kernel 概率。 -/
theorem probAt_eq_kernel_prob (β : ℝ) (hβ : 0 < β) (i : ι) :
    P.probAt β i = (P.ensembleAt β hβ).prob i := by
  unfold Phase.probAt DiscreteEnsemble.prob
  rw [P.partitionAt_eq_kernel β hβ, P.weightAt_eq_boltzmannWeight β hβ]

/-- Occupation probabilities are strictly positive. 占据概率严格为正。 -/
theorem probAt_pos (β : ℝ) (hβ : 0 < β) (i : ι) : 0 < P.probAt β i := by
  rw [P.probAt_eq_kernel_prob β hβ]
  exact DiscreteEnsemble.prob_pos _ i

/-- Occupation probabilities sum to one. 占据概率之和为 1。 -/
theorem sum_probAt_eq_one (β : ℝ) (hβ : 0 < β) : ∑ i, P.probAt β i = 1 := by
  rw [Finset.sum_congr rfl (fun i _ => P.probAt_eq_kernel_prob β hβ i)]
  exact DiscreteEnsemble.sum_prob_eq_one _

/-- A single occupation probability is at most one. 单个占据概率不超过 1。 -/
theorem probAt_le_one (β : ℝ) (hβ : 0 < β) (i : ι) : P.probAt β i ≤ 1 := by
  have hsum := P.sum_probAt_eq_one β hβ
  have hle : P.probAt β i ≤ ∑ j, P.probAt β j :=
    Finset.single_le_sum (fun j _ => le_of_lt (P.probAt_pos β hβ j)) (Finset.mem_univ i)
  linarith [hsum ▸ hle]

/-- The Gibbs entropy is non-negative at any positive inverse temperature.
在任意正逆温度下 Gibbs 熵非负。 -/
theorem entropyAt_nonneg {C : PhysicalConstants} (β : ℝ) (hβ : 0 < β) :
    0 ≤ P.entropyAt C β := by
  have hsum : 0 ≤ ∑ i, Real.negMulLog (P.probAt β i) :=
    Finset.sum_nonneg (fun i _ =>
      Real.negMulLog_nonneg (le_of_lt (P.probAt_pos β hβ i)) (P.probAt_le_one β hβ i))
  exact mul_nonneg (le_of_lt C.kB_pos) hsum

/-! ## Limits of probabilities and entropy as `β → ∞`
    `β → ∞` 时概率与熵的极限 -/

/-- As `β → ∞`, each Boltzmann probability tends to the uniform value `1/g₀` on
the ground-state manifold and to `0` elsewhere.

当 `β → ∞` 时，每个 Boltzmann 概率在基态流形上趋于均匀值 `1/g₀`，其余处趋于
`0`。 -/
theorem tendsto_probAt (i : ι) :
    Tendsto (fun β : ℝ => P.probAt β i) atTop
      (nhds (if P.energy i = P.groundEnergy then 1 / P.groundCountR else 0)) := by
  classical
  have hnum : Tendsto (fun β : ℝ => Real.exp (-(β * (P.energy i - P.groundEnergy)))) atTop
      (nhds (if P.energy i - P.groundEnergy = 0 then 1 else 0)) :=
    tendsto_exp_neg_mul_atTop_ite (sub_nonneg.mpr (P.ground_le i))
  have hden : Tendsto (fun β : ℝ => ∑ j, Real.exp (-(β * (P.energy j - P.groundEnergy))))
      atTop (nhds P.groundCountR) := by
    have hpoint : ∀ j : ι,
        Tendsto (fun β : ℝ => Real.exp (-(β * (P.energy j - P.groundEnergy)))) atTop
          (nhds (if P.energy j - P.groundEnergy = 0 then 1 else 0)) :=
      fun j => tendsto_exp_neg_mul_atTop_ite (sub_nonneg.mpr (P.ground_le j))
    have hsum := tendsto_finset_sum (s := Finset.univ) (f := fun j β =>
      Real.exp (-(β * (P.energy j - P.groundEnergy))))
      (a := fun j => if P.energy j - P.groundEnergy = 0 then (1 : ℝ) else 0)
      (fun j _ => hpoint j)
    have hval : (∑ j, (if P.energy j - P.groundEnergy = 0 then (1 : ℝ) else 0)) =
        P.groundCountR := by
      have hiff : ∀ j, (P.energy j - P.groundEnergy = 0) ↔ (P.energy j = P.groundEnergy) :=
        fun j => sub_eq_zero
      simp only [hiff]
      have hb := Finset.sum_boole (fun j => P.energy j = P.groundEnergy)
        (Finset.univ : Finset ι) (R := ℝ)
      rw [hb]
      rfl
    simpa [hval] using hsum
  have hdiv : Tendsto
      (fun β : ℝ => Real.exp (-(β * (P.energy i - P.groundEnergy))) /
        ∑ j, Real.exp (-(β * (P.energy j - P.groundEnergy)))) atTop
      (nhds ((if P.energy i - P.groundEnergy = 0 then (1 : ℝ) else 0) /
        P.groundCountR)) :=
    hnum.div hden P.groundCountR_ne_zero
  have hval : ((if P.energy i - P.groundEnergy = 0 then (1 : ℝ) else 0) /
        P.groundCountR) =
      (if P.energy i = P.groundEnergy then 1 / P.groundCountR else 0) := by
    rcases eq_or_ne (P.energy i) P.groundEnergy with h | h
    · rw [if_pos (sub_eq_zero.mpr h), if_pos h]
    · rw [if_neg (by simpa [sub_eq_zero] using h), if_neg h]
      simp
  rw [hval] at hdiv
  refine Tendsto.congr' ?_ hdiv
  filter_upwards with β
  exact (P.probAt_eq_shift β i).symm

/-- The sum `∑_i -p_i ln p_i` tends to `ln g₀` as `β → ∞`.

当 `β → ∞` 时 `∑_i -p_i ln p_i` 趋于 `ln g₀`。 -/
theorem tendsto_negMulLog_sum :
    Tendsto (fun β : ℝ => ∑ i, Real.negMulLog (P.probAt β i)) atTop
      (nhds (Real.log P.groundCountR)) := by
  classical
  have hpoint : ∀ i : ι, Tendsto (fun β : ℝ => Real.negMulLog (P.probAt β i)) atTop
      (nhds (Real.negMulLog (if P.energy i = P.groundEnergy then 1 / P.groundCountR else 0))) :=
    fun i => Real.continuous_negMulLog.tendsto _ |>.comp (P.tendsto_probAt i)
  have hsum := tendsto_finset_sum (s := Finset.univ)
    (f := fun i β => Real.negMulLog (P.probAt β i))
    (a := fun i => Real.negMulLog (if P.energy i = P.groundEnergy then 1 / P.groundCountR else 0))
    (fun i _ => hpoint i)
  have hval : (∑ i, Real.negMulLog
        (if P.energy i = P.groundEnergy then 1 / P.groundCountR else 0)) =
      Real.log P.groundCountR := by
    have hterm : ∀ i : ι, Real.negMulLog
        (if P.energy i = P.groundEnergy then 1 / P.groundCountR else 0) =
        if P.energy i = P.groundEnergy then Real.log P.groundCountR / P.groundCountR else 0 := by
      intro i
      rcases eq_or_ne (P.energy i) P.groundEnergy with h | h
      · rw [if_pos h, if_pos h]
        have hinv : (1 : ℝ) / P.groundCountR = (P.groundCountR)⁻¹ := one_div _
        rw [hinv, negMulLog_inv_eq]
      · rw [if_neg h, if_neg h, Real.negMulLog_zero]
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [sum_ite_const (fun i => P.energy i = P.groundEnergy)]
    have hcard : (Finset.univ.filter (fun i => P.energy i = P.groundEnergy)).card =
        P.groundCount := rfl
    rw [hcard]
    unfold Phase.groundCountR
    have hg : (P.groundCount : ℝ) ≠ 0 := P.groundCountR_ne_zero
    field_simp
  rw [hval] at hsum
  simpa using hsum

/-- Entropy tends to `k_B ln g₀` as `β → ∞`. 当 `β → ∞` 时熵趋于 `k_B ln g₀`。 -/
theorem tendsto_entropyAt (C : PhysicalConstants) :
    Tendsto (fun β : ℝ => P.entropyAt C β) atTop (nhds (P.limitEntropy C)) := by
  have h := Tendsto.const_mul C.kB P.tendsto_negMulLog_sum
  simpa [Phase.entropyAt, Phase.limitEntropy] using h

/-! ## Limits in the temperature variable
    温度变量下的极限 -/

/-- Entropy tends to `k_B ln g₀` as `T → 0⁺`. 当 `T → 0⁺` 时熵趋于 `k_B ln g₀`。 -/
theorem tendsto_entropyAtTemperature (C : PhysicalConstants) :
    Tendsto (fun T : ℝ => P.entropyAtTemperature C T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (P.limitEntropy C)) := by
  have h := (P.tendsto_entropyAt C).comp (tendsto_betaOfTemperature C)
  simpa [Phase.entropyAtTemperature, Function.comp_def] using h

end Phase

/-! ## Public main results
    公开主结果 -/

/-- **Residual entropy / third-law limit.**  For a condensed phase with a finite
energy spectrum whose accessible ground-state manifold has degeneracy `g₀` and
remains in equilibrium, the Gibbs entropy of the canonical occupation
distribution converges to `S(0) = k_B ln g₀` as `T → 0⁺`.

**剩余熵 / 第三定律极限。** 对具有有限能量谱、可及基态流形简并度为 `g₀` 且保持
平衡的凝聚相，正则占据分布的 Gibbs 熵在 `T → 0⁺` 时收敛到 `S(0) = k_B ln g₀`。 -/
theorem third_limit_entropy {ι : Type*} [Fintype ι] (C : PhysicalConstants)
    (P : Phase ι) :
    Tendsto (fun T : ℝ => P.entropyAtTemperature C T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (P.limitEntropy C)) :=
  P.tendsto_entropyAtTemperature C

/-- **Perfect-crystal absolute entropy.**  For a nondegenerate ground state
(`g₀ = 1`) the entropy tends to zero as `T → 0⁺`, which is the card's stronger
perfect-crystal statement `S(T) → 0`.

**完美晶体绝对熵。** 基态非简并（`g₀ = 1`）时熵在 `T → 0⁺` 时趋于零，即理论卡更强
的完美晶体表述 `S(T) → 0`。 -/
theorem third_perfect_crystal_zero_entropy {ι : Type*} [Fintype ι]
    (C : PhysicalConstants) (P : Phase ι) (h1 : P.groundCount = 1) :
    Tendsto (fun T : ℝ => P.entropyAtTemperature C T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have h := third_limit_entropy C P
  have hlim : P.limitEntropy C = 0 := by
    unfold Phase.limitEntropy Phase.groundCountR
    rw [h1]
    simp
  simpa [hlim] using h

/-- **Nernst heat theorem.**  For an isothermal transformation at temperature
`T` between two condensed phases that are perfect crystals with nondegenerate
ground states, the entropy change `ΔS_T = S_A(T) - S_B(T)` tends to zero as
`T → 0⁺`.

**Nernst 热定理。** 对温度 `T` 下两个完美晶体（基态非简并）凝聚相之间的等温转变，
熵变 `ΔS_T = S_A(T) - S_B(T)` 在 `T → 0⁺` 时趋于零。 -/
theorem third_nernst_delta_entropy (C : PhysicalConstants)
    {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (A : Phase ι₁) (B : Phase ι₂)
    (hA : A.groundCount = 1) (hB : B.groundCount = 1) :
    Tendsto (fun T : ℝ => deltaEntropyAtTemperature C A B T) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
  have hA' := third_perfect_crystal_zero_entropy C A hA
  have hB' := third_perfect_crystal_zero_entropy C B hB
  have hsub := hA'.sub hB'
  simpa [deltaEntropyAtTemperature, sub_self] using hsub

/-- **Residual ground-state degeneracy gives positive limiting entropy.**  If
the ground-state manifold has degeneracy at least two, the limiting entropy
`k_B ln g₀` is strictly positive.

**基态剩余简并给出正的极限熵。** 若基态流形简并度至少为二，则极限熵 `k_B ln g₀`
严格为正。 -/
theorem third_residual_entropy_pos {ι : Type*} [Fintype ι]
    (C : PhysicalConstants) (P : Phase ι) (h2 : 2 ≤ P.groundCount) :
    0 < P.limitEntropy C := by
  have hg : (1 : ℝ) < P.groundCountR := by
    unfold Phase.groundCountR
    have : (2 : ℝ) ≤ (P.groundCount : ℝ) := by exact_mod_cast h2
    linarith
  exact mul_pos C.kB_pos (Real.log_pos hg)

/-- **Residual ground-state degeneracy violates the zero-entropy statement.**
With degeneracy at least two the limiting entropy is non-zero, so the
perfect-crystal zero-entropy statement does not hold for such a system.

**基态剩余简并使零熵表述失效。** 简并度至少为二时极限熵非零，因此完美晶体零熵表述
对此类体系不成立。 -/
theorem third_residual_entropy_ne_zero {ι : Type*} [Fintype ι]
    (C : PhysicalConstants) (P : Phase ι) (h2 : 2 ≤ P.groundCount) :
    P.limitEntropy C ≠ 0 :=
  ne_of_gt (third_residual_entropy_pos C P h2)

/-- The entropy is non-negative at every positive temperature, in the same
model in which the third-law limits are stated.

在陈述第三定律极限的同一模型中，任意正温度下熵非负。 -/
theorem third_entropy_nonneg {ι : Type*} [Fintype ι] (C : PhysicalConstants)
    (P : Phase ι) (T : ℝ) (hT : 0 < T) :
    0 ≤ P.entropyAt C (betaOfTemperature C T) :=
  P.entropyAt_nonneg _ (by
    unfold betaOfTemperature
    exact inv_pos.mpr (mul_pos C.kB_pos hT))

/-! ## Auxiliary sum identity
    辅助求和恒等式 -/

end THIRD
