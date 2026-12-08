/-
  ChemRelation — proofs for the relation between
  TH-000006 Jarzynski Equality and TH-000123 Boltzmann–Gibbs Statistical Entropy.

  The mathematical core is the canonical identity
  `S_G = k_B (log Z + β <E>)` for a unit-degeneracy canonical ensemble.
  On the left instance `β = 1`, this reads `S_G = k_B (log Z + U)`.
  Combining it with the left Jarzynski equality `exp(-ΔF) = <exp(-W)>`
  gives the free-energy/entropy decomposition `ΔF = ΔU - T ΔS` and the
  second-law inequality `ΔF ≤ <W>`.

  本文件包含全部技术引理：正则系综的 Shannon/Gibbs 熵恒等式、
  `F = U - T S_G`、Jarzynski 等式与熵分解的组合、Jensen 第二定律，
  以及具体二态见证的数值化引理。无 `sorry`、无自定义公理。
-/
import Definitions
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen

open scoped BigOperators

namespace ChemRelation

open ChemLean.Kernel

/-! ### Canonical entropy identities -/

/-- For a unit-degeneracy canonical ensemble, the Shannon entropy is
`log Z + β <E>`.

单位简并度正则系综的 Shannon 熵等于 `log Z + β <E>`。 -/
lemma shannonEntropy_canonical {ι : Type*} [Fintype ι]
    (E : DiscreteEnsemble ι) (hdeg : ∀ i, E.degeneracy i = 1) :
    Boltz.shannonEntropy E.prob =
      Real.log E.partitionFunction + E.beta * E.ensembleAverage E.energy := by
  have hZ : E.partitionFunction ≠ 0 := ne_of_gt E.partitionFunction_pos
  have hw : ∀ i, E.boltzmannWeight i = Real.exp (-(E.beta * E.energy i)) := by
    intro i
    unfold DiscreteEnsemble.boltzmannWeight
    rw [hdeg i, one_mul]
  have hlog : ∀ i, Real.log (E.prob i) =
      -(E.beta * E.energy i) - Real.log E.partitionFunction := by
    intro i
    unfold DiscreteEnsemble.prob
    rw [hw i, Real.log_div (ne_of_gt (Real.exp_pos _)) hZ, Real.log_exp]
  have hterm : ∀ i, Boltz.entropyTerm (E.prob i) =
      E.prob i * (E.beta * E.energy i + Real.log E.partitionFunction) := by
    intro i
    unfold Boltz.entropyTerm
    change -E.prob i * Real.log (E.prob i) =
      E.prob i * (E.beta * E.energy i + Real.log E.partitionFunction)
    rw [hlog i]
    ring
  unfold Boltz.shannonEntropy
  calc
    ∑ i, Boltz.entropyTerm (E.prob i)
        = ∑ i, E.prob i * (E.beta * E.energy i + Real.log E.partitionFunction) := by
          exact Finset.sum_congr rfl (fun i _ => hterm i)
    _ = E.beta * (∑ i, E.prob i * E.energy i) +
          Real.log E.partitionFunction * (∑ i, E.prob i) := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun i _ => by ring)
          · rw [mul_comm (Real.log E.partitionFunction) (∑ i, E.prob i),
                Finset.sum_mul]
    _ = Real.log E.partitionFunction + E.beta * E.ensembleAverage E.energy := by
          rw [E.sum_prob_eq_one]
          unfold DiscreteEnsemble.ensembleAverage
          ring

/-- Gibbs entropy of a unit-degeneracy canonical ensemble:
`S_G = k_B (log Z + β <E>)`.

单位简并度正则系综的 Gibbs 熵：`S_G = k_B (log Z + β <E>)`。 -/
lemma gibbsEntropy_canonical {ι : Type*} [Fintype ι]
    (kB : ℝ) (E : DiscreteEnsemble ι) (hdeg : ∀ i, E.degeneracy i = 1) :
    Boltz.gibbsEntropy kB E.prob =
      kB * (Real.log E.partitionFunction + E.beta * E.ensembleAverage E.energy) := by
  unfold Boltz.gibbsEntropy
  rw [shannonEntropy_canonical E hdeg]

/-! ### Canonical free energy and temperature -/

/-- The canonical identity `F = U - T S_G`.

正则恒等式 `F = U - T S_G`。 -/
lemma freeEnergy_eq_internalEnergy_sub_temperature_entropy {ι : Type*} [Fintype ι]
    (kB : ℝ) (hkB : kB ≠ 0) (E : DiscreteEnsemble ι)
    (hdeg : ∀ i, E.degeneracy i = 1) :
    freeEnergy E = internalEnergy E - temperature kB E * Boltz.gibbsEntropy kB E.prob := by
  have hβ : E.beta ≠ 0 := ne_of_gt E.beta_pos
  rw [gibbsEntropy_canonical kB E hdeg]
  unfold freeEnergy temperature internalEnergy
  field_simp [hkB, hβ]
  ring

lemma temperature_initial (kB : ℝ) :
    temperature kB Jarzynski.initial = 1 / kB := by
  unfold temperature
  have hbeta : Jarzynski.initial.beta = 1 := rfl
  rw [hbeta, mul_one]

lemma temperature_final (kB : ℝ) :
    temperature kB Jarzynski.final = 1 / kB := by
  unfold temperature
  have hbeta : Jarzynski.final.beta = 1 := rfl
  rw [hbeta, mul_one]

lemma freeEnergy_initial :
    freeEnergy Jarzynski.initial = -Real.log Jarzynski.initial.partitionFunction := by
  unfold freeEnergy
  have hbeta : Jarzynski.initial.beta = 1 := rfl
  rw [hbeta]
  simp

lemma freeEnergy_final :
    freeEnergy Jarzynski.final = -Real.log Jarzynski.final.partitionFunction := by
  unfold freeEnergy
  have hbeta : Jarzynski.final.beta = 1 := rfl
  rw [hbeta]
  simp

/-- The canonical bridge is fully discharged: every field is a definitional
identity or the elementary temperature/free-energy computation above.

正则桥被完全消解：每个字段都是定义恒等式或上面的初等温度/自由能计算。 -/
theorem canonicalBridge (kB : ℝ) (hkB : 0 < kB) : CanonicalBridge kB where
  hkB := hkB
  initial_beta := rfl
  final_beta := rfl
  initial_degeneracy := fun _ => rfl
  final_degeneracy := fun _ => rfl
  temperature_initial := ChemRelation.temperature_initial kB
  temperature_final := ChemRelation.temperature_final kB
  freeEnergy_initial := ChemRelation.freeEnergy_initial
  freeEnergy_final := ChemRelation.freeEnergy_final

/-! ### Jarzynski free energy and entropy decomposition -/

/-- The left `deltaF` is the difference of the canonical free energies.

左端 `deltaF` 等于两端正则自由能之差。 -/
lemma deltaF_eq_freeEnergyDifference :
    Jarzynski.deltaF = freeEnergy Jarzynski.final - freeEnergy Jarzynski.initial := by
  unfold Jarzynski.deltaF
  rw [freeEnergy_initial, freeEnergy_final]
  ring

/-- The composed identity `ΔF = ΔU - T ΔS` at `β = 1`, `T = 1/k_B`.

在 `β = 1`、`T = 1/k_B` 下的组合恒等式 `ΔF = ΔU - T ΔS`。 -/
lemma deltaF_eq_internalEnergy_sub_temperature_entropy (kB : ℝ) (hkB : 0 < kB) :
    Jarzynski.deltaF =
      (internalEnergy Jarzynski.final - internalEnergy Jarzynski.initial) -
        (1 / kB) * (Boltz.gibbsEntropy kB Jarzynski.final.prob -
          Boltz.gibbsEntropy kB Jarzynski.initial.prob) := by
  have hFi := freeEnergy_eq_internalEnergy_sub_temperature_entropy kB
    (ne_of_gt hkB) Jarzynski.initial (fun _ => rfl)
  have hFf := freeEnergy_eq_internalEnergy_sub_temperature_entropy kB
    (ne_of_gt hkB) Jarzynski.final (fun _ => rfl)
  rw [deltaF_eq_freeEnergyDifference, hFf, hFi, temperature_final, temperature_initial]
  ring

/-! ### Second law from Jensen -/

/-- Jensen: `exp(-<W>) ≤ <exp(-W)>`.

Jensen 不等式：`exp(-<W>) ≤ <exp(-W)>`。 -/
lemma exp_neg_meanWork_le_expWork :
    Real.exp (-meanWork) ≤ Jarzynski.expWork := by
  have h := convexOn_exp.map_sum_le
    (t := (Finset.univ : Finset Bool))
    (w := Jarzynski.initial.prob)
    (p := fun i => -Jarzynski.work i)
    (fun i _ => (Jarzynski.initial.prob_pos i).le)
    Jarzynski.initial.sum_prob_eq_one
    (fun i _ => Set.mem_univ _)
  have hbeta : Jarzynski.initial.beta = 1 := rfl
  simpa [hbeta, meanWork, Jarzynski.expWork, DiscreteEnsemble.ensembleAverage,
    smul_eq_mul] using h

/-- Jarzynski's equality implies the second law `ΔF ≤ <W>`.

Jarzynski 等式推出第二定律 `ΔF ≤ <W>`。 -/
lemma second_law : Jarzynski.deltaF ≤ meanWork := by
  have hmain : Real.exp (-Jarzynski.deltaF) = Jarzynski.expWork := by
    simpa [Jarzynski.initial, Jarzynski.ensemble] using
      (Jarzynski.two_state_equality).1
  have h := exp_neg_meanWork_le_expWork
  rw [← hmain] at h
  have h' := Real.exp_le_exp.mp h
  linarith

/-! ### Concrete values and non-vacuity -/

/-- The left exponential work average has the declared closed value.

左端指数功平均的声明闭式值。 -/
lemma expWork_value :
    Jarzynski.expWork = (1 + Real.exp (-2)) / (1 + Real.exp (-1)) :=
  (Jarzynski.two_state_equality).2

/-- The mean work has the closed value `(2 - e^{-1}) / (1 + e^{-1})`.

平均功的闭式值 `(2 - e^{-1}) / (1 + e^{-1})`。 -/
lemma meanWork_value :
    meanWork = (2 - Real.exp (-1)) / (1 + Real.exp (-1)) := by
  unfold meanWork DiscreteEnsemble.ensembleAverage Jarzynski.work
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_true, ite_false]
  rw [Jarzynski.probability_values.1, Jarzynski.probability_values.2,
    Jarzynski.partition_values.1]
  field_simp
  ring

/-- `0 < exp(-1) < 1`. -/
lemma exp_neg_one_lt_one : Real.exp (-1) < 1 := by
  have h : Real.exp (-1) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (by norm_num)
  simpa only [Real.exp_zero] using h

/-- The left initial distribution is not the uniform distribution: the
`true` branch carries probability `e^{-1}/(1+e^{-1}) ≠ 1/2`.

左端初始分布不是均匀分布：`true` 分支的概率为
`e^{-1}/(1+e^{-1}) ≠ 1/2`。 -/
lemma initial_prob_true_ne_half :
    Jarzynski.initial.prob true ≠ (2 : ℝ)⁻¹ := by
  rw [Jarzynski.probability_values.2, Jarzynski.partition_values.1]
  have hZ : (0 : ℝ) < 1 + Real.exp (-1) := by positivity
  intro h
  have h2 : 2 * Real.exp (-1) = 1 + Real.exp (-1) := by
    field_simp [hZ.ne'] at h
    linarith
  have hlt := exp_neg_one_lt_one
  linarith

lemma initial_ne_uniform :
    Jarzynski.initial.prob ≠ Boltz.uniformDist Bool := by
  intro h
  have hhalf : Jarzynski.initial.prob true = (2 : ℝ)⁻¹ := by
    rw [h]
    simp [Boltz.uniformDist]
  exact initial_prob_true_ne_half hhalf

/-- The right maximum-entropy bound is strict on the left initial canonical
state, because that state is not uniform.

由于左端初始正则态不是均匀分布，右端最大熵界在该态上严格成立。 -/
lemma initial_entropy_lt_boltzmann (kB : ℝ) (hkB : 0 < kB) :
    Boltz.gibbsEntropy kB Jarzynski.initial.prob <
      Boltz.boltzmannEntropy kB (Fintype.card Bool) := by
  refine Boltz.gibbsEntropy_lt_boltzmann hkB Jarzynski.initial.prob
    (fun i => (Jarzynski.initial.prob_pos i).le)
    Jarzynski.initial.sum_prob_eq_one ?_
  refine ⟨true, ?_⟩
  have hstate : (Boltz.stateCount Bool)⁻¹ = (2 : ℝ)⁻¹ := by
    simp [Boltz.stateCount]
  rw [hstate]
  exact initial_prob_true_ne_half

/-- `expWork > 0`. -/
lemma expWork_pos : 0 < Jarzynski.expWork := by
  have hmain : Real.exp (-Jarzynski.deltaF) = Jarzynski.expWork := by
    simpa [Jarzynski.initial, Jarzynski.ensemble] using
      (Jarzynski.two_state_equality).1
  rw [← hmain]
  exact Real.exp_pos _

/-- `meanWork > 0`. -/
lemma meanWork_pos : 0 < meanWork := by
  rw [meanWork_value]
  apply div_pos
  · linarith [exp_neg_one_lt_one]
  · positivity

/-! ### Label-swap boundary: entropy is label-invariant, work is not -/

/-- The right Gibbs entropy is invariant under swapping the two microstate
labels.

右端 Gibbs 熵在两个微观态标签互换下不变。 -/
lemma gibbsEntropy_swap (kB : ℝ) (p : Bool → ℝ) :
    Boltz.gibbsEntropy kB (fun i => p (Equiv.swap false true i)) =
      Boltz.gibbsEntropy kB p := by
  unfold Boltz.gibbsEntropy Boltz.shannonEntropy
  congr 1
  exact Equiv.sum_comp (Equiv.swap false true) (fun i => Boltz.entropyTerm (p i))

/-- The left exponential work average at the initial distribution is the left
card's `Jarzynski.expWork`.

初始分布处的左端指数功平均就是左端卡片的 `Jarzynski.expWork`。 -/
lemma expWorkOf_initial :
    expWorkOf Jarzynski.initial.prob = Jarzynski.expWork := by
  unfold expWorkOf Jarzynski.expWork DiscreteEnsemble.ensembleAverage
  have hbeta : Jarzynski.initial.beta = 1 := rfl
  simp [hbeta]

lemma prob_true_ne_false :
    Jarzynski.initial.prob true ≠ Jarzynski.initial.prob false := by
  rw [Jarzynski.probability_values.1, Jarzynski.probability_values.2,
    Jarzynski.partition_values.1]
  have hZ : (0 : ℝ) < 1 + Real.exp (-1) := by positivity
  intro h
  have h1 : Real.exp (-1) = 1 := by
    field_simp [hZ.ne'] at h
    linarith
  have hlt := exp_neg_one_lt_one
  linarith

/-- Swapping the two probabilities while keeping the left work labels fixed
changes the exponential work average, because the two populations differ and
the two work branches differ.

保持左端功标签不变而互换两个概率会改变指数功平均：两个概率不相等，两个功
分支也不相等。 -/
lemma expWorkOf_swap_ne :
    expWorkOf (fun i => Jarzynski.initial.prob (Equiv.swap false true i)) ≠
      expWorkOf Jarzynski.initial.prob := by
  unfold expWorkOf Jarzynski.work
  rw [Fintype.sum_bool, Fintype.sum_bool]
  change Jarzynski.initial.prob false * Real.exp 1 +
      Jarzynski.initial.prob true * Real.exp (-2) ≠
    Jarzynski.initial.prob true * Real.exp 1 +
      Jarzynski.initial.prob false * Real.exp (-2)
  intro h
  have hp : Jarzynski.initial.prob true ≠ Jarzynski.initial.prob false :=
    prob_true_ne_false
  have he : Real.exp (-2) ≠ Real.exp 1 := by
    intro heq
    have hlt : Real.exp (-2) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith
  have h' : (Jarzynski.initial.prob true - Jarzynski.initial.prob false) *
      (Real.exp (-2) - Real.exp 1) = 0 := by
    nlinarith [h]
  rcases mul_eq_zero.mp h' with h0 | h0
  · exact hp (sub_eq_zero.mp h0)
  · exact he (sub_eq_zero.mp h0)

end ChemRelation
