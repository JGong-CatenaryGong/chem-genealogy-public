import Statements
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# ChemRelation — proofs

Proofs of the conditional-composition result `ChemRelation.Result`, the
boundary/consistency statement, and the concrete two-state witness.

主结果 `ChemRelation.Result`、边界/一致性陈述与具体二态见证的证明。
-/

open MeasureTheory
open scoped BigOperators

namespace ChemRelation

section DiscreteBasic

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Finite-sum form of the discrete partition function. -/
lemma discretePartition_eq_sum (E V : ι → ℝ) (β p : ℝ) :
    discretePartition (ι := ι) E V β p =
      ∑ i, Real.exp (-(β * discreteEnthalpy E V p i)) := by
  unfold discretePartition NPT.nptZ NPT.nptWeight discreteMeasure discreteEnthalpy
  rw [integral_count]

/-- Finite-sum form of the first unnormalized moment integral. -/
lemma discreteNptM1_eq_sum (E V : ι → ℝ) (β p : ℝ) :
    NPT.nptM1 (discreteMeasure (ι := ι)) E V β p =
      ∑ i, discreteEnthalpy E V p i * Real.exp (-(β * discreteEnthalpy E V p i)) := by
  unfold NPT.nptM1 NPT.nptWeight discreteMeasure discreteEnthalpy
  rw [integral_count]

/-- Finite-sum form of the second unnormalized moment integral. -/
lemma discreteNptM2_eq_sum (E V : ι → ℝ) (β p : ℝ) :
    NPT.nptM2 (discreteMeasure (ι := ι)) E V β p =
      ∑ i, (discreteEnthalpy E V p i) ^ 2 * Real.exp (-(β * discreteEnthalpy E V p i)) := by
  unfold NPT.nptM2 NPT.nptWeight discreteMeasure discreteEnthalpy
  rw [integral_count]

/-- The discrete partition function is strictly positive on a nonempty state
space. -/
lemma discretePartition_pos [Nonempty ι] (E V : ι → ℝ) (β p : ℝ) :
    0 < discretePartition (ι := ι) E V β p := by
  rw [discretePartition_eq_sum]
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty

/-- The normalized discrete Boltzmann weight is nonnegative. -/
lemma discreteBoltzProb_nonneg [Nonempty ι] (E V : ι → ℝ) (β p : ℝ) (i : ι) :
    0 ≤ discreteBoltzProb E V β p i := by
  unfold discreteBoltzProb NPT.nptWeight
  exact div_nonneg (Real.exp_pos _).le (discretePartition_pos E V β p).le

/-- The normalized discrete Boltzmann weight is strictly positive. -/
lemma discreteBoltzProb_pos [Nonempty ι] (E V : ι → ℝ) (β p : ℝ) (i : ι) :
    0 < discreteBoltzProb E V β p i := by
  unfold discreteBoltzProb NPT.nptWeight
  exact div_pos (Real.exp_pos _) (discretePartition_pos E V β p)

/-- The normalized discrete Boltzmann weight sums to one. -/
lemma discreteBoltzProb_sum [Nonempty ι] (E V : ι → ℝ) (β p : ℝ) :
    ∑ i, discreteBoltzProb E V β p i = 1 := by
  have hnum : (∑ i, NPT.nptWeight E V β p i) = discretePartition (ι := ι) E V β p := by
    rw [discretePartition_eq_sum]
    rfl
  unfold discreteBoltzProb
  rw [← Finset.sum_div, hnum]
  exact div_self (ne_of_gt (discretePartition_pos E V β p))

/-- The first moment of the normalized discrete Boltzmann weight is the
right-hand mean enthalpy `NPT.nptMeanH` at the finite-discrete instantiation. -/
lemma discreteBoltzProb_mean_enthalpy [Nonempty ι] (E V : ι → ℝ) (β p : ℝ) :
    (∑ i, discreteBoltzProb E V β p i * discreteEnthalpy E V p i) =
      NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p := by
  have hZ : NPT.nptZ (discreteMeasure (ι := ι)) E V β p =
      discretePartition (ι := ι) E V β p := rfl
  have hm1 : NPT.nptM1 (discreteMeasure (ι := ι)) E V β p =
      ∑ i, NPT.nptWeight E V β p i * discreteEnthalpy E V p i := by
    rw [discreteNptM1_eq_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [show NPT.nptWeight E V β p i =
        Real.exp (-(β * discreteEnthalpy E V p i)) from rfl]
    ring
  have hdiv : (∑ i, discreteBoltzProb E V β p i * discreteEnthalpy E V p i) =
      (∑ i, NPT.nptWeight E V β p i * discreteEnthalpy E V p i) /
        discretePartition (ι := ι) E V β p := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    unfold discreteBoltzProb
    ring
  unfold NPT.nptMeanH
  rw [hZ, hm1, ← hdiv]

/-- Pointwise entropy identity for the normalized discrete Boltzmann weight. -/
lemma entropyTerm_discreteBoltzProb [Nonempty ι] (E V : ι → ℝ) (β p : ℝ) (i : ι) :
    Boltz.entropyTerm (discreteBoltzProb E V β p i) =
      discreteBoltzProb E V β p i *
        (β * discreteEnthalpy E V p i + Real.log (discretePartition E V β p)) := by
  have hZpos : 0 < discretePartition (ι := ι) E V β p := discretePartition_pos E V β p
  have hwpos : 0 < NPT.nptWeight E V β p i := Real.exp_pos _
  unfold discreteBoltzProb Boltz.entropyTerm
  rw [Real.negMulLog_def]
  simp only
  rw [Real.log_div (ne_of_gt hwpos) (ne_of_gt hZpos)]
  rw [show NPT.nptWeight E V β p i =
      Real.exp (-(β * discreteEnthalpy E V p i)) from rfl]
  rw [Real.log_exp]
  ring

/-- **Entropy–free-energy identity (finite discrete canonical ensemble):**
the left-hand Gibbs entropy of the normalized right-hand Boltzmann weight is
`kB * (ln Δ_N + β ⟨H⟩)`.

**熵—自由能恒等式（有限离散正则系综）：** 右端归一化 Boltzmann 权重的左端
Gibbs 熵等于 `kB * (ln Δ_N + β ⟨H⟩)`。 -/
lemma shannonEntropy_discreteBoltzProb [Nonempty ι] (E V : ι → ℝ) (β p : ℝ) :
    Boltz.shannonEntropy (discreteBoltzProb E V β p) =
      NPT.nptLogZ (discreteMeasure (ι := ι)) E V p β +
        β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p := by
  have hlogZ : NPT.nptLogZ (discreteMeasure (ι := ι)) E V p β =
      Real.log (discretePartition (ι := ι) E V β p) := rfl
  unfold Boltz.shannonEntropy
  calc ∑ i, Boltz.entropyTerm (discreteBoltzProb E V β p i)
      = ∑ i, discreteBoltzProb E V β p i *
          (β * discreteEnthalpy E V p i + Real.log (discretePartition E V β p)) :=
        Finset.sum_congr rfl fun i _ => entropyTerm_discreteBoltzProb E V β p i
    _ = β * (∑ i, discreteBoltzProb E V β p i * discreteEnthalpy E V p i) +
          Real.log (discretePartition E V β p) *
            (∑ i, discreteBoltzProb E V β p i) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ = β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p +
          Real.log (discretePartition E V β p) := by
        rw [discreteBoltzProb_mean_enthalpy, discreteBoltzProb_sum]
        ring
    _ = NPT.nptLogZ (discreteMeasure (ι := ι)) E V p β +
          β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p := by
        rw [hlogZ]
        ring

/-- **Entropy–free-energy identity in Gibbs units.** -/
lemma gibbsEntropy_discreteBoltzProb [Nonempty ι] (E V : ι → ℝ) (β p kB : ℝ) :
    Boltz.gibbsEntropy kB (discreteBoltzProb E V β p) =
      kB * (NPT.nptLogZ (discreteMeasure (ι := ι)) E V p β +
        β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p) := by
  unfold Boltz.gibbsEntropy
  rw [shannonEntropy_discreteBoltzProb]

/-- **Variational (maximum-entropy) principle for the finite discrete
Boltzmann ensemble.**  Among all normalized distributions `r` on the finite
microstate space with the same mean enthalpy as the Boltzmann weight
`q = discreteBoltzProb`, the Gibbs entropy is maximized at `q`, uniquely.

**有限离散 Boltzmann 系综的变分（最大熵）原理。** 在与 Boltzmann 权重
`q = discreteBoltzProb` 具有相同平均焓的所有归一化分布 `r` 中，Gibbs 熵在 `q` 处
取最大值且最大点唯一。 -/
theorem discrete_gibbsEntropy_variational [Nonempty ι]
    (E V : ι → ℝ) (β p kB : ℝ) (_hβ : 0 < β) (hkB : 0 < kB)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i) (hsum : ∑ i, r i = 1)
    (hmean : ∑ i, r i * discreteEnthalpy E V p i =
      NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p) :
    Boltz.gibbsEntropy kB r ≤ Boltz.gibbsEntropy kB (discreteBoltzProb E V β p) ∧
      (Boltz.gibbsEntropy kB r =
        Boltz.gibbsEntropy kB (discreteBoltzProb E V β p) ↔
        r = discreteBoltzProb E V β p) := by
  set q : ι → ℝ := discreteBoltzProb E V β p with hqdef
  set H : ι → ℝ := discreteEnthalpy E V p with hHdef
  set Z : ℝ := discretePartition (ι := ι) E V β p with hZdef
  have hZpos : 0 < Z := discretePartition_pos E V β p
  have hqpos : ∀ i, 0 < q i := fun i => discreteBoltzProb_pos E V β p i
  have hqsum : ∑ i, q i = 1 := discreteBoltzProb_sum E V β p
  have hqterm : ∀ i, Boltz.entropyTerm (q i) = q i * (β * H i + Real.log Z) :=
    fun i => entropyTerm_discreteBoltzProb E V β p i
  -- ratio `x i = r i / q i`
  set x : ι → ℝ := fun i => r i / q i with hxdef
  have hxnn : ∀ i, 0 ≤ x i := by
    intro i
    exact div_nonneg (hr i) (hqpos i).le
  have hxmul : ∀ i, q i * x i = r i := by
    intro i
    simp only [hxdef]
    field_simp [(ne_of_gt (hqpos i))]
  -- pointwise decomposition via `entropyTerm_mul`
  have hstep : ∀ i, Boltz.entropyTerm (r i) =
      x i * Boltz.entropyTerm (q i) + q i * Boltz.entropyTerm (x i) := by
    intro i
    have h := Boltz.entropyTerm_mul (q i) (x i)
    rwa [hxmul i] at h
  -- first sum: equals `β⟨H⟩_r + log Z`
  have hfirst : (∑ i, x i * Boltz.entropyTerm (q i)) =
      β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p + Real.log Z := by
    calc ∑ i, x i * Boltz.entropyTerm (q i)
        = ∑ i, r i * (β * H i + Real.log Z) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [hqterm i]
          have hqne : q i ≠ 0 := ne_of_gt (hqpos i)
          simp only [hxdef]
          field_simp [hqne]
      _ = β * (∑ i, r i * H i) + Real.log Z * (∑ i, r i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p + Real.log Z := by
          rw [hmean, hsum]
          ring
  -- Gibbs bound on the ratio terms
  have hzero_sum : (∑ i, q i * (1 - x i)) = 0 := by
    have h1 : ∀ i, q i * (1 - x i) = q i - r i := by
      intro i
      rw [mul_sub, mul_one, hxmul i]
    calc ∑ i, q i * (1 - x i)
        = ∑ i, (q i - r i) := Finset.sum_congr rfl fun i _ => h1 i
      _ = (∑ i, q i) - ∑ i, r i := by
          simpa using (Finset.sum_sub_distrib (s := Finset.univ) (f := q) (g := r))
      _ = 0 := by rw [hqsum, hsum]; ring
  have hbound : (∑ i, q i * Boltz.entropyTerm (x i)) ≤ 0 := by
    have hle : (∑ i, q i * Boltz.entropyTerm (x i)) ≤
        ∑ i, q i * (1 - x i) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left
        (Boltz.entropyTerm_le_one_sub_self (hxnn i)) (hqpos i).le
    linarith
  -- entropy of q in terms of the mean enthalpy and log Z
  have hq_entropy : (∑ i, Boltz.entropyTerm (q i)) =
      β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p + Real.log Z := by
    calc ∑ i, Boltz.entropyTerm (q i)
        = ∑ i, q i * (β * H i + Real.log Z) :=
          Finset.sum_congr rfl fun i _ => hqterm i
      _ = β * (∑ i, q i * H i) + Real.log Z * (∑ i, q i) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ = β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p + Real.log Z := by
          rw [show (∑ i, q i * H i) = NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p
            from discreteBoltzProb_mean_enthalpy E V β p, hqsum]
          ring
  -- sum the pointwise decomposition
  have hsum_step : (∑ i, Boltz.entropyTerm (r i)) =
      (∑ i, x i * Boltz.entropyTerm (q i)) +
        ∑ i, q i * Boltz.entropyTerm (x i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hstep i
  have hr_le : (∑ i, Boltz.entropyTerm (r i)) ≤
      β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p + Real.log Z := by
    rw [hsum_step, hfirst]
    linarith
  have hSq : Boltz.shannonEntropy (discreteBoltzProb E V β p) =
      β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p + Real.log Z := by
    have h := shannonEntropy_discreteBoltzProb (ι := ι) E V β p
    -- `NPT.nptLogZ ... = Real.log Z` definitionally
    have hlog : NPT.nptLogZ (discreteMeasure (ι := ι)) E V p β = Real.log Z := rfl
    rw [h, hlog]
    ring
  refine ⟨?_, ?_⟩
  · unfold Boltz.gibbsEntropy
    exact mul_le_mul_of_nonneg_left (by rw [hSq]; exact hr_le) hkB.le
  · constructor
    · intro heq
      have hS_eq : Boltz.shannonEntropy r = Boltz.shannonEntropy (discreteBoltzProb E V β p) := by
        have heq' := heq
        unfold Boltz.gibbsEntropy at heq'
        exact mul_left_cancel₀ (ne_of_gt hkB) heq'
      have hSr : (∑ i, Boltz.entropyTerm (r i)) =
          β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p + Real.log Z := by
        rw [← hSq]
        exact hS_eq
      -- hence the ratio-entropy sum vanishes
      have hzero2 : (∑ i, q i * Boltz.entropyTerm (x i)) = 0 := by
        have h1 : (∑ i, Boltz.entropyTerm (r i)) =
            (β * NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p + Real.log Z) +
              ∑ i, q i * Boltz.entropyTerm (x i) := by
          rw [hsum_step, hfirst]
        linarith
      -- each Gibbs slack vanishes
      have hslack_nonneg : ∀ i ∈ (Finset.univ : Finset ι),
          0 ≤ q i * ((1 - x i) - Boltz.entropyTerm (x i)) := by
        intro i _
        exact mul_nonneg (hqpos i).le
          (sub_nonneg.mpr (Boltz.entropyTerm_le_one_sub_self (hxnn i)))
      have hslack_zero :
          (∑ i, q i * ((1 - x i) - Boltz.entropyTerm (x i))) = 0 := by
        have hsplit : (∑ i, q i * ((1 - x i) - Boltz.entropyTerm (x i))) =
            (∑ i, q i * (1 - x i)) - ∑ i, q i * Boltz.entropyTerm (x i) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          ring
        rw [hsplit, hzero_sum, hzero2]
        ring
      have hall := (Finset.sum_eq_zero_iff_of_nonneg hslack_nonneg).mp hslack_zero
      funext i
      have hi := hall i (Finset.mem_univ i)
      have hxi : x i = 1 := by
        have hsub : (1 - x i) - Boltz.entropyTerm (x i) = 0 :=
          (mul_eq_zero.mp hi).resolve_left (ne_of_gt (hqpos i))
        have hent : Boltz.entropyTerm (x i) = 1 - x i := by linarith
        exact (Boltz.entropyTerm_eq_one_sub_self_iff (hxnn i)).mp hent
      have hrq : r i / q i = 1 := hxi
      exact (div_eq_one_iff_eq (ne_of_gt (hqpos i))).mp hrq
    · intro h
      rw [h]

end DiscreteBasic

section DerivativeHelpers

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Every real function on a finite type is integrable for the counting
measure. -/
lemma integrable_discreteMeasure (f : ι → ℝ) :
    Integrable f (discreteMeasure (ι := ι)) := by
  change Integrable f (Measure.count : Measure ι)
  haveI : Finite ι := Finite.of_fintype ι
  refine Integrable.of_bound (measurable_of_finite f).aestronglyMeasurable
    (∑ i, |f i|) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun i _ => abs_nonneg (f i)) (Finset.mem_univ x)

/-- Derivative of the discrete partition function with respect to `β`. -/
lemma hasDerivAt_discreteNptZ (E V : ι → ℝ) (b p : ℝ) :
    HasDerivAt (fun b' => NPT.nptZ (discreteMeasure (ι := ι)) E V b' p)
      (-(NPT.nptM1 (discreteMeasure (ι := ι)) E V b p)) b := by
  have hfun : (fun b' => NPT.nptZ (discreteMeasure (ι := ι)) E V b' p) =
      fun b' => ∑ i, Real.exp (-(b' * discreteEnthalpy E V p i)) := by
    funext b'
    exact discretePartition_eq_sum (ι := ι) E V b' p
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun b' : ℝ => Real.exp (-(b' * discreteEnthalpy E V p i)))
        (Real.exp (-(b * discreteEnthalpy E V p i)) *
          (-(discreteEnthalpy E V p i))) b := by
    intro i _
    have hlin : HasDerivAt (fun b' : ℝ => -(b' * discreteEnthalpy E V p i))
        (-(discreteEnthalpy E V p i)) b := by
      have h1 : HasDerivAt (fun b' : ℝ => b' * discreteEnthalpy E V p i)
          (discreteEnthalpy E V p i) b := by
        simpa using (hasDerivAt_id b).mul_const (discreteEnthalpy E V p i)
      exact h1.neg
    exact hlin.exp
  have hsum := HasDerivAt.fun_sum hterm
  have hderiv : (∑ i ∈ (Finset.univ : Finset ι),
      Real.exp (-(b * discreteEnthalpy E V p i)) *
        (-(discreteEnthalpy E V p i))) =
      -(NPT.nptM1 (discreteMeasure (ι := ι)) E V b p) := by
    rw [discreteNptM1_eq_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfun]
  rw [hderiv] at hsum
  exact hsum

/-- Derivative of the first unnormalized moment with respect to `β`. -/
lemma hasDerivAt_discreteNptM1 (E V : ι → ℝ) (b p : ℝ) :
    HasDerivAt (fun b' => NPT.nptM1 (discreteMeasure (ι := ι)) E V b' p)
      (-(NPT.nptM2 (discreteMeasure (ι := ι)) E V b p)) b := by
  have hfun : (fun b' => NPT.nptM1 (discreteMeasure (ι := ι)) E V b' p) =
      fun b' => ∑ i, discreteEnthalpy E V p i *
        Real.exp (-(b' * discreteEnthalpy E V p i)) := by
    funext b'
    exact discreteNptM1_eq_sum (ι := ι) E V b' p
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun b' : ℝ => discreteEnthalpy E V p i *
          Real.exp (-(b' * discreteEnthalpy E V p i)))
        (discreteEnthalpy E V p i *
          (Real.exp (-(b * discreteEnthalpy E V p i)) *
            (-(discreteEnthalpy E V p i)))) b := by
    intro i _
    have hlin : HasDerivAt (fun b' : ℝ => -(b' * discreteEnthalpy E V p i))
        (-(discreteEnthalpy E V p i)) b := by
      have h1 : HasDerivAt (fun b' : ℝ => b' * discreteEnthalpy E V p i)
          (discreteEnthalpy E V p i) b := by
        simpa using (hasDerivAt_id b).mul_const (discreteEnthalpy E V p i)
      exact h1.neg
    exact hlin.exp.const_mul (discreteEnthalpy E V p i)
  have hsum := HasDerivAt.fun_sum hterm
  have hderiv : (∑ i ∈ (Finset.univ : Finset ι),
      discreteEnthalpy E V p i *
        (Real.exp (-(b * discreteEnthalpy E V p i)) *
          (-(discreteEnthalpy E V p i)))) =
      -(NPT.nptM2 (discreteMeasure (ι := ι)) E V b p) := by
    rw [discreteNptM2_eq_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hfun]
  rw [hderiv] at hsum
  exact hsum

end DerivativeHelpers

section ResponseAndResult

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- **Right-hand response on the finite discrete ensemble.**  The right
artifact's general-ensemble response theorem `NPT.general_ensemble_response`
instantiates unconditionally on a finite discrete state space (with counting
measure), because finite sums are automatically integrable and differentiable
under the sum.

右端有限离散系综上的响应恒等式：`NPT.general_ensemble_response` 在有限离散状态空间
（计数测度）上无条件实例化（有限和自动可积且可逐项求导）。 -/
theorem discrete_general_ensemble_response [Nonempty ι]
    (E V : ι → ℝ) (β p : ℝ) :
    NPT.nptMeanH (discreteMeasure (ι := ι)) E V β p =
      -deriv (fun b => NPT.nptLogZ (discreteMeasure (ι := ι)) E V p b) β ∧
    NPT.nptVarH (discreteMeasure (ι := ι)) E V β p =
      deriv (fun b => deriv (fun b' =>
        NPT.nptLogZ (discreteMeasure (ι := ι)) E V p b') b) β ∧
    0 ≤ NPT.nptVarH (discreteMeasure (ι := ι)) E V β p := by
  have h := NPT.general_ensemble_response
    (μ := discreteMeasure (ι := ι)) (E := E) (V := V) (β := β) (p := p)
    (s := Set.univ)
    (by simp)
    isOpen_univ
    (fun b _ => discretePartition_pos E V b p)
    (fun b _ => hasDerivAt_discreteNptZ E V b p)
    (hasDerivAt_discreteNptM1 E V β p)
    (integrable_discreteMeasure (fun ω => NPT.nptWeight E V β p ω))
    (integrable_discreteMeasure (fun ω =>
      NPT.microEnthalpy p (V ω) (E ω) * NPT.nptWeight E V β p ω))
    (integrable_discreteMeasure (fun ω =>
      (NPT.microEnthalpy p (V ω) (E ω)) ^ 2 * NPT.nptWeight E V β p ω))
  exact h

/-- **Thermodynamic form of the entropy–free-energy identity.**  Using the
right-hand response identity `⟨H⟩ = -∂β ln Z`, the Gibbs entropy of the
discrete Boltzmann weight equals `kB * (ln Z - β ∂β ln Z)`.

熵—自由能恒等式的热力学形式：结合右端响应恒等式 `⟨H⟩ = -∂β ln Z`，
离散 Boltzmann 权重的 Gibbs 熵等于 `kB * (ln Z - β ∂β ln Z)`。 -/
lemma gibbsEntropy_discreteBoltzProb_eq_logZ_sub [Nonempty ι]
    (E V : ι → ℝ) (β p kB : ℝ) :
    Boltz.gibbsEntropy kB (discreteBoltzProb E V β p) =
      kB * (NPT.nptLogZ (discreteMeasure (ι := ι)) E V p β -
        β * deriv (fun b => NPT.nptLogZ (discreteMeasure (ι := ι)) E V p b) β) := by
  rw [gibbsEntropy_discreteBoltzProb]
  have hmean := (discrete_general_ensemble_response (ι := ι) E V β p).1
  rw [hmean]
  ring

/-- **Primary theorem `ChemRelation.Result` — conditional composition of
TH-000123 and TH-000266 on the finite discrete Boltzmann ensemble.** -/
theorem Result : ResultStatement := by
  intro ι hFintype hNonempty hMeas hSingle E V β p kB hbridge
  obtain ⟨hβ, hkB⟩ := hbridge
  have hresp := discrete_general_ensemble_response (ι := ι) E V β p
  refine ⟨?_, ?_, ?_, ?_, hresp.1, hresp.2.1, hresp.2.2⟩
  · intro i
    exact discreteBoltzProb_nonneg E V β p i
  · exact discreteBoltzProb_sum E V β p
  · exact gibbsEntropy_discreteBoltzProb (ι := ι) E V β p kB
  · intro r hr hsum hmean
    exact discrete_gibbsEntropy_variational (ι := ι) E V β p kB hβ hkB r hr hsum hmean

/-- **Boundary/consistency theorem.**  Constant enthalpy recovers the uniform
maximizer and the Boltzmann entropy; non-constant enthalpy forces strict
submaximality. -/
theorem boundary : BoundaryStatement := by
  intro ι hFintype hNonempty hMeas hSingle E V β p kB hβ hkB
  classical
  constructor
  · intro hconst
    set c : ℝ := discreteEnthalpy E V p (Classical.arbitrary ι) with hc
    have hH : ∀ i, discreteEnthalpy E V p i = c :=
      fun i => hconst i (Classical.arbitrary ι)
    have hcardpos : 0 < (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hexp_pos : 0 < Real.exp (-(β * c)) := Real.exp_pos _
    have hZ : discretePartition (ι := ι) E V β p =
        (Fintype.card ι : ℝ) * Real.exp (-(β * c)) := by
      rw [discretePartition_eq_sum]
      calc ∑ i, Real.exp (-(β * discreteEnthalpy E V p i))
          = ∑ _i : ι, Real.exp (-(β * c)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [hH i]
        _ = (Fintype.card ι : ℝ) * Real.exp (-(β * c)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hq : ∀ i, discreteBoltzProb E V β p i = (Fintype.card ι : ℝ)⁻¹ := by
      intro i
      unfold discreteBoltzProb
      rw [show NPT.nptWeight E V β p i =
          Real.exp (-(β * discreteEnthalpy E V p i)) from rfl, hH i, hZ]
      field_simp [ne_of_gt hcardpos, ne_of_gt hexp_pos]
    have hqfun : discreteBoltzProb E V β p = Boltz.uniformDist ι := by
      funext i
      rw [hq i]
      rfl
    refine ⟨hqfun, ?_⟩
    rw [hqfun]
    exact Boltz.gibbsEntropy_uniform kB
  · intro hnc
    have hq_nonneg : ∀ i, 0 ≤ discreteBoltzProb E V β p i :=
      fun i => discreteBoltzProb_nonneg E V β p i
    have hqsum : ∑ i, discreteBoltzProb E V β p i = 1 :=
      discreteBoltzProb_sum E V β p
    have hne : ∃ i, discreteBoltzProb E V β p i ≠ (Boltz.stateCount ι)⁻¹ := by
      by_contra h
      push_neg at h
      obtain ⟨i, j, hij⟩ := hnc
      have hqij : discreteBoltzProb E V β p i = discreteBoltzProb E V β p j := by
        rw [h i, h j]
      have hZpos : 0 < discretePartition (ι := ι) E V β p :=
        discretePartition_pos E V β p
      have hw : NPT.nptWeight E V β p i = NPT.nptWeight E V β p j := by
        have h1 := congrArg (fun x : ℝ => x * discretePartition (ι := ι) E V β p) hqij
        unfold discreteBoltzProb at h1
        field_simp [ne_of_gt hZpos] at h1
        exact h1
      have hexp_eq : Real.exp (-(β * discreteEnthalpy E V p i)) =
          Real.exp (-(β * discreteEnthalpy E V p j)) := hw
      have harg := Real.exp_injective hexp_eq
      have hmul : β * discreteEnthalpy E V p i = β * discreteEnthalpy E V p j := by
        have := congrArg Neg.neg harg
        simpa using this
      exact hij (mul_left_cancel₀ (ne_of_gt hβ) hmul)
    exact Boltz.gibbsEntropy_lt_boltzmann hkB (discreteBoltzProb E V β p)
      hq_nonneg hqsum hne

end ResponseAndResult


section Witness

lemma witnessPartition :
    discretePartition (ι := Fin 2) witnessE witnessV 1 0 = 3 / 2 := by
  rw [discretePartition_eq_sum, Fin.sum_univ_two]
  have h0 : discreteEnthalpy witnessE witnessV 0 0 = 0 := by
    simp [discreteEnthalpy, NPT.microEnthalpy, witnessE, witnessV]
  have h1 : discreteEnthalpy witnessE witnessV 0 1 = Real.log 2 := by
    simp [discreteEnthalpy, NPT.microEnthalpy, witnessE, witnessV]
  rw [h0, h1]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  rw [show -(1 * Real.log 2) = -Real.log 2 by ring]
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

lemma witnessBoltzProb :
    discreteBoltzProb (ι := Fin 2) witnessE witnessV 1 0 = ![2 / 3, 1 / 3] := by
  funext i
  fin_cases i
  · change discreteBoltzProb (ι := Fin 2) witnessE witnessV 1 0 (0 : Fin 2) = 2 / 3
    unfold discreteBoltzProb
    rw [show NPT.nptWeight witnessE witnessV 1 0 0 =
      Real.exp (-(1 * discreteEnthalpy witnessE witnessV 0 0)) from rfl]
    have h0 : discreteEnthalpy witnessE witnessV 0 0 = 0 := by
      simp [discreteEnthalpy, NPT.microEnthalpy, witnessE, witnessV]
    rw [h0, witnessPartition]
    norm_num
  · change discreteBoltzProb (ι := Fin 2) witnessE witnessV 1 0 (1 : Fin 2) = 1 / 3
    unfold discreteBoltzProb
    rw [show NPT.nptWeight witnessE witnessV 1 0 1 =
      Real.exp (-(1 * discreteEnthalpy witnessE witnessV 0 1)) from rfl]
    have h1 : discreteEnthalpy witnessE witnessV 0 1 = Real.log 2 := by
      simp [discreteEnthalpy, NPT.microEnthalpy, witnessE, witnessV]
    rw [h1, witnessPartition]
    rw [show -(1 * Real.log 2) = -Real.log 2 by ring]
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
    norm_num

lemma witnessEntropy :
    Boltz.gibbsEntropy 1 (discreteBoltzProb (ι := Fin 2) witnessE witnessV 1 0) =
      Real.log (3 / 2) + (1 / 3) * Real.log 2 := by
  rw [show discreteBoltzProb (ι := Fin 2) witnessE witnessV 1 0 = ![2 / 3, 1 / 3]
    from witnessBoltzProb]
  have hlog1 : Real.log ((2 : ℝ) / 3) = Real.log 2 - Real.log 3 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog2 : Real.log ((1 : ℝ) / 3) = -Real.log 3 := by
    rw [show (1 : ℝ) / 3 = (3 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlog3 : Real.log ((3 : ℝ) / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  unfold Boltz.gibbsEntropy Boltz.shannonEntropy Boltz.entropyTerm
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.negMulLog_def]
  rw [hlog1, hlog2, hlog3]
  norm_num
  ring

lemma witnessEntropy_lt :
    Boltz.gibbsEntropy 1 (discreteBoltzProb (ι := Fin 2) witnessE witnessV 1 0) <
      Real.log 2 := by
  have hq : discreteBoltzProb (ι := Fin 2) witnessE witnessV 1 0 = ![2 / 3, 1 / 3] :=
    witnessBoltzProb
  have hlt := Boltz.gibbsEntropy_lt_boltzmann (ι := Fin 2) (kB := 1) (by norm_num)
    (discreteBoltzProb (ι := Fin 2) witnessE witnessV 1 0)
    (by intro i; rw [hq]; fin_cases i <;> norm_num)
    (discreteBoltzProb_sum witnessE witnessV 1 0)
    (by
      refine ⟨0, ?_⟩
      rw [hq]
      norm_num [Boltz.stateCount, Fintype.card_fin])
  simpa [Boltz.boltzmannEntropy] using hlt

lemma witnessM1 :
    NPT.nptM1 (discreteMeasure (ι := Fin 2)) witnessE witnessV 1 0 = Real.log 2 / 2 := by
  rw [discreteNptM1_eq_sum, Fin.sum_univ_two]
  have h0 : discreteEnthalpy witnessE witnessV 0 0 = 0 := by
    simp [discreteEnthalpy, NPT.microEnthalpy, witnessE, witnessV]
  have h1 : discreteEnthalpy witnessE witnessV 0 1 = Real.log 2 := by
    simp [discreteEnthalpy, NPT.microEnthalpy, witnessE, witnessV]
  rw [h0, h1]
  simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, zero_add]
  rw [show -(1 * Real.log 2) = -Real.log 2 by ring]
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num
  ring

lemma witnessM2 :
    NPT.nptM2 (discreteMeasure (ι := Fin 2)) witnessE witnessV 1 0 =
      (Real.log 2) ^ 2 / 2 := by
  rw [discreteNptM2_eq_sum, Fin.sum_univ_two]
  have h0 : discreteEnthalpy witnessE witnessV 0 0 = 0 := by
    simp [discreteEnthalpy, NPT.microEnthalpy, witnessE, witnessV]
  have h1 : discreteEnthalpy witnessE witnessV 0 1 = Real.log 2 := by
    simp [discreteEnthalpy, NPT.microEnthalpy, witnessE, witnessV]
  rw [h0, h1]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  rw [Real.exp_neg]
  simp only [one_mul]
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num
  ring

lemma witnessVar_pos :
    0 < NPT.nptVarH (discreteMeasure (ι := Fin 2)) witnessE witnessV 1 0 := by
  have hZ : NPT.nptZ (discreteMeasure (ι := Fin 2)) witnessE witnessV 1 0 = 3 / 2 :=
    witnessPartition
  unfold NPT.nptVarH NPT.nptSecondMomentH NPT.nptMeanH
  rw [hZ, witnessM1, witnessM2]
  have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcalc : (Real.log 2) ^ 2 / 2 / (3 / 2) -
      (Real.log 2 / 2 / (3 / 2)) ^ 2 = (2 / 9 : ℝ) * (Real.log 2) ^ 2 := by
    ring
  rw [hcalc]
  exact mul_pos (by norm_num) (sq_pos_of_pos hpos)

/-- **Non-emptiness witness theorem.**  The concrete two-state model
`(witnessE, witnessV, β = 1, p = 0, kB = 1)` satisfies `WitnessStatement`:
`q = ![2/3, 1/3]`, `S_G = log(3/2) + (1/3) log 2`, strict inequality
`S_G < log 2`, and positive enthalpy variance.

**非空见证定理。** 具体二态模型 `(witnessE, witnessV, β = 1, p = 0, kB = 1)`
满足 `WitnessStatement`：`q = ![2/3, 1/3]`、`S_G = log(3/2) + (1/3) log 2`、
严格不等式 `S_G < log 2` 以及正焓方差。 -/
theorem witness_instance : WitnessStatement := by
  refine ⟨by norm_num [bridgePremise], witnessBoltzProb, witnessEntropy,
    witnessEntropy_lt, witnessVar_pos⟩

end Witness

end ChemRelation
