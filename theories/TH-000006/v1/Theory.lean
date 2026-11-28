/-
  M1 finite-ensemble core for the Jarzynski work/free-energy identity.

  The continuum statement and its scope are recorded in
  audit/theory-cards/Jarzynski.json.  This file isolates the exact
  identity on a normalized finite work ensemble, the work-sign
  conversion, the weighted ensemble mean, the Gaussian benchmark, and
  the finite-sample estimator as separate objects.  The exact identity
  is not a finite-sample accuracy theorem, and this file does not prove
  the continuum identity or the asymptotic finite-N bias formula.

  The numeric carrier is `Real`; the exact identity is stated with
  `Real.exp`, while the finite-sample estimator is a separate unweighted
  empirical object.

  All comments are in English.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

namespace CompChemGenealogy.Theories.Jarzynski

/-- Work-sign convention.  `onSystem` is the convention used in this
card: positive work is work done on the system. -/
inductive WorkSign where
  | onSystem
  | bySystem
deriving DecidableEq, Repr

/-- Apply a sign convention to a raw work value. -/
def signedWork (s : WorkSign) (W : ℝ) : ℝ :=
  match s with
  | .onSystem => W
  | .bySystem => -W

/-- The by-system convention is the negative of the on-system
convention. -/
theorem signedWork_bySystem (W : ℝ) :
    signedWork .bySystem W = -signedWork .onSystem W :=
  rfl

/-- The by-system value of the negated on-system work is the on-system
work value. -/
theorem signedWork_bySystem_neg (W : ℝ) :
    signedWork .bySystem (-W) = signedWork .onSystem W := by
  simp [signedWork]

/-- A prescribed switching protocol: endpoint parameters and a finite
switching time. -/
structure Protocol where
  lambda0 : ℝ
  lambda1 : ℝ
  switchingTime : ℝ
  hTime : 0 < switchingTime

/-- Sum of a finite list of reals. -/
def sumList : List ℝ → ℝ
  | [] => 0
  | x :: xs => x + sumList xs

/-- Sum of a finite list is its `List.sum`. -/
theorem sumList_eq_sum (xs : List ℝ) : sumList xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumList, List.sum_cons, ih]

/-- A finite work ensemble with nonnegative normalized weights.

The weights and work values have equal length and at least one sample.
The weights are nonnegative and sum to one, so `weightedMean` is a
genuine expectation.  The exact identity is a statement about this
ensemble functional; the finite-sample estimator below is a separate
unweighted empirical object. -/
structure WorkEnsemble where
  beta : ℝ
  hBeta : 0 < beta
  weights : List ℝ
  works : List ℝ
  sameLength : weights.length = works.length
  hNonempty : 0 < works.length
  weightNonneg : ∀ p, p ∈ weights → 0 ≤ p
  weightSumOne : sumList weights = 1

/-- The ensemble weights are normalized. -/
theorem WorkEnsemble.weight_sum (E : WorkEnsemble) : sumList E.weights = 1 :=
  E.weightSumOne

/-- Weighted exponential sum with the on-system exponent
`exp(-(beta * w))` over paired work values and weights. -/
def weightedExpSum (exp : ℝ → ℝ) (β : ℝ) : List ℝ → List ℝ → ℝ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, p :: ps => p * exp (-(β * w)) + weightedExpSum exp β ws ps

/-- Weighted exponential sum with the plus-sign by-system exponent
`exp(+(beta * w))` over paired work values and weights. -/
def weightedExpSumPlus (exp : ℝ → ℝ) (β : ℝ) : List ℝ → List ℝ → ℝ
  | [], _ => 0
  | _, [] => 0
  | w :: ws, p :: ps => p * exp (β * w) + weightedExpSumPlus exp β ws ps

/-- Weighted work sum over paired weights and work values. -/
def weightedSum : List ℝ → List ℝ → ℝ
  | [], _ => 0
  | _, [] => 0
  | p :: ps, w :: ws => p * w + weightedSum ps ws

/-- The on-system Jarzynski functional `<exp(-beta W)>` for a finite
work ensemble. -/
def jarzynskiFunctional (exp : ℝ → ℝ) (E : WorkEnsemble) : ℝ :=
  weightedExpSum exp E.beta E.works E.weights

/-- The by-system functional `<exp(+beta W_by)>` with `W_by = -W_on`.

The plus sign is part of the by-system convention: it is what makes the
by-system average equal to the on-system average, not to the reciprocal
exponential. -/
def bySystemFunctional (exp : ℝ → ℝ) (E : WorkEnsemble) : ℝ :=
  weightedExpSumPlus exp E.beta (E.works.map (fun W => -W)) E.weights

/-- The erroneous "plus-beta on the on-system works" functional.  It is
recorded so that the sign-conversion theorem can separate it from the
correct by-system average. -/
def plusBetaOnSystemFunctional (exp : ℝ → ℝ) (E : WorkEnsemble) : ℝ :=
  weightedExpSumPlus exp E.beta E.works E.weights

/-- Changing to the by-system sign and using the plus exponent recovers
the on-system exponential functional exactly. -/
theorem weightedExpSumPlus_map_neg (exp : ℝ → ℝ) (β : ℝ) :
    ∀ (ws ps : List ℝ),
      weightedExpSumPlus exp β (ws.map (fun w => -w)) ps =
        weightedExpSum exp β ws ps
  | [], ps => by cases ps <;> simp [weightedExpSumPlus, weightedExpSum]
  | w :: ws, [] => by simp [weightedExpSumPlus, weightedExpSum]
  | w :: ws, p :: ps => by
      simp only [List.map_cons, weightedExpSumPlus, weightedExpSum]
      rw [show β * -w = -(β * w) by ring]
      rw [weightedExpSumPlus_map_neg exp β ws ps]

/-- The by-system functional equals the on-system functional. -/
theorem bySystemFunctional_eq_onSystem (exp : ℝ → ℝ) (E : WorkEnsemble) :
    bySystemFunctional exp E = jarzynskiFunctional exp E := by
  unfold bySystemFunctional jarzynskiFunctional
  exact weightedExpSumPlus_map_neg exp E.beta E.works E.weights

/-- The exact Jarzynski identity as a proposition about a declared work
ensemble and an endpoint Helmholtz difference. -/
def ExactJarzynski (exp : ℝ → ℝ) (E : WorkEnsemble) (ΔF : ℝ) : Prop :=
  exp (-(E.beta * ΔF)) = jarzynskiFunctional exp E

/-- Sign conversion: if the by-system work is the negative of the
on-system work, then the plus-beta by-system average equals the
on-system average, hence `exp(-beta Delta F)` under the exact identity.
The exponent does not become `+beta Delta F`. -/
theorem bySystemFunctional_exact (exp : ℝ → ℝ) (E : WorkEnsemble) (ΔF : ℝ)
    (h : ExactJarzynski exp E ΔF) :
    bySystemFunctional exp E = exp (-(E.beta * ΔF)) := by
  rw [bySystemFunctional_eq_onSystem]
  exact h.symm


/-- The initial two-state partition function `Z_i = 1 + e^{-1}`. -/
def twoStateZi : ℝ := 1 + Real.exp (-1)

/-- The final two-state partition function `Z_f = 1 + e^{-2}`. -/
def twoStateZf : ℝ := 1 + Real.exp (-2)

/-- The initial partition function is positive. -/
theorem twoStateZi_pos : 0 < twoStateZi := by
  unfold twoStateZi
  positivity

/-- The final partition function is positive. -/
theorem twoStateZf_pos : 0 < twoStateZf := by
  unfold twoStateZf
  positivity

/-- The two-state endpoint Helmholtz difference
`Delta F = F_f - F_i = -log Z_f + log Z_i`. -/
def twoStateDeltaF : ℝ := -Real.log twoStateZf + Real.log twoStateZi

/-- The two-state instantaneous-switch ensemble: initial energies `(0,1)`,
final energies `(2,0)`, on-system works `(2,-1)`, and initial canonical
weights.  This is the card's non-vacuity witness with an independently
declared endpoint free energy, not a definition of `Delta F` from the
functional itself. -/
def twoStateEnsemble : WorkEnsemble where
  beta := 1
  hBeta := by norm_num
  weights := [1 / twoStateZi, Real.exp (-1) / twoStateZi]
  works := [2, -1]
  sameLength := rfl
  hNonempty := by norm_num
  weightNonneg := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact div_nonneg zero_le_one (le_of_lt twoStateZi_pos)
    · exact div_nonneg (le_of_lt (Real.exp_pos (-1))) (le_of_lt twoStateZi_pos)
  weightSumOne := by
    simp only [sumList, twoStateZi]
    field_simp [twoStateZi_pos.ne']
    try ring

/-- The two-state functional equals `Z_f / Z_i`. -/
theorem twoStateFunctional :
    jarzynskiFunctional Real.exp twoStateEnsemble =
      twoStateZf / twoStateZi := by
  simp only [jarzynskiFunctional, weightedExpSum, twoStateEnsemble]
  norm_num
  have hzi : twoStateZi ≠ 0 := twoStateZi_pos.ne'
  rw [show Real.exp (-2) = Real.exp (-1) * Real.exp (-1) by
    rw [← Real.exp_add]
    norm_num]
  rw [show Real.exp 1 = (Real.exp (-1))⁻¹ by
    rw [Real.exp_neg]
    norm_num]
  field_simp [hzi]
  unfold twoStateZf
  rw [show Real.exp (-1) * Real.exp (-1) = Real.exp (-2) by
    rw [← Real.exp_add]
    norm_num]
  ring

/-- The two-state ensemble satisfies the exact Jarzynski identity with
the endpoint Helmholtz difference computed from the partition functions. -/
theorem twoStateExact :
    ExactJarzynski Real.exp twoStateEnsemble twoStateDeltaF := by
  have hbeta : twoStateEnsemble.beta = 1 := rfl
  unfold ExactJarzynski
  rw [hbeta]
  rw [show -(1 * twoStateDeltaF) = Real.log twoStateZf - Real.log twoStateZi by
    unfold twoStateDeltaF
    ring]
  rw [Real.exp_sub, Real.exp_log twoStateZf_pos, Real.exp_log twoStateZi_pos]
  exact twoStateFunctional.symm

/-- A nondegenerate two-point ensemble used for the sign-conversion
witness: beta = 1, weights (1/2, 1/2), on-system works (2, 0). -/
def signEnsemble : WorkEnsemble where
  beta := 1
  hBeta := by norm_num
  weights := [1 / 2, 1 / 2]
  works := [2, 0]
  sameLength := rfl
  hNonempty := by norm_num
  weightNonneg := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  weightSumOne := by norm_num [sumList]

/-- The on-system functional of the sign witness. -/
theorem signEnsemble_onSystem :
    jarzynskiFunctional Real.exp signEnsemble = (Real.exp (-2) + 1) / 2 := by
  change (1 / 2) * Real.exp (-(1 * 2)) +
      ((1 / 2) * Real.exp (-(1 * 0)) + 0) = (Real.exp (-2) + 1) / 2
  norm_num [Real.exp_zero]
  ring

/-- The by-system functional of the sign witness. -/
theorem signEnsemble_bySystem :
    bySystemFunctional Real.exp signEnsemble = (Real.exp (-2) + 1) / 2 := by
  rw [bySystemFunctional_eq_onSystem]
  exact signEnsemble_onSystem

/-- The plus-beta functional evaluated on the on-system works.  This is
the incorrect "flip the work sign only" object. -/
theorem signEnsemble_plusBetaOnSystem :
    plusBetaOnSystemFunctional Real.exp signEnsemble = (Real.exp 2 + 1) / 2 := by
  change (1 / 2) * Real.exp (1 * 2) +
      ((1 / 2) * Real.exp (1 * 0) + 0) = (Real.exp 2 + 1) / 2
  norm_num [Real.exp_zero]
  ring

/-- The correct by-system average is not the plus-beta functional on the
on-system works.  This is the concrete sign-conversion counterexample:
the exponent must remain `-beta Delta F`. -/
theorem signEnsemble_bySystem_ne_plusBeta :
    bySystemFunctional Real.exp signEnsemble ≠
      plusBetaOnSystemFunctional Real.exp signEnsemble := by
  rw [signEnsemble_bySystem, signEnsemble_plusBetaOnSystem]
  have hlt : Real.exp (-2) < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
  intro h
  linarith

/-- The free-energy value associated with the sign witness by the exact
identity. -/
def signEnsembleDeltaF : ℝ :=
  -Real.log ((Real.exp (-2) + 1) / 2)

/-- The sign witness satisfies the exact identity. -/
theorem signEnsemble_exact :
    ExactJarzynski Real.exp signEnsemble signEnsembleDeltaF := by
  have hpos : 0 < (Real.exp (-2) + 1) / 2 := by positivity
  have hbeta : signEnsemble.beta = 1 := rfl
  unfold ExactJarzynski signEnsembleDeltaF
  rw [hbeta, signEnsemble_onSystem]
  rw [show -(1 * -Real.log ((Real.exp (-2) + 1) / 2)) =
      Real.log ((Real.exp (-2) + 1) / 2) by ring]
  rw [Real.exp_log hpos]

/-- The by-system average of the sign witness equals `exp(-beta DeltaF)`. -/
theorem signEnsemble_bySystem_exact :
    bySystemFunctional Real.exp signEnsemble =
      Real.exp (-(signEnsemble.beta * signEnsembleDeltaF)) :=
  bySystemFunctional_exact Real.exp signEnsemble signEnsembleDeltaF
    signEnsemble_exact

/-- Unweighted arithmetic mean of a finite list.  This is not the
ensemble work mean; the weighted mean is `weightedMean`. -/
def mean (xs : List ℝ) : ℝ :=
  sumList xs / (xs.length : ℝ)

/-- The weighted ensemble work mean `<W> = sum_i p_i W_i`, using the
nonnegative normalized weights of the ensemble. -/
def weightedMean (E : WorkEnsemble) : ℝ :=
  weightedSum E.weights E.works

/-- The second-law inequality `<W> >= Delta F`, kept separate from the
equality and stated with the weighted ensemble mean. -/
def SecondLaw (E : WorkEnsemble) (ΔF : ℝ) : Prop :=
  ΔF ≤ weightedMean E

/-- A concrete weighted ensemble whose weighted mean differs from the
unweighted arithmetic mean: weights (1/4, 3/4) on works (0, 4). -/
def weightedMeanEnsemble : WorkEnsemble where
  beta := 1
  hBeta := by norm_num
  weights := [1 / 4, 3 / 4]
  works := [0, 4]
  sameLength := rfl
  hNonempty := by norm_num
  weightNonneg := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  weightSumOne := by norm_num [sumList]

/-- The weighted mean of the contrast ensemble. -/
theorem weightedMean_example : weightedMean weightedMeanEnsemble = 3 := by
  change (1 / 4) * 0 + ((3 / 4) * 4 + 0) = 3
  norm_num

/-- The unweighted mean of the same work values. -/
theorem mean_example : mean [0, 4] = 2 := by
  change (0 + (4 + 0)) / 2 = 2
  norm_num

/-- The weighted ensemble mean is not the unweighted arithmetic mean. -/
theorem weightedMean_ne_mean :
    weightedMean weightedMeanEnsemble ≠ mean weightedMeanEnsemble.works := by
  have hworks : weightedMeanEnsemble.works = [0, 4] := rfl
  rw [hworks, weightedMean_example, mean_example]
  norm_num

/-- A formal exponential/logarithm pair used only to state the
finite-sample estimator. -/
structure LogExp where
  exp : ℝ → ℝ
  log : ℝ → ℝ

/-- The real exponential/logarithm pair. -/
def realLogExp : LogExp where
  exp := Real.exp
  log := Real.log

/-- The finite-sample Jarzynski estimator
`Delta F-hat_N = -(1/beta) ln[(1/N) sum_i exp(-beta W_i)]`.

This is the unweighted empirical estimator over the raw work samples.
It is not the exact identity and no accuracy property is attached to it
here. -/
def finiteSampleEstimator (L : LogExp) (β : ℝ) (works : List ℝ) : ℝ :=
  - (β⁻¹) * L.log
      (sumList (works.map (fun w => L.exp (-(β * w)))) / (works.length : ℝ))

/-- A separate finite-sample accuracy predicate.  This is not a
consequence of the exact identity; it requires a bias/variance argument
for a declared sampler. -/
def FiniteSampleAccuracy (L : LogExp) (β ΔF : ℝ) (works : List ℝ)
    (ε : ℝ) : Prop :=
  finiteSampleEstimator L β works - ΔF ≤ ε ∧
    ΔF - finiteSampleEstimator L β works ≤ ε

/-- Parameters of a declared Gaussian work model.

This structure records a mean and a nonnegative variance.  It does not
assert that any empirical work distribution is Gaussian; Gaussianity is
an additional model premise. -/
structure GaussianWorkParameters where
  mean : ℝ
  variance : ℝ
  varianceNonneg : 0 ≤ variance

/-- The second-order Gaussian free-energy benchmark
`Delta F = mu - beta sigma^2 / 2`. -/
def gaussianDeltaF (β μ σ2 : ℝ) : ℝ :=
  μ - β * σ2 / 2

/-- The Gaussian benchmark proposition, using recorded Gaussian
parameters (not a claim that the distribution is Gaussian). -/
def GaussianBenchmark (β : ℝ) (g : GaussianWorkParameters) (ΔF : ℝ) : Prop :=
  ΔF = gaussianDeltaF β g.mean g.variance

/-- Standard asymptotic Gaussian bias benchmark for the finite-sample
estimator (M4 target, not an M1 theorem). -/
def gaussianBias (L : LogExp) (β σ2 N : ℝ) : ℝ :=
  (L.exp (β * β * σ2) - 1) / (2 * β * N)

/-- Effective-sample-size benchmark for the Gaussian work model
(M4 target, not an M1 theorem). -/
def effectiveSampleSize (L : LogExp) (β σ2 N : ℝ) : ℝ :=
  N * L.exp (-(β * β * σ2))

/-- A concrete Gaussian parameter record: mean 2, variance 1. -/
def gaussianExample1 : GaussianWorkParameters where
  mean := 2
  variance := 1
  varianceNonneg := by norm_num

/-- A second concrete Gaussian parameter record: mean 1, variance 1/2. -/
def gaussianExample2 : GaussianWorkParameters where
  mean := 1
  variance := 1 / 2
  varianceNonneg := by norm_num

/-- The first Gaussian benchmark value: beta=1 gives Delta F = 3/2. -/
theorem gaussianBenchmark_example1 :
    GaussianBenchmark 1 gaussianExample1 (3 / 2) := by
  unfold GaussianBenchmark gaussianDeltaF gaussianExample1
  norm_num

/-- The second Gaussian benchmark value: beta=2 gives Delta F = 1/2. -/
theorem gaussianBenchmark_example2 :
    GaussianBenchmark 2 gaussianExample2 (1 / 2) := by
  unfold GaussianBenchmark gaussianDeltaF gaussianExample2
  norm_num

/-- The Gaussian bias benchmark is nonnegative for positive beta and N
and nonnegative variance. -/
theorem gaussianBias_nonneg (β σ2 N : ℝ) (hβ : 0 < β) (hσ : 0 ≤ σ2)
    (hN : 0 < N) : 0 ≤ gaussianBias realLogExp β σ2 N := by
  unfold gaussianBias realLogExp
  apply div_nonneg
  · have h1 : 1 ≤ Real.exp (β * β * σ2) := Real.one_le_exp (by positivity)
    linarith
  · positivity

/-- Zero variance gives zero Gaussian bias. -/
theorem gaussianBias_zero_variance (β N : ℝ) :
    gaussianBias realLogExp β 0 N = 0 := by
  change (Real.exp (β * β * 0) - 1) / (2 * β * N) = 0
  rw [show β * β * 0 = 0 by ring, Real.exp_zero]
  ring

/-- The effective sample size is positive for positive N. -/
theorem effectiveSampleSize_pos (β σ2 N : ℝ) (hN : 0 < N) :
    0 < effectiveSampleSize realLogExp β σ2 N := by
  unfold effectiveSampleSize realLogExp
  positivity

/-- The exact-identity ensemble used for the exact-versus-finite-sample
separation: beta = 1, weights (1/4, 3/4), works (0, 2). -/
def separationEnsemble : WorkEnsemble where
  beta := 1
  hBeta := by norm_num
  weights := [1 / 4, 3 / 4]
  works := [0, 2]
  sameLength := rfl
  hNonempty := by norm_num
  weightNonneg := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  weightSumOne := by norm_num [sumList]

/-- The exact exponential average of the separation ensemble. -/
def separationMean : ℝ := 1 / 4 + (3 / 4) * Real.exp (-2)

/-- The exact exponential average is the ensemble functional. -/
theorem separationMean_eq :
    jarzynskiFunctional Real.exp separationEnsemble = separationMean := by
  change (1 / 4) * Real.exp (-(1 * 0)) +
      ((3 / 4) * Real.exp (-(1 * 2)) + 0) = separationMean
  unfold separationMean
  norm_num [Real.exp_zero]

/-- The exact average is positive. -/
theorem separationMean_pos : 0 < separationMean := by
  unfold separationMean
  positivity

/-- The exact free energy of the separation ensemble. -/
def separationDeltaF : ℝ := -Real.log separationMean

/-- The separation ensemble satisfies the exact identity. -/
theorem separation_exact :
    ExactJarzynski Real.exp separationEnsemble separationDeltaF := by
  have hbeta : separationEnsemble.beta = 1 := rfl
  unfold ExactJarzynski separationDeltaF
  rw [hbeta, separationMean_eq]
  rw [show -(1 * -Real.log separationMean) = Real.log separationMean by ring]
  rw [Real.exp_log separationMean_pos]

/-- The finite-sample estimator on the raw two-point sample. -/
theorem separationEstimator_eq :
    finiteSampleEstimator realLogExp 1 [0, 2] =
      -Real.log ((1 + Real.exp (-2)) / 2) := by
  change - (1 : ℝ)⁻¹ * Real.log
      ((Real.exp (-(1 * 0)) + (Real.exp (-(1 * 2)) + 0)) / 2) =
    -Real.log ((1 + Real.exp (-2)) / 2)
  norm_num [Real.exp_zero]

/-- The finite-sample estimator is strictly below the exact free
energy: the empirical average `(1+e^{-2})/2` is strictly larger than
the weighted average `1/4 + (3/4)e^{-2}`. -/
theorem separationEstimator_lt_deltaF :
    finiteSampleEstimator realLogExp 1 [0, 2] < separationDeltaF := by
  rw [separationEstimator_eq]
  unfold separationDeltaF
  have hA : 0 < separationMean := separationMean_pos
  have hB : 0 < (1 + Real.exp (-2)) / 2 := by positivity
  have he : Real.exp (-2) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 0)
  have hlt : separationMean < (1 + Real.exp (-2)) / 2 := by
    unfold separationMean
    linarith
  have hlog : Real.log separationMean < Real.log ((1 + Real.exp (-2)) / 2) :=
    Real.log_lt_log hA hlt
  linarith

/-- Exact identity does not imply zero-error finite-sample accuracy. -/
theorem separation_not_accurate :
    ¬ FiniteSampleAccuracy realLogExp 1 separationDeltaF [0, 2] 0 := by
  intro h
  have hlower : separationDeltaF - finiteSampleEstimator realLogExp 1 [0, 2] ≤ 0 :=
    h.2
  have hlt := separationEstimator_lt_deltaF
  linarith

end CompChemGenealogy.Theories.Jarzynski
