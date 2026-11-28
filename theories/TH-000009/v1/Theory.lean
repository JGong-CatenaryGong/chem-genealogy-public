/-
  M1 formal core for Marcus theory.

  This file records the algebraic core of the classical single-mode Marcus
  model over the real numbers, together with the exact identifiability
  boundary of the barrier channel.  The exponential rate factor uses
  `Real.exp`; the card `audit/theory-cards/Marcus.json` carries the source
  locators and the semantic scope.

  The new material is deliberately model-scoped:

  * the fixed-`lambda` barrier fiber is exactly the mirror pair
    `DeltaG0` and `-2*lambda - DeltaG0`, with a concrete collision when
    `DeltaG0 != -lambda`;
  * the level set of the two-dimensional barrier map is a branch, not a
    global two-to-one fiber, and a second concrete collision has two
    different `lambda` values;
  * on the normal branch the fixed-`lambda` barrier channel has an explicit
    decoder, so the collision is exactly the boundary of identifiability;
  * the `lambda` roots of `B = (lambda + DeltaG0)^2/(4 lambda)` are the two
    discriminant roots when the discriminant is nonnegative.

  No global `2 -> 1` claim, no claim about `A`, and no claim that a measured
  barrier identifies `lambda` is made.
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import CompChemGenealogy.Core.Channel
import CompChemGenealogy.Core.Decoder

namespace CompChemGenealogy.Theories.Marcus

open CompChemGenealogy.Core

/-- Parameters of the classical single-mode Marcus model.  `lambda` is the
total reorganization energy and `deltaG` is the reaction free energy, both in
the same energy unit.  Positivity of `lambda` is a premise. -/
structure Params where
  lambda : ℝ
  deltaG : ℝ
  lambda_pos : 0 < lambda

/-- Marcus activation free energy `(lambda + deltaG)^2 / (4 lambda)`. -/
noncomputable def activationBarrier (p : Params) : ℝ :=
  (p.lambda + p.deltaG) ^ 2 / (4 * p.lambda)

/-- The barrier is non-negative for every admissible parameter pair. -/
theorem activationBarrier_nonneg (p : Params) : 0 ≤ activationBarrier p := by
  unfold activationBarrier
  have h : 0 ≤ (p.lambda + p.deltaG) ^ 2 := sq_nonneg _
  have hden : 0 < 4 * p.lambda := mul_pos (by norm_num) p.lambda_pos
  exact div_nonneg h (le_of_lt hden)

/-- At the activationless point the barrier vanishes. -/
theorem activationBarrier_at_activationless (p : Params) (h : p.deltaG = -p.lambda) :
    activationBarrier p = 0 := by
  unfold activationBarrier
  rw [h]
  ring_nf

/-- The barrier vanishes exactly at the activationless point. -/
theorem activationBarrier_eq_zero_iff (p : Params) :
    activationBarrier p = 0 ↔ p.deltaG = -p.lambda := by
  unfold activationBarrier
  rw [div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · have hsum : p.lambda + p.deltaG = 0 := sq_eq_zero_iff.mp h
      linarith
    · have hden : (4 * p.lambda) ≠ 0 :=
        ne_of_gt (mul_pos (by norm_num) p.lambda_pos)
      exact absurd h hden
  · intro h
    left
    rw [h]
    ring

/-- The barrier is symmetric about the activationless point: the two
preimages `deltaG` and `-2*lambda - deltaG` share a barrier. -/
theorem activationBarrier_symmetric (p : Params) :
    activationBarrier p =
      activationBarrier { p with deltaG := -2 * p.lambda - p.deltaG } := by
  unfold activationBarrier
  ring_nf

/-- Normal-branch reference point `deltaG = 0`, `lambda = 1`. -/
theorem activationBarrier_normal_witness :
    activationBarrier ⟨1, 0, by norm_num⟩ = 1 / 4 := by
  norm_num [activationBarrier]

/-- Inverted mirror of `deltaG = 0`: `deltaG = -2`, `lambda = 1`, not a
barrierless point. -/
theorem activationBarrier_inverted_witness :
    activationBarrier ⟨1, -2, by norm_num⟩ = 1 / 4 := by
  norm_num [activationBarrier]

/-- Normal branch: `deltaG > -lambda`. -/
def InNormalRegion (p : Params) : Prop := -p.lambda < p.deltaG

/-- Activationless point: `deltaG = -lambda`. -/
def Activationless (p : Params) : Prop := p.deltaG = -p.lambda

/-- Inverted branch: `deltaG < -lambda`. -/
def InInvertedRegion (p : Params) : Prop := p.deltaG < -p.lambda

/-- The three regime predicates exhaust the line. -/
theorem regime_partition (p : Params) :
    InInvertedRegion p ∨ Activationless p ∨ InNormalRegion p := by
  unfold InInvertedRegion Activationless InNormalRegion
  rcases lt_trichotomy p.deltaG (-p.lambda) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ## Fixed-lambda fibers

The fixed-`lambda` barrier is the clean object for the fiber questions.  Its
level sets are the mirror pairs about the activationless point. -/

/-- Fixed-`lambda` barrier `(lambda + deltaG)^2 / (4 lambda)`.  The
`lambda > 0` premise is supplied by callers; at `lambda = 0` the expression is
the junk value `0` and is never used. -/
noncomputable def fixedLambdaBarrier (lambda : ℝ) (deltaG : ℝ) : ℝ :=
  (lambda + deltaG) ^ 2 / (4 * lambda)

/-- The two representations agree on an admissible `Params`. -/
theorem fixedLambdaBarrier_eq_activationBarrier (p : Params) :
    fixedLambdaBarrier p.lambda p.deltaG = activationBarrier p := rfl

/-- Mirror symmetry of the fixed-`lambda` barrier: `deltaG` and
`-2*lambda - deltaG` have the same barrier. -/
theorem fixedLambdaBarrier_mirror (lambda deltaG : ℝ) :
    fixedLambdaBarrier lambda deltaG =
      fixedLambdaBarrier lambda (-2 * lambda - deltaG) := by
  unfold fixedLambdaBarrier
  ring_nf

/-- The two mirror partners coincide exactly at the activationless point. -/
theorem fixedLambdaBarrier_mirror_coalesce (lambda deltaG : ℝ) :
    deltaG = -2 * lambda - deltaG ↔ deltaG = -lambda := by
  constructor <;> intro h <;> linarith

/-- Exact fixed-`lambda` fiber: two barrier values agree exactly when the
driving forces are equal or are mirror partners. -/
theorem fixedLambdaBarrier_eq_iff (lambda deltaG₁ deltaG₂ : ℝ)
    (hlambda : 0 < lambda) :
    fixedLambdaBarrier lambda deltaG₁ = fixedLambdaBarrier lambda deltaG₂ ↔
      deltaG₁ = deltaG₂ ∨ deltaG₁ + deltaG₂ = -2 * lambda := by
  unfold fixedLambdaBarrier
  have hden : (4 * lambda) ≠ 0 := ne_of_gt (mul_pos (by norm_num) hlambda)
  rw [div_eq_div_iff hden hden]
  constructor
  · intro h
    have hsq : (lambda + deltaG₁) ^ 2 = (lambda + deltaG₂) ^ 2 :=
      mul_right_cancel₀ hden h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h' | h'
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · rw [h]
    · have h' : lambda + deltaG₁ = -(lambda + deltaG₂) := by linarith
      rw [h']
      ring

/-- Exact fiber parametrization: for nonnegative `B` the level set of the
fixed-`lambda` barrier is exactly the two points
`-lambda ± 2*sqrt(lambda*B)`.  The two points coincide at `B = 0`. -/
theorem fixedLambdaBarrier_eq_iff_fiber (lambda B deltaG : ℝ)
    (hlambda : 0 < lambda) (hB : 0 ≤ B) :
    fixedLambdaBarrier lambda deltaG = B ↔
      deltaG = -lambda + 2 * Real.sqrt (lambda * B) ∨
        deltaG = -lambda - 2 * Real.sqrt (lambda * B) := by
  have hs : (Real.sqrt (lambda * B)) ^ 2 = lambda * B :=
    Real.sq_sqrt (mul_nonneg (le_of_lt hlambda) hB)
  have hplus : fixedLambdaBarrier lambda (-lambda + 2 * Real.sqrt (lambda * B)) = B := by
    unfold fixedLambdaBarrier
    have hden : (4 * lambda) ≠ 0 := ne_of_gt (mul_pos (by norm_num) hlambda)
    field_simp
    nlinarith [Real.sq_sqrt (mul_nonneg (le_of_lt hlambda) hB), Real.sq_sqrt (le_of_lt hlambda), Real.sq_sqrt hB, Real.sqrt_nonneg (lambda * B), Real.sqrt_nonneg lambda, Real.sqrt_nonneg B]
  have hminus : fixedLambdaBarrier lambda (-lambda - 2 * Real.sqrt (lambda * B)) = B := by
    unfold fixedLambdaBarrier
    have hden : (4 * lambda) ≠ 0 := ne_of_gt (mul_pos (by norm_num) hlambda)
    field_simp
    nlinarith [Real.sq_sqrt (mul_nonneg (le_of_lt hlambda) hB), Real.sq_sqrt (le_of_lt hlambda), Real.sq_sqrt hB, Real.sqrt_nonneg (lambda * B), Real.sqrt_nonneg lambda, Real.sqrt_nonneg B]
  constructor
  · intro h
    have h' : fixedLambdaBarrier lambda deltaG =
        fixedLambdaBarrier lambda (-lambda + 2 * Real.sqrt (lambda * B)) := by
      rw [h, hplus]
    rcases (fixedLambdaBarrier_eq_iff lambda deltaG
        (-lambda + 2 * Real.sqrt (lambda * B)) hlambda).mp h' with hg | hg
    · exact Or.inl hg
    · right; linarith
  · rintro (h | h)
    · rw [h]; exact hplus
    · rw [h]; exact hminus

/-- The fixed-`lambda` barrier channel: the observation is the barrier and the
input is the driving force at a fixed reorganization energy. -/
noncomputable def fixedLambdaChannel (lambda : ℝ) (_hlambda : 0 < lambda) :
    ExactChannel ℝ ℝ where
  channelId := "marcus.fixedLambda.barrier"
  observe := fixedLambdaBarrier lambda

/-- A concrete fixed-`lambda` collision: `deltaG` and its mirror partner are
distinct unless `deltaG` is activationless, and they have the same barrier. -/
noncomputable def fixedLambdaCollision (lambda deltaG : ℝ) (hlambda : 0 < lambda)
    (hnot : deltaG ≠ -lambda) :
    Collision (fixedLambdaChannel lambda hlambda) Set.univ where
  left := deltaG
  right := -2 * lambda - deltaG
  left_mem := Set.mem_univ _
  right_mem := Set.mem_univ _
  distinct := by
    intro h
    exact hnot ((fixedLambdaBarrier_mirror_coalesce lambda deltaG).mp h)
  same_observation := fixedLambdaBarrier_mirror lambda deltaG

/-- The fixed-`lambda` barrier is not identifiable on the whole line: the
mirror collision is an explicit witness. -/
theorem fixedLambda_not_identifiableOn (lambda deltaG : ℝ) (hlambda : 0 < lambda)
    (hnot : deltaG ≠ -lambda) :
    ¬ IdentifiableOn (fixedLambdaChannel lambda hlambda) Set.univ :=
  (fixedLambdaCollision lambda deltaG hlambda hnot).not_identifiableOn

/-- On the normal branch the fixed-`lambda` barrier is injective. -/
theorem fixedLambda_injOn_normal (lambda : ℝ) (hlambda : 0 < lambda) :
    Set.InjOn (fixedLambdaBarrier lambda) {deltaG | -lambda < deltaG} := by
  intro deltaG₁ h₁ deltaG₂ h₂ h
  have hg₁ : -lambda < deltaG₁ := h₁
  have hg₂ : -lambda < deltaG₂ := h₂
  rcases (fixedLambdaBarrier_eq_iff lambda deltaG₁ deltaG₂ hlambda).mp h with h' | h'
  · exact h'
  · have : -2 * lambda < deltaG₁ + deltaG₂ := by linarith
    linarith

/-- The fixed-`lambda` barrier is not injective on the whole line: `0` and
`-2*lambda` are distinct mirror partners with the same barrier. -/
theorem fixedLambda_not_injOn (lambda : ℝ) (hlambda : 0 < lambda) :
    ¬ Set.InjOn (fixedLambdaBarrier lambda) Set.univ := by
  intro hinj
  have hmem₀ : (0 : ℝ) ∈ Set.univ := Set.mem_univ _
  have hmem₂ : (-2 * lambda - 0) ∈ Set.univ := Set.mem_univ _
  have heq : fixedLambdaBarrier lambda 0 =
      fixedLambdaBarrier lambda (-2 * lambda - 0) := by
    simpa using fixedLambdaBarrier_mirror lambda 0
  have h := hinj hmem₀ hmem₂ heq
  linarith

/-- Explicit normal-branch decoder: `B -> -lambda + 2*sqrt(lambda*B)`. -/
noncomputable def normalBranchDecoder (lambda : ℝ) (hlambda : 0 < lambda) :
    Decoder (fixedLambdaChannel lambda hlambda) where
  decode := fun B => -lambda + 2 * Real.sqrt (lambda * B)

/-- The normal-branch decoder is correct on `{deltaG | -lambda < deltaG}`. -/
theorem normalBranchDecoder_correctOn (lambda : ℝ) (hlambda : 0 < lambda) :
    (normalBranchDecoder lambda hlambda).CorrectOn {deltaG | -lambda < deltaG} := by
  intro deltaG hdeltaG
  unfold normalBranchDecoder fixedLambdaChannel
  simp only
  unfold fixedLambdaBarrier
  have hg : -lambda < deltaG := hdeltaG
  have hpos : 0 < lambda + deltaG := by linarith
  have harg : lambda * ((lambda + deltaG) ^ 2 / (4 * lambda)) =
      (lambda + deltaG) ^ 2 / 4 := by
    field_simp
    ring
  rw [harg]
  have hsqrt : Real.sqrt ((lambda + deltaG) ^ 2 / 4) = (lambda + deltaG) / 2 := by
    rw [show (lambda + deltaG) ^ 2 / 4 = ((lambda + deltaG) / 2) ^ 2 by ring]
    rw [Real.sqrt_sq (by linarith)]
  rw [hsqrt]
  ring

/-- Consequently the fixed-`lambda` barrier is identifiable on the normal
branch, and the mirror collision is exactly the failure outside it. -/
theorem fixedLambda_identifiableOn_normal (lambda : ℝ) (hlambda : 0 < lambda) :
    IdentifiableOn (fixedLambdaChannel lambda hlambda) {deltaG | -lambda < deltaG} :=
  ⟨fun B => -lambda + 2 * Real.sqrt (lambda * B),
    fun deltaG hdeltaG => normalBranchDecoder_correctOn lambda hlambda deltaG hdeltaG⟩

/-! ## The full two-dimensional level set is a branch

For fixed `B` the equation `B = (lambda + deltaG)^2/(4 lambda)` defines a
one-parameter branch `deltaG = -lambda ± 2*sqrt(lambda*B)`, not a global
two-to-one fiber.  The concrete collision below uses two different `lambda`
values with the same barrier. -/

/-- The global barrier channel `(lambda, deltaG) -> DeltaG*`. -/
noncomputable def barrierChannel : ExactChannel Params ℝ where
  channelId := "marcus.barrier"
  observe := activationBarrier

/-- A concrete global collision: `(lambda, deltaG) = (1, 0)` and `(4, -2)`
both have barrier `1/4`, but they are distinct parameters. -/
noncomputable def barrierChannel_globalCollision : Collision barrierChannel Set.univ where
  left := ⟨1, 0, by norm_num⟩
  right := ⟨4, -2, by norm_num⟩
  left_mem := Set.mem_univ _
  right_mem := Set.mem_univ _
  distinct := by
    intro h
    have hlambda : (1 : ℝ) = 4 := congrArg Params.lambda h
    norm_num at hlambda
  same_observation := by
    norm_num [barrierChannel, activationBarrier]

/-- The full barrier channel is not injective on all admissible parameters. -/
theorem barrierChannel_not_identifiableOn : ¬ IdentifiableOn barrierChannel Set.univ :=
  barrierChannel_globalCollision.not_identifiableOn

/-! ## Lambda roots and the discriminant

Given `B` and `DeltaG0`, the barrier equation is a quadratic in `lambda`:
`lambda^2 + (2*DeltaG0 - 4*B)*lambda + DeltaG0^2 = 0`.  The two roots are
`2*B - DeltaG0 ± 2*sqrt(B*(B - DeltaG0))`, real exactly when the discriminant
is nonnegative.  The formula has a double root when `B = DeltaG0`. -/

/-- The `+` root of the `lambda` quadratic. -/
noncomputable def lambdaRootPlus (B deltaG : ℝ) : ℝ :=
  2 * B - deltaG + 2 * Real.sqrt (B * (B - deltaG))

/-- The `-` root of the `lambda` quadratic. -/
noncomputable def lambdaRootMinus (B deltaG : ℝ) : ℝ :=
  2 * B - deltaG - 2 * Real.sqrt (B * (B - deltaG))

/-- The `+` root satisfies the barrier equation when it is nonzero. -/
theorem lambdaRootPlus_satisfies (B deltaG : ℝ) (hB : 0 ≤ B * (B - deltaG))
    (hroot : lambdaRootPlus B deltaG ≠ 0) :
    fixedLambdaBarrier (lambdaRootPlus B deltaG) deltaG = B := by
  have hs : (Real.sqrt (B * (B - deltaG))) ^ 2 = B * (B - deltaG) :=
    Real.sq_sqrt hB
  have hmain : (lambdaRootPlus B deltaG + deltaG) ^ 2 =
      4 * B * lambdaRootPlus B deltaG := by
    unfold lambdaRootPlus
    nlinarith
  unfold fixedLambdaBarrier
  rw [hmain]
  field_simp [hroot]
  ring

/-- The `-` root satisfies the barrier equation when it is nonzero. -/
theorem lambdaRootMinus_satisfies (B deltaG : ℝ) (hB : 0 ≤ B * (B - deltaG))
    (hroot : lambdaRootMinus B deltaG ≠ 0) :
    fixedLambdaBarrier (lambdaRootMinus B deltaG) deltaG = B := by
  have hs : (Real.sqrt (B * (B - deltaG))) ^ 2 = B * (B - deltaG) :=
    Real.sq_sqrt hB
  have hmain : (lambdaRootMinus B deltaG + deltaG) ^ 2 =
      4 * B * lambdaRootMinus B deltaG := by
    unfold lambdaRootMinus
    nlinarith
  unfold fixedLambdaBarrier
  rw [hmain]
  field_simp [hroot]
  ring

/-- The `lambda` quadratic factors through the two discriminant roots. -/
theorem lambdaRoots_factor (B deltaG X : ℝ) (hB : 0 ≤ B * (B - deltaG)) :
    (X - lambdaRootPlus B deltaG) * (X - lambdaRootMinus B deltaG) =
      X ^ 2 - (4 * B - 2 * deltaG) * X + deltaG ^ 2 := by
  unfold lambdaRootPlus lambdaRootMinus
  have hs : (Real.sqrt (B * (B - deltaG))) ^ 2 = B * (B - deltaG) :=
    Real.sq_sqrt hB
  nlinarith

/-- Exact `lambda`-root classification: a nonzero `lambda` solves
`B = (lambda + DeltaG0)^2/(4 lambda)` exactly when it is one of the two
discriminant roots. -/
theorem fixedLambdaBarrier_eq_iff_lambdaRoots (B deltaG lambda : ℝ)
    (hB : 0 ≤ B * (B - deltaG)) (hlambda : lambda ≠ 0) :
    fixedLambdaBarrier lambda deltaG = B ↔
      lambda = lambdaRootPlus B deltaG ∨ lambda = lambdaRootMinus B deltaG := by
  have hfac := lambdaRoots_factor B deltaG lambda hB
  have hquad : fixedLambdaBarrier lambda deltaG = B ↔
      lambda ^ 2 + (2 * deltaG - 4 * B) * lambda + deltaG ^ 2 = 0 := by
    unfold fixedLambdaBarrier
    rw [div_eq_iff (mul_ne_zero (by norm_num) hlambda)]
    constructor <;> intro h <;> nlinarith
  constructor
  · intro h
    have hq := (hquad.mp h)
    have hq' : lambda ^ 2 - (4 * B - 2 * deltaG) * lambda + deltaG ^ 2 = 0 := by
      nlinarith
    have hz : (lambda - lambdaRootPlus B deltaG) * (lambda - lambdaRootMinus B deltaG) = 0 := by
      rw [hfac]
      exact hq'
    rcases mul_eq_zero.mp hz with h' | h'
    · left; linarith
    · right; linarith
  · rintro (h | h)
    · have hroot : lambdaRootPlus B deltaG ≠ 0 := by rw [← h]; exact hlambda
      rw [h]
      exact lambdaRootPlus_satisfies B deltaG hB hroot
    · have hroot : lambdaRootMinus B deltaG ≠ 0 := by rw [← h]; exact hlambda
      rw [h]
      exact lambdaRootMinus_satisfies B deltaG hB hroot

/-! ## Rate facts -/

/-- A separately declared effective rate prefactor and inverse temperature. -/
structure RateParams where
  A : ℝ
  beta : ℝ
  A_pos : 0 < A
  beta_pos : 0 < beta

/-- `k = A exp(-beta * DeltaG*)`. -/
noncomputable def rate (p : Params) (r : RateParams) : ℝ :=
  r.A * Real.exp (-(r.beta * activationBarrier p))

/-- The rate is positive for positive `A` and finite temperature. -/
theorem rate_pos (p : Params) (r : RateParams) : 0 < rate p r := by
  unfold rate
  exact mul_pos r.A_pos (Real.exp_pos _)

/-- At fixed `A`, `beta`, the rate is non-increasing as the barrier increases. -/
theorem rate_antitone_in_barrier (p q : Params) (r : RateParams)
    (h : activationBarrier q ≤ activationBarrier p) : rate p r ≤ rate q r := by
  unfold rate
  have hm : r.beta * activationBarrier q ≤ r.beta * activationBarrier p :=
    mul_le_mul_of_nonneg_left h (le_of_lt r.beta_pos)
  have harg : -(r.beta * activationBarrier p) ≤ -(r.beta * activationBarrier q) :=
    neg_le_neg hm
  have hexp := Real.exp_le_exp.mpr harg
  exact mul_le_mul_of_nonneg_left hexp (le_of_lt r.A_pos)

/-- A concrete positive-rate witness. -/
theorem rate_witness :
    0 < rate ⟨1, 0, by norm_num⟩ ⟨1, 1, by norm_num, by norm_num⟩ := by
  unfold rate
  positivity

end CompChemGenealogy.Theories.Marcus
