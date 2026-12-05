/-
  INTERFACE COPY — RIGHT ENDPOINT / 右端点接口副本

  theory_no : TH-000103   version : 3
  name : Phase-Matched Second-Harmonic Generation (二次谐波产生的相位匹配)
  submission_id : sub_e1aa5cc317e3da144baede88
  repo_commit   : f649cbad5ba661e2afd3f9006e44dc297ce2f7bf
  kernel_release: kernel-1.0.0 (leanprover/lean4:v4.36.0, mathlib v4.36.0)
  source modules: Definitions.lean, Statements.lean, Proofs.lean, Theory.lean

  This file is a VERBATIM copy of every declaration of the accepted artifact.
  Declaration names, signatures, proofs, namespaces and comments are unchanged;
  only the per-file `import` lines are hoisted into the consolidated import
  block below and the module comments are concatenated. No declaration is
  renamed, weakened, strengthened, or re-proved.

  本文件是已接受工件全部声明的逐字副本：声明名、签名、证明、命名空间与注释均保持
  原样，仅把各文件的 `import` 行提升为下方统一导入块并拼接模块注释。未改名、未削弱、
  未加强、未重证任何声明。

  Imports used by the original artifact / 原工件所用导入（最小模块集，非全量 Mathlib）.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 0

/-
  TH-000103 -- Phase-Matched Second-Harmonic Generation (SHG)
  Definitions.lean -- Lean 4.36.0 / mathlib v4.36.0

  The Theory Card states the undepleted-pump scalar coupled-wave intensity law
  as a given relation.  We encode that law as a definition over real scalars
  and prove its stated consequences in Proofs.lean.  `Real.sinc` from mathlib
  has exactly the card's convention (sin x / x off zero, 1 at zero), so no
  local re-definition of sinc is introduced.
-/

set_option maxHeartbeats 0

noncomputable section

namespace SHG

/-- Wave-vector mismatch: Δk = k₂ - 2 k₁. -/
def deltaK (k1 k2 : ℝ) : ℝ := k2 - 2 * k1

/-- Undepleted-pump second-harmonic intensity
    I₂(L) = η I₁² L² sinc²(Δk L / 2).
    η, I₁, Δk and L are real scalars; η is independent of L in this model. -/
def shgIntensity (eta I1 L dk : ℝ) : ℝ :=
  eta * I1 ^ 2 * L ^ 2 * (Real.sinc (dk * L / 2)) ^ 2

/-- Zero-conversion locus for fixed nonzero mismatch:
    Δk L / 2 = m π for a nonzero integer m. -/
def PhaseMismatchZero (dk L : ℝ) : Prop :=
  ∃ m : ℤ, m ≠ 0 ∧ dk * L / 2 = (m : ℝ) * Real.pi

end SHG

/-
  Statements.lean -- exact claims of the SHG Theory Card, encoded as Props.
  No proof terms live in this module.
-/

set_option maxHeartbeats 0

noncomputable section

namespace SHG

/-- Phase matching Δk = 0 gives I₂ = η I₁² L². -/
def PhaseMatchingStatement : Prop :=
  ∀ eta I1 L : ℝ, shgIntensity eta I1 L 0 = eta * I1 ^ 2 * L ^ 2

/-- For fixed nonzero Δk, conversion vanishes at Δk L / 2 = m π, m ∈ ℤ \ {0}. -/
def ZeroLocusStatement : Prop :=
  ∀ eta I1 dk L : ℝ, dk ≠ 0 → PhaseMismatchZero dk L →
    shgIntensity eta I1 L dk = 0

/-- For fixed nonzero Δk the conversion is bounded in L:
    |I₂(L)| ≤ |η| I₁² · 4 / Δk², with no dependence on L in the bound. -/
def MismatchBoundStatement : Prop :=
  ∀ eta I1 dk : ℝ, dk ≠ 0 → ∀ L : ℝ,
    |shgIntensity eta I1 L dk| ≤ |eta| * I1 ^ 2 * 4 / dk ^ 2

/-- Δk is k₂ - 2 k₁. -/
def DeltaKStatement : Prop :=
  ∀ k1 k2 : ℝ, deltaK k1 k2 = k2 - 2 * k1

/-- Coherent quadratic growth at phase matching is strictly increasing in L≥0. -/
def QuadraticGrowthStatement : Prop :=
  ∀ L1 L2 : ℝ, 0 ≤ L1 → L1 < L2 →
    shgIntensity 1 1 L1 0 < shgIntensity 1 1 L2 0

/-- Non-vacuity witnesses: I₂(3) = 36 at Δk = 0 with η = 1, I₁ = 2, and
    I₂(π) = 0 at Δk = 2 (the m = 1 zero of the sinc factor). -/
def NontrivialityStatement : Prop :=
  shgIntensity 1 2 3 0 = 36 ∧
    ∃ L : ℝ, L ≠ 0 ∧ shgIntensity 1 2 L 2 = 0

end SHG

/-
  Proofs.lean -- modular lemmas for TH-000103 (SHG phase matching).
  No forbidden constructs; only the three standard Lean axioms are used.
-/

set_option maxHeartbeats 0

noncomputable section

namespace SHG

/-- At Δk = 0 the sinc argument vanishes, sinc 0 = 1, and I₂ = η I₁² L². -/
theorem shgIntensity_matched (eta I1 L : ℝ) :
    shgIntensity eta I1 L 0 = eta * I1 ^ 2 * L ^ 2 := by
  simp [shgIntensity]

/-- The same statement with the mismatch written through `deltaK`. -/
theorem shgIntensity_of_deltaK_zero (eta I1 L k1 k2 : ℝ) (h : deltaK k1 k2 = 0) :
    shgIntensity eta I1 L (deltaK k1 k2) = eta * I1 ^ 2 * L ^ 2 := by
  rw [h]
  exact shgIntensity_matched eta I1 L

/-- Key rewrite: L² sinc²(Δk L/2) = (4/Δk²) sin²(Δk L/2) for Δk ≠ 0.
    The L = 0 case is separate because the sinc argument is then zero. -/
theorem length_sq_mul_sinc_sq (dk L : ℝ) (hdk : dk ≠ 0) :
    L ^ 2 * (Real.sinc (dk * L / 2)) ^ 2 =
      (4 / dk ^ 2) * (Real.sin (dk * L / 2)) ^ 2 := by
  by_cases hL : L = 0
  · subst L
    simp
  · have hx : dk * L / 2 ≠ 0 := by
      exact div_ne_zero (mul_ne_zero hdk hL) (by norm_num)
    rw [Real.sinc_of_ne_zero hx]
    field_simp [hdk, hL, hx]
    ring

/-- The undepleted-pump intensity rewritten in oscillatory (sin) form. -/
theorem shgIntensity_eq_sin_form (eta I1 dk L : ℝ) (hdk : dk ≠ 0) :
    shgIntensity eta I1 L dk =
      eta * I1 ^ 2 * (4 / dk ^ 2) * (Real.sin (dk * L / 2)) ^ 2 := by
  calc
    shgIntensity eta I1 L dk
        = eta * I1 ^ 2 * (L ^ 2 * (Real.sinc (dk * L / 2)) ^ 2) := by
            unfold shgIntensity
            ring
    _ = eta * I1 ^ 2 * ((4 / dk ^ 2) * (Real.sin (dk * L / 2)) ^ 2) := by
            rw [length_sq_mul_sinc_sq dk L hdk]
    _ = eta * I1 ^ 2 * (4 / dk ^ 2) * (Real.sin (dk * L / 2)) ^ 2 := by ring

/-- A nonzero integer multiple of π cannot be zero; used to justify the
    `sinc_of_ne_zero` branch at the zero-conversion locus. -/
theorem int_mul_pi_ne_zero (m : ℤ) (hm : m ≠ 0) : (m : ℝ) * Real.pi ≠ 0 := by
  intro hzero
  rcases mul_eq_zero.mp hzero with hm0 | hpi
  · exact hm (Int.cast_injective (α := ℝ) hm0)
  · exact Real.pi_ne_zero hpi

/-- At Δk L / 2 = m π with m ≠ 0 the sinc factor vanishes, hence I₂ = 0. -/
theorem shgIntensity_zero_of_phaseMismatchZero (eta I1 dk L : ℝ) (hdk : dk ≠ 0)
    (hz : PhaseMismatchZero dk L) : shgIntensity eta I1 L dk = 0 := by
  rcases hz with ⟨m, hm, hmL⟩
  have hx : dk * L / 2 ≠ 0 := by
    rw [hmL]
    exact int_mul_pi_ne_zero m hm
  have hsinc : Real.sinc (dk * L / 2) = 0 := by
    rw [Real.sinc_of_ne_zero hx, hmL]
    simp [Real.sin_int_mul_pi]
  simp [shgIntensity, hsinc]

/-- Bounded oscillatory conversion under fixed nonzero mismatch. -/
theorem shgIntensity_abs_le_mismatch (eta I1 dk : ℝ) (hdk : dk ≠ 0) (L : ℝ) :
    |shgIntensity eta I1 L dk| ≤ |eta| * I1 ^ 2 * 4 / dk ^ 2 := by
  rw [shgIntensity_eq_sin_form eta I1 dk L hdk]
  let F : ℝ := |eta| * I1 ^ 2 * (4 / dk ^ 2)
  have hF : 0 ≤ F := by
    dsimp [F]
    positivity
  have hsin : (Real.sin (dk * L / 2)) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  calc
    |eta * I1 ^ 2 * (4 / dk ^ 2) * (Real.sin (dk * L / 2)) ^ 2|
        = F * (Real.sin (dk * L / 2)) ^ 2 := by
            dsimp [F]
            rw [abs_mul, abs_mul, abs_mul]
            rw [abs_of_nonneg (sq_nonneg I1),
                abs_of_nonneg (by positivity : 0 ≤ 4 / dk ^ 2),
                abs_of_nonneg (sq_nonneg (Real.sin (dk * L / 2)))]
    _ ≤ F * 1 := mul_le_mul_of_nonneg_left hsin hF
    _ = |eta| * I1 ^ 2 * 4 / dk ^ 2 := by
            dsimp [F]
            ring

/-- Non-vacuity: an explicit matched value and an explicit mismatch zero. -/
theorem shg_nontrivial_witness : NontrivialityStatement := by
  constructor
  · norm_num [shgIntensity]
  · refine ⟨Real.pi, Real.pi_ne_zero, ?_⟩
    exact shgIntensity_zero_of_phaseMismatchZero 1 2 2 Real.pi (by norm_num)
      ⟨1, by norm_num, by ring⟩

/-- Strict quadratic growth at phase matching (not a definition expansion). -/
theorem shg_quadratic_growth (L1 L2 : ℝ) (hL1 : 0 ≤ L1) (h12 : L1 < L2) :
    shgIntensity 1 1 L1 0 < shgIntensity 1 1 L2 0 := by
  simp [shgIntensity]
  have hL2 : 0 < L2 := lt_of_le_of_lt hL1 h12
  nlinarith [mul_pos (sub_pos.mpr h12) (add_pos_of_nonneg_of_pos hL1 hL2)]

end SHG

/-
  Theory.lean -- entry point for TH-000103 (SHG phase matching).
  Lean 4.36.0 / mathlib v4.36.0.
-/

set_option maxHeartbeats 0

noncomputable section

namespace SHG

theorem phaseMatchingStatement : PhaseMatchingStatement := by
  intro eta I1 L
  exact shgIntensity_matched eta I1 L

theorem phaseMatchingDeltaKStatement :
    ∀ (eta I1 L k1 k2 : ℝ), deltaK k1 k2 = 0 →
      shgIntensity eta I1 L (deltaK k1 k2) = eta * I1 ^ 2 * L ^ 2 := by
  intro eta I1 L k1 k2 h
  exact shgIntensity_of_deltaK_zero eta I1 L k1 k2 h

theorem zeroLocusStatement : ZeroLocusStatement := by
  intro eta I1 dk L hdk hz
  exact shgIntensity_zero_of_phaseMismatchZero eta I1 dk L hdk hz

theorem mismatchBoundStatement : MismatchBoundStatement := by
  intro eta I1 dk hdk L
  exact shgIntensity_abs_le_mismatch eta I1 dk hdk L

theorem deltaKStatement : DeltaKStatement := by
  intro k1 k2
  rfl

theorem nontrivialityStatement : NontrivialityStatement := shg_nontrivial_witness

theorem quadraticGrowthStatement : QuadraticGrowthStatement := by
  intro L1 L2 hL1 h12
  exact shg_quadratic_growth L1 L2 hL1 h12

/-- Packaged result: all claims of the Theory Card that are formalized here. -/
theorem shg_theorem :
    PhaseMatchingStatement ∧ ZeroLocusStatement ∧ MismatchBoundStatement ∧
      DeltaKStatement ∧ QuadraticGrowthStatement ∧ NontrivialityStatement := by
  exact ⟨phaseMatchingStatement, zeroLocusStatement, mismatchBoundStatement,
    deltaKStatement, quadraticGrowthStatement, nontrivialityStatement⟩

end SHG
