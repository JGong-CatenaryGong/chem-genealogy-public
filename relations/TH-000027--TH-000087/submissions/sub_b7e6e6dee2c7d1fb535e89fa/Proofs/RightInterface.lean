/-
  Relation interface copy — RIGHT endpoint.
  theory_no : TH-000087
  version   : 3
  submission: sub_04525a6ce697185b75ba959f
  repo      : theories/TH-000087/v3/submissions/sub_04525a6ce697185b75ba959f
  sources   : Definitions.lean, Proofs.lean, Statements.lean
  statement_hash : 351beb1af4a02e88cb6b48c500aa3f26f1abb2e9d4bd678de3ec91676ec41807

  This file is a verbatim copy of the declared interface of TH-000087
  (Franck–Condon factors and the Huang–Rhys Poisson distribution /
  Franck–Condon因子与Huang–Rhys Poisson分布), restricted to the declarations that the
  relation analysis actually consumes.  Every declaration name and signature is kept
  exactly as in the accepted submission; the only edits are the module header, the
  removal of unused imports (no `import Mathlib`), and the concatenation of the three
  source modules.

  本文件是 TH-000087 已接受接口的逐字副本，仅保留关系分析实际用到的声明；
  声明名与签名与已接受提交完全一致，只改动了模块头、删除了未使用的 import
  （未使用 `import Mathlib` 全量导入），并把三个源模块拼接在一起。
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FCPOIS

open scoped BigOperators
open ChemLean.Kernel

noncomputable section

/-! ### The Poisson form of the Franck–Condon intensities -/

/-- Franck–Condon intensity `P_v = e^{-S} S^v / v!` out of the initial vibrational
    ground state, as a function of the dimensionless Huang–Rhys factor `S` and the
    final vibrational quantum number `v`.  `P_v` is the squared vibrational overlap
    `|⟨v'|0⟩|²`. -/
def fcIntensity (S : ℝ) (v : ℕ) : ℝ :=
  Real.exp (-S) * (S ^ v / (v.factorial : ℝ))

/-- The card's first display of the Huang–Rhys factor:
    `S = m ω (Δq)² / (2 ħ)`. -/
def huangRhysFromGeometry (m ω Δq hbar : ℝ) : ℝ :=
  m * ω * Δq ^ 2 / (2 * hbar)

/-- The card's second display of the Huang–Rhys factor: `S = λ / (ħ ω)`. -/
def huangRhysFromReorganization (lambda hbarOmega : ℝ) : ℝ :=
  lambda / hbarOmega

/-- Reduced Planck constant `ħ = h / (2π)` built on the shared kernel interface
    `ChemLean.Kernel.PhysicalConstants`. -/
def reducedPlanck (C : PhysicalConstants) : ℝ :=
  C.h / (2 * Real.pi)

theorem reducedPlanck_pos (C : PhysicalConstants) : 0 < reducedPlanck C := by
  unfold reducedPlanck
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  exact div_pos C.h_pos hp

theorem reducedPlanck_ne_zero (C : PhysicalConstants) : reducedPlanck C ≠ 0 :=
  ne_of_gt (reducedPlanck_pos C)

/-! ### The displaced, equal-frequency harmonic model -/

/-- Displaced, equal-frequency harmonic vibronic model (TH-000087). -/
structure DisplacedEqualFrequencyModel where
  /-- Shared kernel physical constants (in particular the Planck constant). -/
  consts : PhysicalConstants
  /-- Common mass `m` of the two surfaces. -/
  m : ℝ
  /-- Common angular frequency `ω` of the two surfaces. -/
  ω : ℝ
  /-- Displacement `Δq` between the two equilibrium positions. -/
  Δq : ℝ
  mass_pos : 0 < m
  omega_pos : 0 < ω

namespace DisplacedEqualFrequencyModel

variable (M : DisplacedEqualFrequencyModel)

/-- Reduced Planck constant `ħ = h/(2π)` of the model. -/
def hbar : ℝ := reducedPlanck M.consts

theorem hbar_pos : 0 < M.hbar := reducedPlanck_pos M.consts

theorem hbar_ne_zero : M.hbar ≠ 0 := ne_of_gt M.hbar_pos

/-- Dimensionless displacement (Huang–Rhys factor) `S = m ω (Δq)²/(2ħ)`. -/
def S : ℝ := M.m * M.ω * M.Δq ^ 2 / (2 * M.hbar)

/-- `S` is the card's geometric display `huangRhysFromGeometry`. -/
theorem S_eq_geometry : M.S = huangRhysFromGeometry M.m M.ω M.Δq M.hbar := rfl

/-- Reorganization energy of the displaced oscillator, `λ = m ω² (Δq)² / 2`. -/
def reorganizationEnergy : ℝ := M.m * M.ω ^ 2 * M.Δq ^ 2 / 2

/-- The card's equality `S = λ/(ħω) = m ω (Δq)²/(2ħ)`. -/
theorem S_eq_lambda_div : M.S = M.reorganizationEnergy / (M.hbar * M.ω) := by
  unfold S reorganizationEnergy
  have hm : M.hbar ≠ 0 := M.hbar_ne_zero
  have hw : M.ω ≠ 0 := ne_of_gt M.omega_pos
  field_simp

/-- The reorganization energy is nonnegative. -/
theorem reorganizationEnergy_nonneg : 0 ≤ M.reorganizationEnergy := by
  have hm : 0 < M.m := M.mass_pos
  have hw : 0 < M.ω := M.omega_pos
  unfold reorganizationEnergy
  positivity

/-- The Huang–Rhys factor is nonnegative. -/
theorem S_nonneg : 0 ≤ M.S := by
  have hm : 0 < M.m := M.mass_pos
  have hw : 0 < M.ω := M.omega_pos
  have hh : 0 < M.hbar := M.hbar_pos
  unfold S
  positivity

/-- With no displacement the Huang–Rhys factor vanishes. -/
theorem S_eq_zero_iff : M.S = 0 ↔ M.Δq = 0 := by
  have hS : M.S = (M.m * M.ω / (2 * M.hbar)) * M.Δq ^ 2 := by
    unfold S
    ring
  have hc : M.m * M.ω / (2 * M.hbar) ≠ 0 := by
    have hm : 0 < M.m := M.mass_pos
    have hw : 0 < M.ω := M.omega_pos
    have hh : 0 < M.hbar := M.hbar_pos
    have : 0 < M.m * M.ω / (2 * M.hbar) := by positivity
    exact ne_of_gt this
  rw [hS]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hc
    · have h2 : M.Δq * M.Δq = 0 := by simpa [pow_two] using h
      exact (mul_eq_zero.mp h2).elim id id
  · intro h
    rw [h]
    ring

/-- The Franck–Condon intensity of the model, `P_v = e^{-S} S^v / v!`. -/
def intensity (v : ℕ) : ℝ := fcIntensity M.S v

/-- The model's intensity is the Poisson weight of its Huang–Rhys factor. -/
theorem intensity_eq (v : ℕ) : M.intensity v = fcIntensity M.S v := rfl

end DisplacedEqualFrequencyModel

/-! ### The exponential series and the normalization (source: Proofs.lean) -/

/-- The exponential series: `∑_{n} x^n / n! = e^x` for real `x`. -/
theorem hasSum_exp_series (x : ℝ) :
    HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  exact (Real.summable_pow_div_factorial x).hasSum

/-- The Franck–Condon intensities sum to one: `∑_v P_v = 1`, in `HasSum` form. -/
theorem hasSum_fcIntensity (S : ℝ) : HasSum (fcIntensity S) 1 := by
  have h := (hasSum_exp_series S).mul_left (Real.exp (-S))
  have hv : Real.exp (-S) * Real.exp S = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rwa [hv] at h

/-- The generating function of the Franck–Condon intensities:
    `∑_v P_v z^v = e^{S(z-1)}`. -/
theorem hasSum_fcIntensity_mul_pow (S z : ℝ) :
    HasSum (fun v : ℕ => fcIntensity S v * z ^ v) (Real.exp (S * (z - 1))) := by
  have h := (hasSum_exp_series (S * z)).mul_left (Real.exp (-S))
  have hfun : (fun v : ℕ => fcIntensity S v * z ^ v)
      = fun v : ℕ => Real.exp (-S) * ((S * z) ^ v / (v.factorial : ℝ)) := by
    funext v
    rw [fcIntensity, mul_pow]
    have hf : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero v
    field_simp
  have hval : Real.exp (-S) * Real.exp (S * z) = Real.exp (S * (z - 1)) := by
    rw [← Real.exp_add]
    ring_nf
  rw [hval] at h
  rw [hfun]
  exact h

/-! ### Shift identities for the factorial denominator -/

/-- Shift identity `(v+1) P_{v+1} = S P_v`. -/
theorem fcIntensity_succ_mul (S : ℝ) (v : ℕ) :
    ((v + 1 : ℕ) : ℝ) * fcIntensity S (v + 1) = S * fcIntensity S v := by
  rw [fcIntensity, fcIntensity, Nat.factorial_succ]
  have h1 : ((v : ℝ) + 1) ≠ 0 := by positivity
  have h2 : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero v
  push_cast
  field_simp
  rw [pow_succ]
  ring

/-- Two-step shift identity `(v+2)(v+1) P_{v+2} = S² P_v`. -/
theorem fcIntensity_two_succ_mul (S : ℝ) (v : ℕ) :
    ((v + 2 : ℕ) : ℝ) * ((v + 1 : ℕ) : ℝ) * fcIntensity S (v + 2) = S ^ 2 * fcIntensity S v := by
  rw [fcIntensity, fcIntensity, Nat.factorial_succ (v + 1), Nat.factorial_succ v]
  have h1 : ((v : ℝ) + 2) ≠ 0 := by positivity
  have h2 : ((v : ℝ) + 1) ≠ 0 := by positivity
  have h3 : (v.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero v
  push_cast
  field_simp
  rw [pow_add]
  ring

/-! ### The moments -/

/-- The mean vibrational excitation equals the Huang–Rhys factor: `∑_v v P_v = S`. -/
theorem hasSum_fcIntensity_mean (S : ℝ) :
    HasSum (fun v : ℕ => (v : ℝ) * fcIntensity S v) S := by
  have hshift : HasSum (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * fcIntensity S (n + 1)) S := by
    have h : HasSum (fun n : ℕ => S * fcIntensity S n) (S * 1) :=
      (hasSum_fcIntensity S).mul_left S
    rw [mul_one] at h
    have hfun : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * fcIntensity S (n + 1))
        = fun n : ℕ => S * fcIntensity S n := by
      funext n
      exact fcIntensity_succ_mul S n
    rw [hfun]
    exact h
  have h := (hasSum_nat_add_iff (f := fun v : ℕ => (v : ℝ) * fcIntensity S v) 1).mp hshift
  simpa using h

/-- The falling-factorial moment: `∑_v v (v-1) P_v = S²`. -/
theorem hasSum_fcIntensity_factorialMoment (S : ℝ) :
    HasSum (fun v : ℕ => ((v : ℝ) * ((v : ℝ) - 1)) * fcIntensity S v) (S ^ 2) := by
  have hshift : HasSum
      (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * fcIntensity S (n + 2))
      (S ^ 2) := by
    have h : HasSum (fun n : ℕ => S ^ 2 * fcIntensity S n) (S ^ 2 * 1) :=
      (hasSum_fcIntensity S).mul_left (S ^ 2)
    rw [mul_one] at h
    have hfun : (fun n : ℕ => (((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 1)) * fcIntensity S (n + 2))
        = fun n : ℕ => S ^ 2 * fcIntensity S n := by
      funext n
      rw [← fcIntensity_two_succ_mul S n]
      push_cast
      ring
    rw [hfun]
    exact h
  have h := (hasSum_nat_add_iff
    (f := fun v : ℕ => ((v : ℝ) * ((v : ℝ) - 1)) * fcIntensity S v) 2).mp hshift
  have hsum : (∑ i ∈ Finset.range 2, ((i : ℝ) * ((i : ℝ) - 1)) * fcIntensity S i) = 0 := by
    simp [Finset.sum_range_succ]
  rw [hsum] at h
  simpa using h

/-- The second moment: `∑_v v² P_v = S² + S`. -/
theorem hasSum_fcIntensity_secondMoment (S : ℝ) :
    HasSum (fun v : ℕ => (v : ℝ) ^ 2 * fcIntensity S v) (S ^ 2 + S) := by
  have h := (hasSum_fcIntensity_factorialMoment S).add (hasSum_fcIntensity_mean S)
  have hfun : (fun v : ℕ => (v : ℝ) ^ 2 * fcIntensity S v)
      = fun v : ℕ => ((v : ℝ) * ((v : ℝ) - 1)) * fcIntensity S v + (v : ℝ) * fcIntensity S v := by
    funext v
    ring
  rw [hfun]
  exact h

/-- The variance equals the Huang–Rhys factor: `∑_v (v - S)² P_v = S`. -/
theorem hasSum_fcIntensity_variance (S : ℝ) :
    HasSum (fun v : ℕ => ((v : ℝ) - S) ^ 2 * fcIntensity S v) S := by
  have h2 := hasSum_fcIntensity_secondMoment S
  have h1 := (hasSum_fcIntensity_mean S).mul_left (2 * S)
  have h0 := (hasSum_fcIntensity S).mul_left (S ^ 2)
  have h := (h2.sub h1).add h0
  have hval : (S ^ 2 + S) - 2 * S * S + S ^ 2 * 1 = S := by ring
  rw [hval] at h
  have hfun : (fun v : ℕ => ((v : ℝ) - S) ^ 2 * fcIntensity S v)
      = fun v : ℕ =>
          ((v : ℝ) ^ 2 * fcIntensity S v - (2 * S) * ((v : ℝ) * fcIntensity S v))
            + S ^ 2 * fcIntensity S v := by
    funext v
    ring
  rw [hfun]
  exact h

/-! ### The four identities of the card (source: Statements.lean) -/

/-- The exact sum rule `∑_{v=0}^∞ P_v = 1`. -/
theorem fcIntensity_tsum_sum (S : ℝ) : ∑' v : ℕ, fcIntensity S v = 1 :=
  (hasSum_fcIntensity S).tsum_eq

/-- The generating function `∑_v P_v z^v = e^{S(z-1)}`. -/
theorem fcIntensity_generating (S z : ℝ) :
    ∑' v : ℕ, fcIntensity S v * z ^ v = Real.exp (S * (z - 1)) :=
  (hasSum_fcIntensity_mul_pow S z).tsum_eq

/-- The mean `∑_v v P_v = S`. -/
theorem fcIntensity_tsum_mean (S : ℝ) :
    ∑' v : ℕ, (v : ℝ) * fcIntensity S v = S :=
  (hasSum_fcIntensity_mean S).tsum_eq

/-- The second moment `∑_v v² P_v = S² + S`. -/
theorem fcIntensity_tsum_secondMoment (S : ℝ) :
    ∑' v : ℕ, (v : ℝ) ^ 2 * fcIntensity S v = S ^ 2 + S :=
  (hasSum_fcIntensity_secondMoment S).tsum_eq

/-- The variance `∑_v (v - S)² P_v = S`. -/
theorem fcIntensity_tsum_variance (S : ℝ) :
    ∑' v : ℕ, ((v : ℝ) - S) ^ 2 * fcIntensity S v = S :=
  (hasSum_fcIntensity_variance S).tsum_eq

/-- Poisson signature: the variance equals the mean. -/
theorem fcIntensity_variance_eq_mean (S : ℝ) :
    ∑' v : ℕ, ((v : ℝ) - S) ^ 2 * fcIntensity S v =
      ∑' v : ℕ, (v : ℝ) * fcIntensity S v := by
  rw [fcIntensity_tsum_variance, fcIntensity_tsum_mean]

/-! ### Probability interpretation -/

/-- For nonnegative `S` every Franck–Condon intensity is nonnegative. -/
theorem fcIntensity_nonneg (S : ℝ) (hS : 0 ≤ S) (v : ℕ) : 0 ≤ fcIntensity S v := by
  have h1 : 0 < Real.exp (-S) := Real.exp_pos _
  have h2 : 0 ≤ S ^ v := pow_nonneg hS v
  have h3 : 0 < (v.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos v
  unfold fcIntensity
  positivity

/-- For positive `S` every Franck–Condon intensity is strictly positive. -/
theorem fcIntensity_pos (S : ℝ) (hS : 0 < S) (v : ℕ) : 0 < fcIntensity S v := by
  have h1 : 0 < Real.exp (-S) := Real.exp_pos _
  have h2 : 0 < S ^ v := pow_pos hS v
  have h3 : 0 < (v.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos v
  unfold fcIntensity
  positivity

/-- For nonnegative `S` every Franck–Condon intensity is at most one. -/
theorem fcIntensity_le_one (S : ℝ) (hS : 0 ≤ S) (v : ℕ) : fcIntensity S v ≤ 1 := by
  have hsum : Summable (fcIntensity S) := (hasSum_fcIntensity S).summable
  have hnonneg : ∀ i, 0 ≤ fcIntensity S i := fun i => fcIntensity_nonneg S hS i
  have h := hsum.sum_le_tsum ({v} : Finset ℕ) (fun i _ => hnonneg i)
  rwa [Finset.sum_singleton, fcIntensity_tsum_sum] at h

/-- For nonnegative `S` the intensities of the single level `v` lie in `[0, 1]`. -/
theorem fcIntensity_mem_unitInterval (S : ℝ) (hS : 0 ≤ S) (v : ℕ) :
    0 ≤ fcIntensity S v ∧ fcIntensity S v ≤ 1 :=
  ⟨fcIntensity_nonneg S hS v, fcIntensity_le_one S hS v⟩

/-! ### Instantiation on the displaced equal-frequency model -/

namespace DisplacedEqualFrequencyModel

variable (M : DisplacedEqualFrequencyModel)

/-- The card's sum rule for the model's intensities. -/
theorem tsum_intensity (v : ℕ) : M.intensity v = fcIntensity M.S v := rfl

/-- The card's sum rule for the model: `∑_v P_v = 1`. -/
theorem tsum_sum : ∑' v : ℕ, M.intensity v = 1 :=
  fcIntensity_tsum_sum M.S

/-- The card's generating function for the model. -/
theorem tsum_generating (z : ℝ) :
    ∑' v : ℕ, M.intensity v * z ^ v = Real.exp (M.S * (z - 1)) :=
  fcIntensity_generating M.S z

/-- The card's mean identity for the model: `∑_v v P_v = S`. -/
theorem tsum_mean : ∑' v : ℕ, (v : ℝ) * M.intensity v = M.S :=
  fcIntensity_tsum_mean M.S

/-- The card's variance identity for the model: `∑_v (v-S)² P_v = S`. -/
theorem tsum_variance :
    ∑' v : ℕ, ((v : ℝ) - M.S) ^ 2 * M.intensity v = M.S :=
  fcIntensity_tsum_variance M.S

/-- The mean vibrational excitation expressed through the geometry of the model. -/
theorem tsum_mean_eq_geometry :
    ∑' v : ℕ, (v : ℝ) * M.intensity v = huangRhysFromGeometry M.m M.ω M.Δq M.hbar := by
  rw [tsum_mean, S_eq_geometry]

/-- The card's two displayed formulas for the Huang–Rhys factor agree. -/
theorem huangRhys_displays_agree :
    huangRhysFromReorganization M.reorganizationEnergy (M.hbar * M.ω) = M.S := by
  rw [huangRhysFromReorganization, ← S_eq_lambda_div]

/-- The mean vibrational excitation expressed through the reorganization energy. -/
theorem tsum_mean_eq_reorganization :
    ∑' v : ℕ, (v : ℝ) * M.intensity v =
      huangRhysFromReorganization M.reorganizationEnergy (M.hbar * M.ω) := by
  rw [tsum_mean, ← huangRhys_displays_agree]

/-- With no displacement (`Δq = 0`) the Huang–Rhys factor vanishes. -/
theorem S_eq_zero_of_no_displacement (h : M.Δq = 0) : M.S = 0 :=
  (S_eq_zero_iff M).mpr h

end DisplacedEqualFrequencyModel

/-! ### Non-triviality witnesses (source: Statements.lean) -/

/-- At zero displacement the intensities collapse to the delta distribution at `v = 0`. -/
theorem nt_delta_at_zero : fcIntensity 0 0 = 1 ∧ ∀ v : ℕ, fcIntensity 0 (v + 1) = 0 := by
  constructor
  · unfold fcIntensity
    simp
  · intro v
    unfold fcIntensity
    simp

/-- At `S = 2` the first three intensities take the concrete values
    `P_0 = e^{-2}`, `P_1 = 2 e^{-2}`, `P_2 = 2 e^{-2}`. -/
theorem nt_values_at_two :
    fcIntensity 2 0 = Real.exp (-2) ∧
      fcIntensity 2 1 = 2 * Real.exp (-2) ∧
      fcIntensity 2 2 = 2 * Real.exp (-2) := by
  have h0 : fcIntensity 2 0 = Real.exp (-2) := by unfold fcIntensity; norm_num
  have h1 : fcIntensity 2 1 = 2 * Real.exp (-2) := by unfold fcIntensity; norm_num; ring
  have h2 : fcIntensity 2 2 = 2 * Real.exp (-2) := by unfold fcIntensity; norm_num; ring
  exact ⟨h0, h1, h2⟩

/-- At `S = 1` the mean and the variance are both one. -/
theorem nt_unit_mean_variance :
    (∑' v : ℕ, (v : ℝ) * fcIntensity 1 v = 1) ∧
      (∑' v : ℕ, ((v : ℝ) - 1) ^ 2 * fcIntensity 1 v = 1) :=
  ⟨fcIntensity_tsum_mean 1, fcIntensity_tsum_variance 1⟩

/-- The probability at `S = 2` and `v = 0` is strictly between zero and one. -/
theorem nt_probability_strict : 0 < fcIntensity 2 0 ∧ fcIntensity 2 0 < 1 := by
  constructor
  · exact fcIntensity_pos 2 (by norm_num) 0
  · have h : fcIntensity 2 0 = Real.exp (-2) := nt_values_at_two.1
    rw [h]
    calc Real.exp (-2) < Real.exp 0 := by rw [Real.exp_lt_exp]; norm_num
      _ = 1 := Real.exp_zero

end

end FCPOIS
