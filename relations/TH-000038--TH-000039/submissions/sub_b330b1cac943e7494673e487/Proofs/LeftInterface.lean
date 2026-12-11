/-
ChemLean relation task job_dc09d314b69f060262e11c01 — LEFT interface copy.

Source: theory_no TH-000038 (Stern–Volmer Quenching), version 3,
submission_id sub_d2e369141c46dba5fd34e9ae,
repo_path theories/TH-000038/v3/submissions/sub_d2e369141c46dba5fd34e9ae,
repo_commit 4707142d96cfd511b2083d739f44aa113c25afdc.

Declarations are copied from the accepted formalization's Definitions.lean,
Proofs/Algebra.lean and Statements.lean; names and signatures are unchanged.
Only the intra-package `import` lines were hoisted to the top.  Namespace:
`SternVolmer`.

The card's model is purely dynamic quenching of a single fluorophore
population: `k(q) = k0 + kq*q`, `I0/I = k(q)/k0 = 1 + K_SV*q` with
`K_SV = kq/k0`, for `k0 ≠ 0`.

Units: q is mol/L, k0 is s^-1, kq is M^-1 s^-1, K_SV is M^-1; the ratio is
dimensionless.  Lean reals carry no unit conversion or activity correction.
-/
import ChemLean.Kernel.Response
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SternVolmer

open ChemLean.Kernel

noncomputable section

/-! ### Definitions (verbatim names and signatures) -/

def totalDecayRate (k0 kq q : ℝ) : ℝ :=
  k0 + kq * q

def sternVolmerConstant (k0 kq : ℝ) : ℝ :=
  kq / k0

def sternVolmerRatio (k0 kq q : ℝ) : ℝ :=
  totalDecayRate k0 kq q / k0

def intrinsicLifetime (k0 : ℝ) : ℝ :=
  1 / k0

def quenchedLifetime (k0 kq q : ℝ) : ℝ :=
  1 / totalDecayRate k0 kq q

def lifetimeRatio (k0 kq q : ℝ) : ℝ :=
  intrinsicLifetime k0 / quenchedLifetime k0 kq q

def sternVolmerConvention : QuantityConvention where
  symbol := "I0/I"
  unit := "1"
  reference := "zero quencher concentration q = 0"

def sternVolmerResponse (k0 kq : ℝ) : AffineResponse where
  slope := sternVolmerConstant k0 kq
  intercept := 1
  convention := sternVolmerConvention

/-! ### Algebraic proofs (verbatim names and signatures) -/

theorem ratio_eq_one_add (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq q = 1 + sternVolmerConstant k0 kq * q := by
  unfold sternVolmerRatio totalDecayRate sternVolmerConstant
  field_simp [hk0]

theorem ratio_eq_response (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq q = (sternVolmerResponse k0 kq).response q := by
  rw [ratio_eq_one_add k0 kq q hk0]
  unfold sternVolmerResponse AffineResponse.response
  ring

theorem ratio_zero (k0 kq : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq 0 = 1 := by
  rw [ratio_eq_one_add k0 kq 0 hk0]
  ring

theorem two_point_slope_eq (k0 kq : ℝ) (hk0 : k0 ≠ 0) {q1 q2 : ℝ}
    (h : q1 ≠ q2) :
    (sternVolmerRatio k0 kq q2 - sternVolmerRatio k0 kq q1) / (q2 - q1)
      = sternVolmerConstant k0 kq := by
  rw [ratio_eq_response k0 kq q2 hk0, ratio_eq_response k0 kq q1 hk0]
  exact AffineResponse.two_point_slope (sternVolmerResponse k0 kq) h

theorem ratio_sub_one_eq (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq q - 1 = sternVolmerConstant k0 kq * q := by
  rw [ratio_eq_one_add k0 kq q hk0]
  ring

theorem lifetimeRatio_eq_ratio (k0 kq q : ℝ) (hk0 : k0 ≠ 0)
    (hq : totalDecayRate k0 kq q ≠ 0) :
    lifetimeRatio k0 kq q = sternVolmerRatio k0 kq q := by
  unfold lifetimeRatio intrinsicLifetime quenchedLifetime sternVolmerRatio
  field_simp [hk0, hq]

theorem lifetimeRatio_eq_one_add (k0 kq q : ℝ) (hk0 : k0 ≠ 0)
    (hq : totalDecayRate k0 kq q ≠ 0) :
    lifetimeRatio k0 kq q = 1 + sternVolmerConstant k0 kq * q := by
  rw [lifetimeRatio_eq_ratio k0 kq q hk0 hq, ratio_eq_one_add k0 kq q hk0]

theorem ratio_gt_one_of_pos (k0 kq q : ℝ) (hk0 : 0 < k0) (hkq : 0 < kq)
    (hq : 0 < q) :
    1 < sternVolmerRatio k0 kq q := by
  rw [ratio_eq_one_add k0 kq q (ne_of_gt hk0)]
  have hpos : 0 < sternVolmerConstant k0 kq * q :=
    mul_pos (div_pos hkq hk0) hq
  linarith

theorem ratio_strictMono_of_pos (k0 kq : ℝ) (hk0 : 0 < k0) (hkq : 0 < kq) :
    StrictMono (fun q => sternVolmerRatio k0 kq q) := by
  intro q1 q2 h12
  change sternVolmerRatio k0 kq q1 < sternVolmerRatio k0 kq q2
  rw [ratio_eq_one_add k0 kq q1 (ne_of_gt hk0),
    ratio_eq_one_add k0 kq q2 (ne_of_gt hk0)]
  have hpos : 0 < sternVolmerConstant k0 kq := div_pos hkq hk0
  have hmul : sternVolmerConstant k0 kq * q1 < sternVolmerConstant k0 kq * q2 :=
    mul_lt_mul_of_pos_left h12 hpos
  linarith

theorem k0_zero_counterexample :
    sternVolmerRatio 0 1 1 ≠ 1 + sternVolmerConstant 0 1 * 1 := by
  norm_num [sternVolmerRatio, totalDecayRate, sternVolmerConstant]

/-! ### Card-level statements (verbatim names and signatures) -/

theorem sternVolmer_ratio_eq (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq q = 1 + sternVolmerConstant k0 kq * q :=
  ratio_eq_one_add k0 kq q hk0

theorem sternVolmer_ratio_eq_response (k0 kq q : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq q = (sternVolmerResponse k0 kq).response q :=
  ratio_eq_response k0 kq q hk0

theorem sternVolmer_intercept (k0 kq : ℝ) (hk0 : k0 ≠ 0) :
    sternVolmerRatio k0 kq 0 = 1 :=
  ratio_zero k0 kq hk0

theorem sternVolmer_two_point_slope (k0 kq : ℝ) (hk0 : k0 ≠ 0)
    {q1 q2 : ℝ} (h : q1 ≠ q2) :
    (sternVolmerRatio k0 kq q2 - sternVolmerRatio k0 kq q1) / (q2 - q1)
      = sternVolmerConstant k0 kq :=
  two_point_slope_eq k0 kq hk0 h

theorem sternVolmer_lifetime_ratio_eq (k0 kq q : ℝ) (hk0 : k0 ≠ 0)
    (hq : totalDecayRate k0 kq q ≠ 0) :
    lifetimeRatio k0 kq q = 1 + sternVolmerConstant k0 kq * q :=
  lifetimeRatio_eq_one_add k0 kq q hk0 hq

theorem sternVolmer_ratio_gt_one (k0 kq q : ℝ) (hk0 : 0 < k0) (hkq : 0 < kq)
    (hq : 0 < q) :
    1 < sternVolmerRatio k0 kq q :=
  ratio_gt_one_of_pos k0 kq q hk0 hkq hq

theorem sternVolmer_ratio_strictMono (k0 kq : ℝ) (hk0 : 0 < k0) (hkq : 0 < kq) :
    StrictMono (fun q => sternVolmerRatio k0 kq q) :=
  ratio_strictMono_of_pos k0 kq hk0 hkq

end

end SternVolmer
