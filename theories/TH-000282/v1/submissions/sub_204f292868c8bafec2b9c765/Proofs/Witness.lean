import Statements
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Non-vacuity witness and nontriviality checks for Gouy–Chapman theory (TH-000282)

For the concrete parameters `z = 1`, `e = 1`, `n_b = 1/2`, `ε = 1`, `T = 1`, `k_B = 1`,
the nonlinear Poisson–Boltzmann equation reduces to `ψ''(x) = sinh(ψ(x))`, whose exact
solution decaying to `0` at infinity with surface value `2 ln 3` is

`ψ_w(x) = 2 (ln(1 + w(x)) - ln(1 - w(x)))`, `w(x) = (1/2) e^{-x}`.

This module proves that `witnessPsi` satisfies all hypotheses of the main theorems:
it is differentiable on `x ≥ 0` (and at `x = 0` in the two-sided sense), its derivative
`deriv witnessPsi` is differentiable on `x ≥ 0`, it solves `ψ''(x) = sinh(ψ(x))` for
every `x > 0`, and `ψ_w(x) → 0`, `ψ_w'(x) → 0` as `x → ∞`.  Its surface values are

`ψ_w(0) = 2 ln 3`, `ψ_w'(0) = -8/3`, `σ_s = -ψ_w'(0) = 8/3`,

and the Grahame right-hand side evaluates to `√4 · sinh(ln 3) = 2 · (4/3) = 8/3`, giving
independent agreement on a concrete nonzero solution.

中文摘要：本模块给出非平凡具体见证参数（`z = 1`、`e = 1`、`n_b = 1/2`、`ε = 1`、`T = 1`、`k_B = 1`）
下的精确 Gouy–Chapman 解 `ψ_w(x) = 2(ln(1+w(x)) - ln(1-w(x)))`（其中 `w(x) = e^{-x}/2`），
证明它满足主定理的全部假设（半直线可微、导数可微、`x > 0` 上满足 `ψ'' = sinh ψ`、远场
`ψ, ψ' → 0`、表面值 `ψ(0) = 2 ln 3`）。在表面处精确算得 `ψ_w'(0) = -8/3`、
`σ_s = 8/3`，而 Grahame 右端独立算得 `√4 · sinh(ln 3) = 8/3`，从而以非零解析解验证主定理前提
可满足且结论非平凡（非零、非纯定义展开）。
-/

namespace GOUYCHAP

open Filter Set
open scoped Topology

noncomputable section

/-- Concrete kernel physical constants used by the witness (all equal to `1`, satisfying
the kernel positivity and `R = N_A k_B`, `F = N_A e` constraints). -/
def witnessConstants : ChemLean.Kernel.PhysicalConstants where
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

/-- Witness envelope `w(x) = (1/2) e^{-x}`. -/
def witnessW (x : ℝ) : ℝ := (1 / 2) * Real.exp (-x)

/-- Concrete Gouy–Chapman potential profile for the witness parameters. -/
def witnessPsi (x : ℝ) : ℝ :=
  2 * (Real.log (1 + witnessW x) - Real.log (1 - witnessW x))

/-- Closed-form derivative of `witnessPsi` valid for all `x ≥ 0`:
`ψ_w'(x) = -4 w(x) / (1 - w(x)^2)`. -/
def witnessSlope (x : ℝ) : ℝ :=
  -4 * witnessW x / (1 - (witnessW x) ^ 2)

private lemma witnessW_pos (x : ℝ) : 0 < witnessW x := by
  unfold witnessW
  positivity

private lemma witnessW_le_half {x : ℝ} (hx : 0 ≤ x) : witnessW x ≤ 1 / 2 := by
  unfold witnessW
  have he : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

private lemma witnessW_lt_one {x : ℝ} (hx : 0 ≤ x) : witnessW x < 1 :=
  lt_of_le_of_lt (witnessW_le_half hx) (by norm_num)

private lemma witnessW_denom_ne {x : ℝ} (hx : 0 ≤ x) : (1 : ℝ) - (witnessW x) ^ 2 ≠ 0 := by
  have h1 := witnessW_pos x
  have h2 := witnessW_lt_one hx
  nlinarith

private lemma hasDerivAt_witnessW (x : ℝ) : HasDerivAt witnessW (-(witnessW x)) x := by
  have h0 := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  simp only [Function.comp_def] at h0
  have h1 := h0.const_mul (1 / 2 : ℝ)
  unfold witnessW
  exact h1.congr_deriv (by ring)

theorem hasDerivAt_witnessPsi {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt witnessPsi (witnessSlope x) x := by
  have hwpos := witnessW_pos x
  have hwlt := witnessW_lt_one hx
  have h1 : (1 : ℝ) + witnessW x ≠ 0 := by linarith
  have h2 : (1 : ℝ) - witnessW x ≠ 0 := by linarith
  have h12 := witnessW_denom_ne hx
  have hw := hasDerivAt_witnessW x
  have hplus : HasDerivAt (fun y => Real.log (1 + witnessW y)) (-(witnessW x) / (1 + witnessW x)) x :=
    (hw.const_add 1).log h1
  have hminus : HasDerivAt (fun y => Real.log (1 - witnessW y)) (witnessW x / (1 - witnessW x)) x :=
    (hw.const_sub 1).log h2 |>.congr_deriv (by ring)
  have hsub := (hplus.sub hminus).const_mul (2 : ℝ)
  unfold witnessPsi witnessSlope
  exact hsub.congr_deriv (by field_simp [h1, h2, h12]; ring)

theorem witnessPsi_deriv_eq_slope {x : ℝ} (hx : 0 ≤ x) :
    deriv witnessPsi x = witnessSlope x :=
  (hasDerivAt_witnessPsi hx).deriv

private lemma hasDerivAt_witnessSlope {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt witnessSlope
      (4 * witnessW x * (1 + witnessW x ^ 2) / (1 - (witnessW x) ^ 2) ^ 2) x := by
  have hw := hasDerivAt_witnessW x
  have hWne := witnessW_denom_ne hx
  have hnum : HasDerivAt (fun y => -4 * witnessW y) (-4 * (-(witnessW x))) x := hw.const_mul (-4)
  have hsq0 := hw.pow 2
  have hsq : HasDerivAt (fun y => (witnessW y) ^ 2) (2 * witnessW x * (-(witnessW x))) x := by
    exact hsq0.congr_deriv (by ring)
  have hden : HasDerivAt (fun y => 1 - (witnessW y) ^ 2)
      (-(2 * witnessW x * (-(witnessW x)))) x := hsq.const_sub 1
  have hdiv := hnum.div hden hWne
  unfold witnessSlope
  exact hdiv.congr_deriv (by field_simp [hWne]; ring)

private lemma sinh_log_profile {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) :
    Real.sinh (2 * (Real.log (1 + w) - Real.log (1 - w))) =
      4 * w * (1 + w ^ 2) / (1 - w ^ 2) ^ 2 := by
  have hA : (0 : ℝ) < 1 + w := by linarith
  have hB : (0 : ℝ) < 1 - w := by linarith
  have hAne : (1 + w) ≠ 0 := ne_of_gt hA
  have hBne : (1 - w) ≠ 0 := ne_of_gt hB
  have hWne : (1 - w ^ 2) ≠ 0 := by nlinarith
  have hsub : Real.exp (Real.log (1 + w) - Real.log (1 - w)) = (1 + w) / (1 - w) := by
    rw [Real.exp_sub, Real.exp_log hA, Real.exp_log hB]
  have h2t : (2 : ℝ) * (Real.log (1 + w) - Real.log (1 - w)) =
      (Real.log (1 + w) - Real.log (1 - w)) + (Real.log (1 + w) - Real.log (1 - w)) := by ring
  have hexp : Real.exp (2 * (Real.log (1 + w) - Real.log (1 - w))) = ((1 + w) / (1 - w)) ^ 2 := by
    rw [h2t, Real.exp_add, hsub]
    ring
  rw [Real.sinh_eq, hexp, Real.exp_neg, hexp]
  field_simp
  ring

private lemma witnessPB : ∀ x ∈ Set.Ioi (0 : ℝ),
    deriv (deriv witnessPsi) x =
      poissonBoltzmannRHS 1 1 (1 / 2) 1 1 1 (witnessPsi x) := by
  intro x hx
  have hx0 : (0 : ℝ) < x := hx
  have hEq : Set.EqOn (deriv witnessPsi) witnessSlope (Set.Ioi 0) :=
    fun y hy => witnessPsi_deriv_eq_slope (le_of_lt hy)
  have hderiv2 : deriv (deriv witnessPsi) x = deriv witnessSlope x :=
    (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) hEq).deriv_eq
  rw [hderiv2, (hasDerivAt_witnessSlope (le_of_lt hx0)).deriv]
  have hwpos := witnessW_pos x
  have hwlt := witnessW_lt_one (le_of_lt hx0)
  have hψeq : witnessPsi x = 2 * (Real.log (1 + witnessW x) - Real.log (1 - witnessW x)) := rfl
  have hsinh : Real.sinh (witnessPsi x) =
      4 * witnessW x * (1 + witnessW x ^ 2) / (1 - witnessW x ^ 2) ^ 2 := by
    rw [hψeq]
    exact sinh_log_profile hwpos hwlt
  have hcoef : (2 : ℝ) * 1 * 1 * (1 / 2) / 1 = 1 := by norm_num
  have harg : (1 : ℝ) * 1 * witnessPsi x / (1 * 1) = witnessPsi x := by ring
  unfold poissonBoltzmannRHS
  rw [hcoef, one_mul, harg, hsinh]

private lemma witness_diff_potential : DifferentiableOn ℝ witnessPsi (Set.Ici 0) :=
  fun _x hx => (hasDerivAt_witnessPsi hx).differentiableAt.differentiableWithinAt

private lemma witness_diff_deriv : DifferentiableOn ℝ (deriv witnessPsi) (Set.Ici 0) := by
  have hg : DifferentiableOn ℝ witnessSlope (Set.Ici 0) :=
    fun _x hx => (hasDerivAt_witnessSlope hx).differentiableAt.differentiableWithinAt
  exact hg.congr (fun x hx => witnessPsi_deriv_eq_slope hx)

private lemma witness_diff_surface : DifferentiableAt ℝ witnessPsi 0 :=
  (hasDerivAt_witnessPsi (by norm_num : (0 : ℝ) ≤ 0)).differentiableAt

private lemma witnessW_tendsto : Filter.Tendsto witnessW Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun x : ℝ => Real.exp (-x)) Filter.atTop (nhds 0) := by
    have h := Filter.Tendsto.comp Real.tendsto_exp_atBot Filter.tendsto_neg_atTop_atBot
    simp only [Function.comp_def] at h
    exact h
  unfold witnessW
  have h := hexp.const_mul (1 / 2 : ℝ)
  simpa using h

private lemma witness_tendsto : Filter.Tendsto witnessPsi Filter.atTop (nhds 0) := by
  have hW := witnessW_tendsto
  have hc1 : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have hlin1 : Filter.Tendsto (fun x => (1 : ℝ) + witnessW x) Filter.atTop (nhds 1) := by
    have h := hc1.add hW
    simpa using h
  have hlin2 : Filter.Tendsto (fun x => (1 : ℝ) - witnessW x) Filter.atTop (nhds 1) := by
    have h := hc1.sub hW
    simpa using h
  have hlog1 : Filter.Tendsto (fun x => Real.log (1 + witnessW x)) Filter.atTop (nhds 0) := by
    have h := Filter.Tendsto.comp (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)) hlin1
    simp only [Function.comp_def, Real.log_one] at h
    exact h
  have hlog2 : Filter.Tendsto (fun x => Real.log (1 - witnessW x)) Filter.atTop (nhds 0) := by
    have h := Filter.Tendsto.comp (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)) hlin2
    simp only [Function.comp_def, Real.log_one] at h
    exact h
  have hsub := (hlog1.sub hlog2).const_mul (2 : ℝ)
  have hlim : (2 : ℝ) * (0 - 0) = 0 := by norm_num
  rw [hlim] at hsub
  exact hsub

private lemma witness_deriv_tendsto : Filter.Tendsto (deriv witnessPsi) Filter.atTop (nhds 0) := by
  have hEq : deriv witnessPsi =ᶠ[Filter.atTop] witnessSlope := by
    apply Filter.eventuallyEq_of_mem (Filter.eventually_ge_atTop (0 : ℝ))
    intro x hx
    exact witnessPsi_deriv_eq_slope hx
  have hW := witnessW_tendsto
  have hnum : Filter.Tendsto (fun x => -4 * witnessW x) Filter.atTop (nhds 0) := by
    simpa using hW.const_mul (-4 : ℝ)
  have hc1 : Filter.Tendsto (fun _ : ℝ => (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
  have hden : Filter.Tendsto (fun x => (1 : ℝ) - (witnessW x) ^ 2) Filter.atTop (nhds 1) := by
    have h := hc1.sub (hW.pow 2)
    simpa using h
  have hdiv := hnum.div hden (by norm_num : (1 : ℝ) ≠ 0)
  have hev : ((fun x => -4 * witnessW x) / fun x => (1 : ℝ) - (witnessW x) ^ 2) =ᶠ[Filter.atTop] witnessSlope :=
    Filter.Eventually.of_forall (fun y => by simp only [Pi.div_apply, witnessSlope])
  have hS : Filter.Tendsto witnessSlope Filter.atTop (nhds ((0 : ℝ) / 1)) :=
    Filter.Tendsto.congr' hev hdiv
  have hlim : (0 : ℝ) / 1 = 0 := by norm_num
  rw [hlim] at hS
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm hEq) hS

theorem witnessPsi_surface_value : witnessPsi 0 = 2 * Real.log 3 := by
  have hval : witnessW 0 = 1 / 2 := by
    unfold witnessW
    norm_num
  show 2 * (Real.log (1 + witnessW 0) - Real.log (1 - witnessW 0)) = 2 * Real.log 3
  rw [hval, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hlog : Real.log (3 / 2 : ℝ) - Real.log (1 / 2 : ℝ) = Real.log 3 := by
    rw [← Real.log_div (by norm_num : (3 / 2 : ℝ) ≠ 0) (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    norm_num
  rw [hlog]

theorem witnessPsi_deriv_zero : deriv witnessPsi 0 = -8 / 3 := by
  have hval : witnessW 0 = 1 / 2 := by
    unfold witnessW
    norm_num
  rw [witnessPsi_deriv_eq_slope (by norm_num : (0 : ℝ) ≤ 0)]
  unfold witnessSlope
  rw [hval]
  norm_num

/-- Bundled concrete Gouy–Chapman model witnessing non-vacuity of the main theorem hypotheses. -/
def witnessModel : GouyChapmanModel where
  constants := witnessConstants
  z := 1
  z_pos := by norm_num
  n_b := 1 / 2
  n_b_pos := by norm_num
  ε := 1
  ε_pos := by norm_num
  T := 1
  T_pos := by norm_num
  ψ := witnessPsi
  ψ₀ := 2 * Real.log 3
  diff_potential := witness_diff_potential
  diff_deriv := witness_diff_deriv
  diff_surface := witness_diff_surface
  pb_eq := witnessPB
  surface_eq := witnessPsi_surface_value
  tendsto_potential := witness_tendsto
  tendsto_deriv := witness_deriv_tendsto

theorem witness_surface_potential_pos : 0 < witnessModel.ψ₀ := by
  show 0 < 2 * Real.log 3
  have h := Real.log_pos (by norm_num : (1 : ℝ) < 3)
  linarith

/-- Surface derivative computed directly from the analytic witness is `-8/3`. -/
theorem witness_slope_neg : deriv witnessPsi 0 < 0 := by
  rw [witnessPsi_deriv_zero]
  norm_num

theorem witness_sinh_log3 : Real.sinh (Real.log 3) = 4 / 3 := by
  rw [Real.sinh_eq, Real.exp_log (by norm_num : (0 : ℝ) < 3), Real.exp_neg,
    Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  norm_num

theorem witness_sqrt_four : Real.sqrt 4 = (2 : ℝ) := by
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 4)
  have hpos : 0 ≤ Real.sqrt (4 : ℝ) := Real.sqrt_nonneg 4
  nlinarith

/-- Direct evaluation of the surface charge density of the witness profile gives `8/3`. -/
theorem witness_surface_charge_direct : surfaceChargeDensity 1 witnessPsi = 8 / 3 := by
  unfold surfaceChargeDensity
  rw [witnessPsi_deriv_zero]
  norm_num

/-- Direct evaluation of the Grahame right-hand side at the witness surface potential
gives the same value `8/3`. -/
theorem witness_grahame_rhs_eq : grahameRHS 1 1 (1 / 2) 1 1 1 (2 * Real.log 3) = 8 / 3 := by
  unfold grahameRHS
  have hsqrt : Real.sqrt (8 * (1 : ℝ) * (1 / 2) * 1 * 1) = 2 := by
    rw [show (8 : ℝ) * 1 * (1 / 2) * 1 * 1 = 4 by norm_num]
    exact witness_sqrt_four
  have harg : (1 : ℝ) * 1 * (2 * Real.log 3) / (2 * 1 * 1) = Real.log 3 := by ring
  rw [hsqrt, harg, witness_sinh_log3]
  norm_num

/-- Concrete instantiation of the primary main theorem on the analytic witness model. -/
theorem witness_model_surface_charge : witnessModel.sigmaS = 8 / 3 := by
  have h := witnessModel.surface_charge
  have h2 := witness_grahame_rhs_eq
  exact h.trans h2

/-- Instantiation of `surface_charge_eq_grahame` with explicit parameters on `witnessPsi`,
and agreement of both sides with the concrete nonzero value `8/3`. -/
theorem witness_main_theorem_nontrivial :
    surfaceChargeDensity 1 witnessPsi =
      grahameRHS 1 1 (1 / 2) 1 1 1 (witnessPsi 0) ∧
    surfaceChargeDensity 1 witnessPsi = 8 / 3 ∧
    grahameRHS 1 1 (1 / 2) 1 1 1 (witnessPsi 0) = 8 / 3 ∧
    witnessModel.sigmaS ≠ 0 := by
  have hmain : surfaceChargeDensity 1 witnessPsi =
      grahameRHS 1 1 (1 / 2) 1 1 1 (2 * Real.log 3) :=
    surface_charge_eq_grahame witnessPsi 1 1 (1 / 2) 1 1 1 (2 * Real.log 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      witness_diff_potential witness_diff_deriv witness_diff_surface witnessPB
      witnessPsi_surface_value witness_tendsto witness_deriv_tendsto
  have hψ0 := witnessPsi_surface_value
  have hside1 := witness_surface_charge_direct
  have hside2 := witness_grahame_rhs_eq
  have hmain' : surfaceChargeDensity 1 witnessPsi =
      grahameRHS 1 1 (1 / 2) 1 1 1 (witnessPsi 0) := by
    rw [hψ0]
    exact hmain
  have hright : grahameRHS 1 1 (1 / 2) 1 1 1 (witnessPsi 0) = 8 / 3 := by
    rw [hψ0]
    exact hside2
  have hne : witnessModel.sigmaS ≠ 0 := by
    rw [witness_model_surface_charge]
    norm_num
  exact ⟨hmain', hside1, hright, hne⟩

end

end GOUYCHAP
