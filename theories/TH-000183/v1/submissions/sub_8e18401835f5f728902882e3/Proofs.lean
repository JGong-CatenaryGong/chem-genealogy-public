import Statements
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false

/-!
# FIRSTORDER — proofs
-/

namespace FIRSTORDER

/-! ## The exponential trajectory solves the law -/

theorem conc_deriv_aux (k t : ℝ) :
    HasDerivAt (fun s : ℝ => -(k * s)) (-k) t := by
  have hraw := (hasDerivAt_id t).const_mul k
  have h : HasDerivAt (fun s : ℝ => k * s) k t := by simpa using hraw
  have h2 : HasDerivAt (fun s : ℝ => -(k * s)) (-k) t := h.neg
  simpa using h2

theorem conc_hasDerivAt (C0 k t : ℝ) :
    HasDerivAt (conc C0 k) (-(k * conc C0 k t)) t := by
  have h1 : HasDerivAt (fun s : ℝ => -(k * s)) (-k) t := conc_deriv_aux k t
  have h2 : HasDerivAt (fun s : ℝ => Real.exp (-(k * s)))
      (Real.exp (-(k * t)) * (-k)) t := h1.exp
  have h3 : HasDerivAt (fun s : ℝ => C0 * Real.exp (-(k * s)))
      (C0 * (Real.exp (-(k * t)) * (-k))) t := h2.const_mul C0
  have hval : C0 * (Real.exp (-(k * t)) * (-k)) = -(k * conc C0 k t) := by
    unfold conc; ring
  rw [← hval]
  exact h3

theorem ode_statement (C0 k : ℝ) : odeStatement C0 k := fun t => conc_hasDerivAt C0 k t

theorem initial_statement (C0 k : ℝ) : initialStatement C0 k := by
  unfold initialStatement conc
  simp

/-! ## Logarithmic law -/

theorem log_law (C0 k : ℝ) (hC0 : C0 ≠ 0) (t : ℝ) :
    Real.log (conc C0 k t / C0) = -(k * t) := by
  have hdiv : conc C0 k t / C0 = Real.exp (-(k * t)) := by
    unfold conc
    field_simp
  rw [hdiv, Real.log_exp]

theorem log_law_statement (C0 k : ℝ) : logLawStatement C0 k :=
  fun hC0 t => log_law C0 k hC0 t

/-! ## Half-life -/

theorem half_life_eq (k : ℝ) : halfLife k = Real.log 2 / k := rfl

theorem half_life_pos {k : ℝ} (hk : 0 < k) : 0 < halfLife k :=
  ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife_pos hk

theorem half_life_statement (k : ℝ) : halfLifeStatement k :=
  ⟨half_life_eq k, fun hk => half_life_pos hk⟩

theorem half_life_shift {C0 k : ℝ} (hk : 0 < k) (hC0 : C0 ≠ 0) (t0 : ℝ) :
    conc C0 k (t0 + halfLife k) = conc C0 k t0 / 2 := by
  have hk0 : k ≠ 0 := ne_of_gt hk
  have hhalf : Real.exp (-(Real.log 2)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have harg : k * (t0 + halfLife k) = k * t0 + Real.log 2 := by
    unfold halfLife ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife
    field_simp
  have hsplit : Real.exp (-(k * t0 + Real.log 2)) =
      Real.exp (-(k * t0)) * (1 / 2) := by
    rw [show -(k * t0 + Real.log 2) = -(k * t0) + -(Real.log 2) by ring,
      Real.exp_add, hhalf]
  unfold conc
  rw [harg, hsplit]
  ring

theorem half_life_shift_statement (C0 k : ℝ) : halfLifeShiftStatement C0 k :=
  fun hk hC0 t0 => half_life_shift hk hC0 t0

theorem half_life_ratio {C0 k : ℝ} (hk : 0 < k) (hC0 : C0 ≠ 0) (t0 : ℝ) :
    conc C0 k (t0 + halfLife k) / conc C0 k t0 = 1 / 2 := by
  have hshift := half_life_shift hk hC0 t0
  have hpos : conc C0 k t0 ≠ 0 := by
    unfold conc
    exact mul_ne_zero hC0 (Real.exp_ne_zero _)
  rw [hshift]
  field_simp

theorem half_life_universality_statement (k : ℝ) : halfLifeUniversalityStatement k :=
  fun hk C0 hC0 t0 => half_life_ratio hk hC0 t0

/-! ## Uniqueness -/

theorem uniqueness {C0 k : ℝ} (f : ℝ → ℝ)
    (hf : ∀ t, HasDerivAt f (-(k * f t)) t) (hf0 : f 0 = C0) :
    ∀ t : ℝ, f t = conc C0 k t := by
  intro t
  set g : ℝ → ℝ := fun t => f t * Real.exp (k * t) with hgdef
  have hdiff_f : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hdiff_exp : Differentiable ℝ fun t : ℝ => Real.exp (k * t) := by
    intro x
    exact (((hasDerivAt_id x).const_mul k).exp).differentiableAt
  have hdiff : Differentiable ℝ g := by
    intro x
    exact (hdiff_f x).mul (hdiff_exp x)
  have hderiv : ∀ t, deriv g t = 0 := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Real.exp (k * s))
        (Real.exp (k * t) * k) t := by
      have h := ((hasDerivAt_id t).const_mul k).exp
      simpa using h
    have hgd : HasDerivAt g ((-(k * f t)) * Real.exp (k * t) +
        f t * (Real.exp (k * t) * k)) t := (hf t).mul hexp
    rw [hgd.deriv]
    ring
  have hconst := is_const_of_deriv_eq_zero hdiff hderiv
  have hval : g t = g 0 := hconst t 0
  have hg0 : g 0 = C0 := by
    unfold g
    rw [hf0]
    simp
  have hmain : f t * Real.exp (k * t) = C0 := by
    rw [← hg0]
    exact hval
  unfold conc
  rw [← hmain, Real.exp_neg]
  field_simp

theorem uniqueness_statement (C0 k : ℝ) : uniquenessStatement C0 k :=
  fun f hf hf0 t => uniqueness f hf hf0 t

/-! ## Mean residence time -/

theorem mean_residence {k : ℝ} (hk : 0 < k) : meanResidenceIntegral k = 1 / k := by
  unfold meanResidenceIntegral residenceDensity
  have hbase := integral_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (q := (1 : ℝ))
    (b := k) zero_lt_one (by norm_num) hk
  have hg2 : Real.Gamma (2 : ℝ) = 1 := by
    have h := Real.Gamma_nat_eq_factorial 1
    simpa using h
  have hgamma : Real.Gamma ((1 + 1) / 1) = 1 := by
    have harg : ((1 : ℝ) + 1) / 1 = 2 := by norm_num
    rw [harg]
    exact hg2
  have hptw : (fun t : ℝ => t * (k * Real.exp (-(k * t))))
      = fun t : ℝ => k * (t ^ (1 : ℝ) * Real.exp (-k * t ^ (1 : ℝ))) := by
    funext t
    simp only [Real.rpow_one]
    ring_nf
  have hstep : (∫ t in Set.Ioi (0 : ℝ), t * (k * Real.exp (-(k * t)))) =
      k * ∫ t in Set.Ioi (0 : ℝ), t ^ (1 : ℝ) * Real.exp (-k * t ^ (1 : ℝ)) := by
    rw [hptw]
    exact MeasureTheory.integral_const_mul k _
  rw [hstep, hbase, hgamma]
  have hexp2 : k ^ (-(1 + 1) / 1 : ℝ) = (k ^ 2)⁻¹ := by
    rw [show (-(1 + 1) / 1 : ℝ) = -2 by norm_num, Real.rpow_neg (le_of_lt hk), Real.rpow_two]
  rw [hexp2]
  norm_num
  field_simp

theorem mean_residence_statement (k : ℝ) : meanResidenceStatement k :=
  fun hk => mean_residence hk

theorem survival_at_mean {C0 k : ℝ} (hk : 0 < k) :
    conc C0 k (meanResidence k) = C0 * Real.exp (-1) := by
  have hk0 : k ≠ 0 := ne_of_gt hk
  unfold conc meanResidence
  rw [show k * (1 / k) = 1 by field_simp]

theorem survival_at_mean_statement (C0 k : ℝ) : survivalAtMeanStatement C0 k :=
  fun hk => survival_at_mean hk

/-! ## Dimensions -/

theorem concentration_dim_statement : concentrationDimStatement := rfl

/-! ## Composite -/

theorem Result_proof (C0 k : ℝ) (hk : 0 < k) (hC0 : C0 ≠ 0) : Result C0 k := by
  intro _ _
  exact ⟨ode_statement C0 k, initial_statement C0 k, log_law_statement C0 k,
    half_life_statement k, half_life_shift_statement C0 k,
    half_life_universality_statement k, uniqueness_statement C0 k,
    mean_residence_statement k⟩

/-! ## Concrete witness: `k = ln 2` gives unit half-life -/

theorem witness :
    halfLife (Real.log 2) = 1 ∧
    conc 4 (Real.log 2) 1 = 2 ∧
    conc 4 (Real.log 2) 2 = 1 ∧
    meanResidence (Real.log 2) = 1 / Real.log 2 ∧
    conc 6 1 (Real.log 2) = 3 ∧
    meanResidence 1 = 1 := by
  have hhalf : Real.exp (-(Real.log 2)) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold halfLife ChemLean.Kernel.ArrheniusInterface.firstOrderHalfLife
    field_simp
  · unfold conc
    rw [show -(Real.log 2 * 1) = -(Real.log 2) by ring, hhalf]
    norm_num
  · unfold conc
    rw [show -(Real.log 2 * 2) = -(Real.log 2) + -(Real.log 2) by ring, Real.exp_add, hhalf]
    norm_num
  · unfold meanResidence
    ring
  · unfold conc
    rw [show -(1 * Real.log 2) = -(Real.log 2) by ring, hhalf]
    norm_num
  · unfold meanResidence
    norm_num

end FIRSTORDER
