import Definitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace AGamow

/-- Closed evaluation of the Coulomb-barrier integral: for `0 < R < b = κ/E`,
`∫_R^b √(κ/r − E) dr = b √E [arccos √δ − √(δ(1−δ))]` with `δ = R/b`.

This is the analytical core of the Gamow model: the antiderivative
`x ↦ b √E (arcsin √(x/b) + √((x/b)(1−x/b)))` is differentiable on the open interval `(R, b)`
with derivative `√(κ/x − E)`, is globally continuous, and the fundamental theorem of calculus
(with one-sided endpoint limits) applies. -/
theorem gamow_barrier_integral {kappa E R : ℝ} (hk : 0 < kappa) (hE : 0 < E)
    (hR : 0 < R) (hRE : R < kappa / E) :
    ∫ r in R..(kappa / E), Real.sqrt (kappa / r - E)
      = (kappa / E) * Real.sqrt E *
        (Real.arccos (Real.sqrt (R / (kappa / E)))
          - Real.sqrt (R / (kappa / E) * (1 - R / (kappa / E)))) := by
  have hbE : kappa = kappa / E * E := (div_mul_cancel₀ kappa (ne_of_gt hE)).symm
  set b := kappa / E with hb_def
  have hb : 0 < b := div_pos hk hE
  have hRb : R < b := hRE
  set F : ℝ → ℝ := fun x =>
    b * Real.sqrt E * (Real.arcsin (Real.sqrt (x / b)) + Real.sqrt ((x / b) * (1 - x / b)))
    with hF_def
  have hderiv : ∀ x ∈ Set.Ioo R b, HasDerivAt F (Real.sqrt (kappa / x - E)) x := by
    rintro x ⟨hRx, hxb⟩
    have hx : 0 < x := lt_trans hR hRx
    have hub : 0 < x / b := div_pos hx hb
    have hub1 : x / b < 1 := (div_lt_one hb).mpr hxb
    have hs1 : 0 < Real.sqrt (x / b) := Real.sqrt_pos.mpr hub
    have hs2 : 0 < Real.sqrt (1 - x / b) := Real.sqrt_pos.mpr (sub_pos.mpr hub1)
    have hs1s2 : Real.sqrt ((x / b) * (1 - x / b))
        = Real.sqrt (x / b) * Real.sqrt (1 - x / b) := Real.sqrt_mul (le_of_lt hub) _
    have hd1 : HasDerivAt (fun y => y / b) (1 / b) x := (hasDerivAt_id' x).div_const b
    have hd2 : HasDerivAt (Real.sqrt ∘ fun y => y / b)
        ((1 / (2 * Real.sqrt (x / b))) * (1 / b)) x :=
      (Real.hasDerivAt_sqrt (x := x / b) (ne_of_gt hub)).comp
        (h := fun y => y / b) (x := x) hd1
    have hne1 : Real.sqrt (x / b) ≠ -1 := by
      intro h; linarith [hs1]
    have hne2 : Real.sqrt (x / b) ≠ 1 := by
      intro h1
      have hsq := Real.sq_sqrt (le_of_lt hub)
      rw [h1] at hsq
      norm_num at hsq
      linarith
    have hd3 : HasDerivAt (Real.arcsin ∘ (Real.sqrt ∘ fun y => y / b))
        ((1 / Real.sqrt (1 - Real.sqrt (x / b) ^ 2))
          * ((1 / (2 * Real.sqrt (x / b))) * (1 / b))) x :=
      (Real.hasDerivAt_arcsin (x := Real.sqrt (x / b)) hne1 hne2).comp
        (h := Real.sqrt ∘ fun y => y / b) (x := x) hd2
    have hsq1 : Real.sqrt (1 - Real.sqrt (x / b) ^ 2) = Real.sqrt (1 - x / b) := by
      rw [Real.sq_sqrt (le_of_lt hub)]
    have hd4 : HasDerivAt (fun y => (y / b) * (1 - y / b))
        ((1 / b) * (1 - x / b) + (x / b) * (-(1 / b))) x :=
      hd1.mul (hd1.const_sub 1)
    have hku : (x / b) * (1 - x / b) ≠ 0 :=
      mul_ne_zero (ne_of_gt hub) (ne_of_gt (sub_pos.mpr hub1))
    have hd5 : HasDerivAt (Real.sqrt ∘ fun y => (y / b) * (1 - y / b))
        ((1 / (2 * Real.sqrt ((x / b) * (1 - x / b))))
          * ((1 / b) * (1 - x / b) + (x / b) * (-(1 / b)))) x :=
      (Real.hasDerivAt_sqrt (x := (x / b) * (1 - x / b)) hku).comp
        (h := fun y => (y / b) * (1 - y / b)) (x := x) hd4
    have hinner : HasDerivAt
        (fun y => (Real.arcsin ∘ (Real.sqrt ∘ fun z => z / b)) y
          + (Real.sqrt ∘ fun z => (z / b) * (1 - z / b)) y)
        ((1 / Real.sqrt (1 - Real.sqrt (x / b) ^ 2))
          * ((1 / (2 * Real.sqrt (x / b))) * (1 / b))
          + (1 / (2 * Real.sqrt ((x / b) * (1 - x / b))))
            * ((1 / b) * (1 - x / b) + (x / b) * (-(1 / b)))) x :=
      hd3.add hd5
    have hstep := hinner.const_mul (b * Real.sqrt E)
    refine hstep.congr_deriv ?_
    have hbne : b ≠ 0 := ne_of_gt hb
    have hs1ne : Real.sqrt (x / b) ≠ 0 := ne_of_gt hs1
    have hs2ne : Real.sqrt (1 - x / b) ≠ 0 := ne_of_gt hs2
    have hsum :
        (1 / Real.sqrt (1 - Real.sqrt (x / b) ^ 2))
          * ((1 / (2 * Real.sqrt (x / b))) * (1 / b))
          + (1 / (2 * Real.sqrt ((x / b) * (1 - x / b))))
            * ((1 / b) * (1 - x / b) + (x / b) * (-(1 / b)))
          = Real.sqrt (1 - x / b) / (b * Real.sqrt (x / b)) := by
      rw [hsq1, hs1s2]
      field_simp
      rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (le_of_lt hxb)) (le_of_lt hb))]
      field_simp
      ring
    have key1 : (b * Real.sqrt E) * (Real.sqrt (1 - x / b) / (b * Real.sqrt (x / b)))
        = Real.sqrt E * (Real.sqrt (1 - x / b) / Real.sqrt (x / b)) := by
      field_simp
    have key2 : Real.sqrt (1 - x / b) / Real.sqrt (x / b) = Real.sqrt ((b - x) / x) := by
      rw [← Real.sqrt_div (le_of_lt (sub_pos.mpr hub1))]
      congr 1
      field_simp
    have key3 : Real.sqrt E * Real.sqrt ((b - x) / x) = Real.sqrt (kappa / x - E) := by
      rw [← Real.sqrt_mul (le_of_lt hE)]
      congr 1
      rw [hbE]
      field_simp
    rw [hsum, key1, key2, key3]
  have huIcc : Set.uIcc R b = Set.Icc R b := Set.uIcc_of_le hRb.le
  have hg : ContinuousOn (fun r => Real.sqrt (kappa / r - E)) (Set.uIcc R b) := by
    rw [huIcc]
    apply Real.continuous_sqrt.continuousOn.comp
    · apply ContinuousOn.sub
      · apply ContinuousOn.div continuousOn_const continuousOn_id
        rintro x ⟨hx1, _⟩
        exact ne_of_gt (lt_of_lt_of_le hR hx1)
      · exact continuousOn_const
    · intro x _
      exact Set.mem_univ _
  have hint : IntervalIntegrable (fun r => Real.sqrt (kappa / r - E)) MeasureTheory.volume R b :=
    hg.intervalIntegrable
  have hFcont : Continuous F := by
    have hc1 : Continuous fun x : ℝ => x / b := by
      simpa [div_eq_mul_inv] using
        (continuous_id.mul_const b⁻¹ : Continuous fun x : ℝ => x * b⁻¹)
    have h1 : Continuous fun x : ℝ => Real.arcsin (Real.sqrt (x / b)) :=
      Real.continuous_arcsin.comp (Real.continuous_sqrt.comp hc1)
    have h2 : Continuous fun x : ℝ => Real.sqrt ((x / b) * (1 - x / b)) :=
      Real.continuous_sqrt.comp (hc1.mul (continuous_const.sub hc1))
    exact continuous_const.mul (h1.add h2)
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hRb
    hderiv hint ((hFcont.tendsto R).mono_left nhdsWithin_le_nhds)
      ((hFcont.tendsto b).mono_left nhdsWithin_le_nhds)
  rw [key]
  simp only [hF_def, div_self (ne_of_gt hb), Real.sqrt_one, Real.arcsin_one, sub_self,
    mul_zero, Real.sqrt_zero, add_zero]
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  ring

/-- The shape factor is always strictly below its limiting value `π/2` on `(0, 1)`:
both `arcsin √δ > 0` and `√(δ(1−δ)) > 0` contribute. -/
theorem gamowBracket_lt_pi_div_two {delta : ℝ} (hδ : delta ∈ Set.Ioo 0 1) :
    gamowBracket delta < Real.pi / 2 := by
  rcases hδ with ⟨hδ0, _⟩
  have h1 : 0 < Real.arcsin (Real.sqrt delta) := Real.arcsin_pos.2 (Real.sqrt_pos.2 hδ0)
  have h2 : 0 ≤ Real.sqrt (delta * (1 - delta)) := Real.sqrt_nonneg _
  rw [gamowBracket, Real.arccos_eq_pi_div_two_sub_arcsin]
  linarith

/-- The shape factor is strictly positive on `(0, 1)`: with `θ = arccos √δ ∈ (0, π/2)`
it equals `θ − sin θ cos θ = θ − (sin 2θ)/2`, which is positive since `sin u < u` for `u > 0`. -/
theorem gamowBracket_pos {delta : ℝ} (hδ : delta ∈ Set.Ioo 0 1) : 0 < gamowBracket delta := by
  rcases hδ with ⟨hδ0, hδ1⟩
  have hδ11 : Real.sqrt delta < 1 := by
    have hle : Real.sqrt delta ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    refine lt_of_le_of_ne hle ?_
    intro hne
    have hsq := Real.sq_sqrt (le_of_lt hδ0)
    rw [hne] at hsq
    norm_num at hsq
    linarith
  have hθ0 : 0 < Real.arccos (Real.sqrt delta) := Real.arccos_pos.2 hδ11
  have hθpi : Real.arccos (Real.sqrt delta) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.2 (Real.sqrt_nonneg _)
  have hcos : Real.cos (Real.arccos (Real.sqrt delta)) = Real.sqrt delta :=
    Real.cos_arccos (le_trans (by norm_num) (Real.sqrt_nonneg _)) hδ11.le
  have h1m : 1 - delta = Real.sin (Real.arccos (Real.sqrt delta)) ^ 2 := by
    have hsq := Real.sin_sq_add_cos_sq (Real.arccos (Real.sqrt delta))
    have hd2 : Real.sqrt delta ^ 2 = delta := Real.sq_sqrt (le_of_lt hδ0)
    rw [hcos] at hsq
    nlinarith
  have hsin_Icc : Real.arccos (Real.sqrt delta) ∈ Set.Icc 0 Real.pi :=
    ⟨hθ0.le, by linarith [hθpi, Real.pi_pos]⟩
  have hcos_Icc : Real.arccos (Real.sqrt delta) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ0, hθpi, Real.pi_pos], hθpi⟩
  have hsin : 0 ≤ Real.sin (Real.arccos (Real.sqrt delta)) := Real.sin_nonneg_of_mem_Icc hsin_Icc
  have hcosnn : 0 ≤ Real.cos (Real.arccos (Real.sqrt delta)) := Real.cos_nonneg_of_mem_Icc hcos_Icc
  have e3 : delta * (1 - delta)
      = Real.cos (Real.arccos (Real.sqrt delta)) ^ 2
        * Real.sin (Real.arccos (Real.sqrt delta)) ^ 2 := by
    have hd2 : Real.sqrt delta ^ 2 = delta := Real.sq_sqrt (le_of_lt hδ0)
    have e1 : Real.cos (Real.arccos (Real.sqrt delta)) ^ 2 = delta := by rw [hcos, hd2]
    rw [e1, h1m]
  have hsqrtprod : Real.sqrt (delta * (1 - delta))
      = Real.cos (Real.arccos (Real.sqrt delta)) * Real.sin (Real.arccos (Real.sqrt delta)) := by
    calc Real.sqrt (delta * (1 - delta))
        = Real.sqrt (Real.cos (Real.arccos (Real.sqrt delta)) ^ 2
            * Real.sin (Real.arccos (Real.sqrt delta)) ^ 2) := by rw [e3]
      _ = Real.sqrt (Real.cos (Real.arccos (Real.sqrt delta)) ^ 2)
          * Real.sqrt (Real.sin (Real.arccos (Real.sqrt delta)) ^ 2) :=
          Real.sqrt_mul (by positivity : 0 ≤ Real.cos (Real.arccos (Real.sqrt delta)) ^ 2) _
      _ = Real.cos (Real.arccos (Real.sqrt delta))
          * Real.sin (Real.arccos (Real.sqrt delta)) := by
          rw [Real.sqrt_sq hcosnn, Real.sqrt_sq hsin]
  have h2θ : Real.sin (2 * Real.arccos (Real.sqrt delta))
      < 2 * Real.arccos (Real.sqrt delta) :=
    Real.sin_lt (mul_pos (by norm_num) hθ0)
  have hst : Real.cos (Real.arccos (Real.sqrt delta)) * Real.sin (Real.arccos (Real.sqrt delta))
      = Real.sin (2 * Real.arccos (Real.sqrt delta)) / 2 := by
    rw [Real.sin_two_mul]; ring
  rw [gamowBracket, hsqrtprod, hst]
  linarith

end AGamow
