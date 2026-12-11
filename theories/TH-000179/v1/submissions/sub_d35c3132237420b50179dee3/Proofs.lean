import Statements

/-!
# Proofs

The main results are:

* `HENRY.henryLaw_limit`: the linear Henry convention has the required dilute
  ratio limit.
* `HENRY.osmoticIntegral_eq`: equality of solvent chemical potentials across an
  ideal semipermeable membrane gives the pressure integral
  `∫_p^{p+Π} V_{m,s} dq = -R T log (1 - x_B)`.
* `HENRY.osmoticPressure_constVolume`: for constant solvent molar volume this
  becomes `Π V_{m,s} = -R T log (1 - x_B)`.
* `HENRY.osmoticPressure_dilute_limit`: the logarithmic pressure reduces to the
  van 't Hoff first-order form in the sense that `Π / (c R T) -> 1`.
-/

noncomputable section

open Filter MeasureTheory intervalIntegral
open scoped Topology

namespace HENRY

/-- The elementary logarithmic ratio needed for the dilute limit. -/
theorem logRatio_tendsto :
    Tendsto (fun x : ℝ => (-Real.log (1 - x)) / x) (𝓝[>] 0) (𝓝 1) := by
  have hinner : HasDerivAt (fun x : ℝ => 1 - x) (-1) 0 := by
    have h : HasDerivAt ((fun _ : ℝ => (1 : ℝ)) - id) (0 - 1) 0 :=
      (hasDerivAt_const (x := (0 : ℝ)) (c := (1 : ℝ))).sub (hasDerivAt_id' (x := (0 : ℝ)))
    convert h using 1
    · ext x
      simp
    · ring
  have hderiv : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1) 0 := by
    have h := hinner.log (by norm_num : (1 - (0 : ℝ)) ≠ 0)
    simpa using h
  have hslope := hderiv.tendsto_slope_zero_right
  have hneg :
      Tendsto
        (fun t : ℝ =>
          -(t⁻¹ • (Real.log (1 - (0 + t)) - Real.log (1 - (0 : ℝ)))))
        (𝓝[>] 0) (𝓝 1) := by
    simpa using hslope.neg
  have hcongr :
      (fun t : ℝ =>
          -(t⁻¹ • (Real.log (1 - (0 + t)) - Real.log (1 - (0 : ℝ)))))
        =ᶠ[𝓝[>] 0] (fun x : ℝ => (-Real.log (1 - x)) / x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    simp only [zero_add, Real.log_one, sub_zero, smul_eq_mul]
    field_simp [hx0]
  exact hneg.congr' hcongr

/-- Henry's law in the exact linear mole-fraction volatility convention. -/
theorem henryLaw_limit (Hv : ℝ) (hHv : 0 < Hv) :
    Tendsto (fun x : ℝ => henryPressure Hv x / x) (𝓝[>] 0) (𝓝 Hv) := by
  unfold henryPressure
  have hcongr :
      (fun x : ℝ => Hv * x / x) =ᶠ[𝓝[>] 0] (fun _ => Hv) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxpos : 0 < x := hx
    field_simp [ne_of_gt hxpos]
  exact tendsto_const_nhds.congr' hcongr.symm

/-- The dilute-limit property carried by a `HenryModel`. -/
theorem henryModel_limit (H : HenryModel) :
    Tendsto (fun x : ℝ => H.partialPressure x / x) (𝓝[>] 0) (𝓝 H.Hv) :=
  H.dilute_limit

/-- The pressure integral form of the osmotic relation. -/
theorem osmoticIntegral_eq (M : OsmoticModel) :
    (∫ q in M.p..M.p + M.Pi, M.Vm q) =
      -M.R * M.T * Real.log (1 - M.x) := by
  have hint : IntervalIntegrable M.Vm volume M.p (M.p + M.Pi) :=
    M.Vm_continuous.intervalIntegrable M.p (M.p + M.Pi)
  have hFTC :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := M.p) (b := M.p + M.Pi) (f := M.muStar) (f' := M.Vm)
      (fun q _ => M.muStar_deriv q) hint
  rw [hFTC]
  linarith [M.membrane_equilibrium]

/-- The constant-molar-volume (van 't Hoff) form of the osmotic relation. -/
theorem osmoticPressure_constVolume (M : OsmoticModel) (V : ℝ)
    (hV : IsConstantMolarVolume M V) :
    M.Pi * V = -M.R * M.T * Real.log (1 - M.x) := by
  rcases hV with ⟨hVpos, hVm⟩
  have hInt : (∫ q in M.p..M.p + M.Pi, M.Vm q) = M.Pi * V := by
    simp only [hVm, intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h := osmoticIntegral_eq M
  rw [hInt] at h
  exact h

/-- For a nondegenerate solute fraction and positive molar volume, the osmotic
pressure is strictly positive. -/
theorem osmoticPressure_pos (M : OsmoticModel) (V : ℝ)
    (hV : IsConstantMolarVolume M V) (hx : 0 < M.x) : 0 < M.Pi := by
  have hrel := osmoticPressure_constVolume M V hV
  have hlog : Real.log (1 - M.x) < 0 := by
    exact Real.log_neg (by linarith [M.x_lt_one]) (by linarith [hx])
  have hNegLog : 0 < -Real.log (1 - M.x) := neg_pos.mpr hlog
  have hRT : 0 < M.R * M.T := mul_pos M.R_pos M.T_pos
  have hprod : 0 < M.R * M.T * (-Real.log (1 - M.x)) := mul_pos hRT hNegLog
  have hPiV : 0 < M.Pi * V := by
    have hEq : M.Pi * V = M.R * M.T * (-Real.log (1 - M.x)) := by
      rw [hrel]
      ring
    rw [hEq]
    exact hprod
  by_contra hnot
  have hle : M.Pi ≤ 0 := le_of_not_gt hnot
  have hnonpos : M.Pi * V ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle (le_of_lt hV.1)
  linarith

/-- The dilute-solution limit: the ratio of the logarithmic osmotic pressure to
the first-order van 't Hoff expression `c R T` tends to one. -/
theorem osmoticPressure_dilute_limit (V R T : ℝ)
    (hV : 0 < V) (hR : 0 < R) (hT : 0 < T) :
    Tendsto
      (fun x : ℝ =>
        (-R * T * Real.log (1 - x) / V) / ((x / V) * R * T))
      (𝓝[>] 0) (𝓝 1) := by
  have hbase := logRatio_tendsto
  have hcongr :
      (fun x : ℝ =>
          (-R * T * Real.log (1 - x) / V) / ((x / V) * R * T))
        =ᶠ[𝓝[>] 0] (fun x : ℝ => (-Real.log (1 - x)) / x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    have hV0 : V ≠ 0 := ne_of_gt hV
    have hR0 : R ≠ 0 := ne_of_gt hR
    have hT0 : T ≠ 0 := ne_of_gt hT
    field_simp [hx0, hV0, hR0, hT0]
  exact hbase.congr' hcongr.symm

/-- The statement wrappers, used by the manifest's statement mapping. -/
theorem henryLaw_statement_holds : henryLawStatement :=
  henryLaw_limit

theorem henryModel_statement_holds : henryModelStatement :=
  henryModel_limit

theorem osmoticIntegral_statement_holds : osmoticIntegralStatement :=
  osmoticIntegral_eq

theorem osmoticConstVolume_statement_holds : osmoticConstVolumeStatement :=
  osmoticPressure_constVolume

theorem osmoticPressurePos_statement_holds : osmoticPressurePosStatement :=
  osmoticPressure_pos

theorem osmoticDiluteLimit_statement_holds : osmoticDiluteLimitStatement :=
  osmoticPressure_dilute_limit

/-- Nontriviality check: the concrete example model has unit constant molar
volume. -/
theorem exampleOsmotic_isConstant : IsConstantMolarVolume exampleOsmotic 1 := by
  constructor
  · norm_num
  · intro q
    rfl

/-- Nontriviality check: the concrete example has strictly positive osmotic
pressure `log 2`. -/
theorem exampleOsmotic_pressure_pos : 0 < exampleOsmotic.Pi := by
  exact osmoticPressure_pos exampleOsmotic 1 exampleOsmotic_isConstant (by norm_num [exampleOsmotic])

/-- Nontriviality check: the concrete example satisfies the constant-volume
relation exactly with `Pi = log 2`. -/
theorem exampleOsmotic_pressure_value : exampleOsmotic.Pi * 1 = Real.log 2 := by
  have h := osmoticPressure_constVolume exampleOsmotic 1 exampleOsmotic_isConstant
  have hxval : exampleOsmotic.x = (1 / 2 : ℝ) := rfl
  have hlog : Real.log (1 - exampleOsmotic.x) = -Real.log 2 := by
    rw [hxval]
    have hhalf : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf, Real.log_inv]
  rw [h, hlog]
  norm_num [exampleOsmotic]

end HENRY
