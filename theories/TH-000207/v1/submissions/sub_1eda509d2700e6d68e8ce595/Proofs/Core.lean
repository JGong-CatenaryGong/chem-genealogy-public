import Definitions

namespace ChemLean.B2PAIR

open MeasureTheory Set
open ChemLean.Kernel

noncomputable section

/-! ## Integral evaluations -/

theorem hardSphereIntegral_eq {σ : ℝ} (hσ : 0 < σ) :
    ∫ r in Set.Ici (0 : ℝ), hardSphereMayer σ r * r ^ 2 = -σ ^ 3 / 3 := by
  have hcongr : ∀ r ∈ Set.Ici (0 : ℝ),
      hardSphereMayer σ r * r ^ 2 =
        Set.indicator (Set.Ico (0 : ℝ) σ) (fun r : ℝ => -(r ^ 2)) r := by
    intro r hr
    by_cases h : r < σ
    · have hr0 : 0 ≤ r := hr
      rw [Set.indicator_of_mem (show r ∈ Set.Ico (0 : ℝ) σ from ⟨hr0, h⟩)]
      rw [hardSphereMayer_eq]
      simp [h]
    · have hnotmem : r ∉ Set.Ico (0 : ℝ) σ := fun hm => h hm.2
      rw [Set.indicator_of_notMem hnotmem]
      rw [hardSphereMayer_eq]
      simp [h]
  rw [setIntegral_congr_fun measurableSet_Ici hcongr]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ico]
  have hinter : Set.Ici (0 : ℝ) ∩ Set.Ico (0 : ℝ) σ = Set.Ico (0 : ℝ) σ := by
    ext x; simp
  rw [hinter]
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le hσ.le]
  rw [intervalIntegral.integral_neg, integral_pow]
  norm_num
  ring

theorem squareWellSecondVirialCoefficient_eq
    (C : PhysicalConstants) {T σ lam ε : ℝ} (hT : 0 < T) (hσ : 0 < σ) (hlam : 1 < lam) :
    squareWellSecondVirialCoefficient C T σ lam ε =
      (2 * Real.pi * C.NA * σ ^ 3 / 3) *
        (1 - (lam ^ 3 - 1) * (Real.exp (ε / (C.kB * T)) - 1)) := by
  have hlampos : 0 < lam := lt_trans zero_lt_one hlam
  have hlamσ : σ < lam * σ := by nlinarith
  set E : ℝ := Real.exp (ε / (C.kB * T)) - 1 with hE
  have hcongr : ∀ r ∈ Set.Ici (0 : ℝ),
      squareWellMayer C.kB T σ lam ε r * r ^ 2 =
        Set.indicator (Set.Ico (0 : ℝ) σ) (fun r : ℝ => -(r ^ 2)) r +
        Set.indicator (Set.Ico σ (lam * σ)) (fun r : ℝ => E * r ^ 2) r := by
    intro r hr
    have hr0 : 0 ≤ r := hr
    by_cases h1 : r < σ
    · have hmem1 : r ∈ Set.Ico (0 : ℝ) σ := ⟨hr0, h1⟩
      have hnmem2 : r ∉ Set.Ico σ (lam * σ) := fun h => (not_le_of_gt h1) h.1
      rw [Set.indicator_of_mem hmem1, Set.indicator_of_notMem hnmem2]
      unfold squareWellMayer squareWellWeight
      simp [h1, hE]
    · by_cases h2 : r < lam * σ
      · have hnmem1 : r ∉ Set.Ico (0 : ℝ) σ := fun h => h1 h.2
        have hmem2 : r ∈ Set.Ico σ (lam * σ) := ⟨le_of_not_gt h1, h2⟩
        rw [Set.indicator_of_notMem hnmem1, Set.indicator_of_mem hmem2]
        unfold squareWellMayer squareWellWeight
        simp [h1, h2, hE]
      · have hnmem1 : r ∉ Set.Ico (0 : ℝ) σ := fun h => h1 h.2
        have hnmem2 : r ∉ Set.Ico σ (lam * σ) := fun h => h2 h.2
        rw [Set.indicator_of_notMem hnmem1, Set.indicator_of_notMem hnmem2]
        unfold squareWellMayer squareWellWeight
        simp [h1, h2]
  have hcont1 : Continuous (fun r : ℝ => -(r ^ 2)) := by fun_prop
  have hcont2 : Continuous (fun r : ℝ => E * r ^ 2) := by fun_prop
  have hf1_int : IntegrableOn
      (Set.indicator (Set.Ico (0 : ℝ) σ) (fun r : ℝ => -(r ^ 2)))
      (Set.Ici (0 : ℝ)) volume := by
    have hbase : IntegrableOn (fun r : ℝ => -(r ^ 2)) (Set.Icc (0 : ℝ) σ) volume :=
      hcont1.integrableOn_Icc
    have hbase' : IntegrableOn (fun r : ℝ => -(r ^ 2)) (Set.Ico (0 : ℝ) σ) volume :=
      hbase.mono_set Set.Ico_subset_Icc_self
    exact ((integrable_indicator_iff measurableSet_Ico).2 hbase').integrableOn
  have hf2_int : IntegrableOn
      (Set.indicator (Set.Ico σ (lam * σ)) (fun r : ℝ => E * r ^ 2))
      (Set.Ici (0 : ℝ)) volume := by
    have hbase : IntegrableOn (fun r : ℝ => E * r ^ 2) (Set.Icc σ (lam * σ)) volume :=
      hcont2.integrableOn_Icc
    have hbase' : IntegrableOn (fun r : ℝ => E * r ^ 2) (Set.Ico σ (lam * σ)) volume :=
      hbase.mono_set Set.Ico_subset_Icc_self
    exact ((integrable_indicator_iff measurableSet_Ico).2 hbase').integrableOn
  have hI1 : ∫ r in Set.Ici (0 : ℝ),
      Set.indicator (Set.Ico (0 : ℝ) σ) (fun r : ℝ => -(r ^ 2)) r = -σ ^ 3 / 3 := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ico]
    have hinter : Set.Ici (0 : ℝ) ∩ Set.Ico (0 : ℝ) σ = Set.Ico (0 : ℝ) σ := by
      ext x; simp
    rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le hσ.le]
    rw [intervalIntegral.integral_neg, integral_pow]
    norm_num
    ring
  have hI2 : ∫ r in Set.Ici (0 : ℝ),
      Set.indicator (Set.Ico σ (lam * σ)) (fun r : ℝ => E * r ^ 2) r =
        E * (((lam * σ) ^ 3 - σ ^ 3) / 3) := by
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ico]
    have hinter : Set.Ici (0 : ℝ) ∩ Set.Ico σ (lam * σ) = Set.Ico σ (lam * σ) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨le_trans hσ.le h.1, h⟩
    rw [hinter, MeasureTheory.integral_Ico_eq_integral_Ioc]
    rw [← intervalIntegral.integral_of_le hlamσ.le]
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  unfold squareWellSecondVirialCoefficient
  rw [setIntegral_congr_fun measurableSet_Ici hcongr]
  rw [integral_add hf1_int hf2_int]
  rw [hI1, hI2, hE]
  ring

/-! ## Boyle temperature results -/

theorem one_lt_cube_of_one_lt {lam : ℝ} (hlam : 1 < lam) : 1 < lam ^ 3 := by
  have hpos : 0 < lam := lt_trans zero_lt_one hlam
  have h2 : 1 < lam ^ 2 := by
    have h := mul_pos (sub_pos.mpr hlam) (by linarith : 0 < lam + 1)
    nlinarith
  have h3 : lam * 1 < lam * lam ^ 2 := mul_lt_mul_of_pos_left h2 hpos
  calc (1 : ℝ) < lam * 1 := by linarith
    _ < lam * lam ^ 2 := h3
    _ = lam ^ 3 := by ring

theorem boyleTemperature_pos (C : PhysicalConstants) {lam ε : ℝ}
    (hlam : 1 < lam) (hε : 0 < ε) :
    0 < boyleTemperature C lam ε := by
  unfold boyleTemperature
  have hlam3 : 1 < lam ^ 3 := one_lt_cube_of_one_lt hlam
  have hratio : 1 < lam ^ 3 / (lam ^ 3 - 1) := by
    rw [one_lt_div (sub_pos.mpr hlam3)]
    linarith
  exact div_pos hε (mul_pos C.kB_pos (Real.log_pos hratio))

theorem exp_div_kB_mul_boyleTemperature
    (C : PhysicalConstants) {lam ε : ℝ} (hlam : 1 < lam) (hε : 0 < ε) :
    Real.exp (ε / (C.kB * boyleTemperature C lam ε)) = lam ^ 3 / (lam ^ 3 - 1) := by
  have hlam3 : 1 < lam ^ 3 := one_lt_cube_of_one_lt hlam
  have hdenpos : 0 < lam ^ 3 - 1 := sub_pos.mpr hlam3
  have hratio : 1 < lam ^ 3 / (lam ^ 3 - 1) := by
    rw [one_lt_div hdenpos]
    linarith
  have hlogpos : 0 < Real.log (lam ^ 3 / (lam ^ 3 - 1)) := Real.log_pos hratio
  have hkBne : C.kB ≠ 0 := ne_of_gt C.kB_pos
  have hlogne : Real.log (lam ^ 3 / (lam ^ 3 - 1)) ≠ 0 := ne_of_gt hlogpos
  have hεne : ε ≠ 0 := ne_of_gt hε
  have harg : ε / (C.kB * boyleTemperature C lam ε) =
      Real.log (lam ^ 3 / (lam ^ 3 - 1)) := by
    unfold boyleTemperature
    field_simp [hkBne, hlogne, hεne]
  rw [harg, Real.exp_log (div_pos (lt_trans zero_lt_one hlam3) hdenpos)]

theorem boyleTemperature_factor (C : PhysicalConstants) {lam ε : ℝ}
    (hlam : 1 < lam) (hε : 0 < ε) :
    (lam ^ 3 - 1) * (Real.exp (ε / (C.kB * boyleTemperature C lam ε)) - 1) = 1 := by
  rw [exp_div_kB_mul_boyleTemperature C hlam hε]
  have hlam3 : 1 < lam ^ 3 := one_lt_cube_of_one_lt hlam
  have hden : lam ^ 3 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hlam3)
  have hstep : lam ^ 3 / (lam ^ 3 - 1) - 1 = 1 / (lam ^ 3 - 1) := by
    field_simp [hden]
    ring
  rw [hstep]
  field_simp [hden]

theorem isBoyleTemperature_of_strictMono {B2 : ℝ → ℝ} {TB : ℝ}
    (hTB : 0 < TB) (hroot : B2 TB = 0)
    (hmono : ∀ ⦃T₁ T₂ : ℝ⦄, 0 < T₁ → T₁ < T₂ → B2 T₁ < B2 T₂) :
    IsBoyleTemperature B2 TB := by
  refine ⟨hTB, hroot, ?_, ?_⟩
  · intro T hT hlt
    have h := hmono hT hlt
    linarith
  · intro T hgt
    have h := hmono hTB hgt
    linarith

theorem IsBoyleTemperature.eq_of_eq_zero {B2 : ℝ → ℝ} {TB T : ℝ}
    (h : IsBoyleTemperature B2 TB) (hT : 0 < T) (hzero : B2 T = 0) : T = TB := by
  rcases lt_trichotomy T TB with hlt | heq | hgt
  · have := h.2.2.1 T hT hlt
    linarith
  · exact heq
  · have := h.2.2.2 T hgt
    linarith

theorem IsBoyleTemperature.unique {B2 : ℝ → ℝ} {TB₁ TB₂ : ℝ}
    (h₁ : IsBoyleTemperature B2 TB₁) (h₂ : IsBoyleTemperature B2 TB₂) :
    TB₁ = TB₂ := by
  rcases lt_trichotomy TB₁ TB₂ with hlt | heq | hgt
  · have := h₂.2.2.1 TB₁ h₁.1 hlt
    linarith [h₁.2.1]
  · exact heq
  · have := h₁.2.2.1 TB₂ h₂.1 hgt
    linarith [h₂.2.1]

theorem squareWellSecondVirialCoefficient_eq_zero_at_boyleTemperature
    (C : PhysicalConstants) {σ lam ε : ℝ} (hσ : 0 < σ) (hlam : 1 < lam) (hε : 0 < ε) :
    squareWellSecondVirialCoefficient C (boyleTemperature C lam ε) σ lam ε = 0 := by
  have hTB : 0 < boyleTemperature C lam ε := boyleTemperature_pos C hlam hε
  rw [squareWellSecondVirialCoefficient_eq (C := C) (T := boyleTemperature C lam ε)
    (σ := σ) (lam := lam) (ε := ε) hTB hσ hlam]
  rw [boyleTemperature_factor C hlam hε]
  ring

theorem squareWell_neg_below_boyle
    (C : PhysicalConstants) {σ lam ε T : ℝ}
    (hσ : 0 < σ) (hlam : 1 < lam) (hε : 0 < ε)
    (hT : 0 < T) (hlt : T < boyleTemperature C lam ε) :
    squareWellSecondVirialCoefficient C T σ lam ε < 0 := by
  have hTBpos : 0 < boyleTemperature C lam ε := boyleTemperature_pos C hlam hε
  have hlam3 : 1 < lam ^ 3 := one_lt_cube_of_one_lt hlam
  have hdenpos : 0 < lam ^ 3 - 1 := sub_pos.mpr hlam3
  have hprodpos : 0 < C.kB * T := mul_pos C.kB_pos hT
  have hprodlt : C.kB * T < C.kB * boyleTemperature C lam ε :=
    mul_lt_mul_of_pos_left hlt C.kB_pos
  have hdivlt : ε / (C.kB * boyleTemperature C lam ε) < ε / (C.kB * T) :=
    div_lt_div_of_pos_left hε hprodpos hprodlt
  have hexplt : Real.exp (ε / (C.kB * boyleTemperature C lam ε)) <
      Real.exp (ε / (C.kB * T)) := Real.exp_lt_exp.mpr hdivlt
  rw [exp_div_kB_mul_boyleTemperature C hlam hε] at hexplt
  have hstep : lam ^ 3 / (lam ^ 3 - 1) - 1 < Real.exp (ε / (C.kB * T)) - 1 := by
    linarith
  have hmul := mul_lt_mul_of_pos_left hstep hdenpos
  have hL : (lam ^ 3 - 1) * (lam ^ 3 / (lam ^ 3 - 1) - 1) = 1 := by
    have hden : lam ^ 3 - 1 ≠ 0 := ne_of_gt hdenpos
    field_simp [hden]
    ring
  rw [hL] at hmul
  have hbr : 1 - (lam ^ 3 - 1) * (Real.exp (ε / (C.kB * T)) - 1) < 0 := by
    linarith
  rw [squareWellSecondVirialCoefficient_eq (C := C) (T := T) (σ := σ)
    (lam := lam) (ε := ε) hT hσ hlam]
  have hpre : 0 < 2 * Real.pi * C.NA * σ ^ 3 / 3 := by
    have hpi := Real.pi_pos
    have hNA := C.NA_pos
    positivity
  exact mul_neg_of_pos_of_neg hpre hbr

theorem squareWell_pos_above_boyle
    (C : PhysicalConstants) {σ lam ε T : ℝ}
    (hσ : 0 < σ) (hlam : 1 < lam) (hε : 0 < ε)
    (hgt : boyleTemperature C lam ε < T) :
    0 < squareWellSecondVirialCoefficient C T σ lam ε := by
  have hTBpos : 0 < boyleTemperature C lam ε := boyleTemperature_pos C hlam hε
  have hT : 0 < T := lt_trans hTBpos hgt
  have hlam3 : 1 < lam ^ 3 := one_lt_cube_of_one_lt hlam
  have hdenpos : 0 < lam ^ 3 - 1 := sub_pos.mpr hlam3
  have hprodTB : 0 < C.kB * boyleTemperature C lam ε := mul_pos C.kB_pos hTBpos
  have hprodlt : C.kB * boyleTemperature C lam ε < C.kB * T :=
    mul_lt_mul_of_pos_left hgt C.kB_pos
  have hdivlt : ε / (C.kB * T) < ε / (C.kB * boyleTemperature C lam ε) :=
    div_lt_div_of_pos_left hε hprodTB hprodlt
  have hexplt : Real.exp (ε / (C.kB * T)) <
      Real.exp (ε / (C.kB * boyleTemperature C lam ε)) := Real.exp_lt_exp.mpr hdivlt
  rw [exp_div_kB_mul_boyleTemperature C hlam hε] at hexplt
  have hstep : Real.exp (ε / (C.kB * T)) - 1 < lam ^ 3 / (lam ^ 3 - 1) - 1 := by
    linarith
  have hmul := mul_lt_mul_of_pos_left hstep hdenpos
  have hL : (lam ^ 3 - 1) * (lam ^ 3 / (lam ^ 3 - 1) - 1) = 1 := by
    have hden : lam ^ 3 - 1 ≠ 0 := ne_of_gt hdenpos
    field_simp [hden]
    ring
  rw [hL] at hmul
  have hbr : 0 < 1 - (lam ^ 3 - 1) * (Real.exp (ε / (C.kB * T)) - 1) := by
    linarith
  rw [squareWellSecondVirialCoefficient_eq (C := C) (T := T) (σ := σ)
    (lam := lam) (ε := ε) hT hσ hlam]
  have hpre : 0 < 2 * Real.pi * C.NA * σ ^ 3 / 3 := by
    have hpi := Real.pi_pos
    have hNA := C.NA_pos
    positivity
  exact mul_pos hpre hbr

theorem exampleSecondVirialZ_isExpansion (B C2 : ℝ) :
    IsSecondVirialExpansion (exampleSecondVirialZ B C2) B := by
  refine ⟨fun Vm => C2 / Vm ^ 2, ?_, ⟨|C2| + 1, by positivity, 1, by norm_num, ?_⟩⟩
  · intro Vm hVm
    simp [exampleSecondVirialZ]
  · intro V hV
    have hV2 : 0 ≤ V ^ 2 := sq_nonneg V
    rw [abs_div, abs_of_nonneg hV2]
    exact div_le_div_of_nonneg_right (by linarith [abs_nonneg C2]) hV2

/-! ## Dimension and unit checks -/

theorem dimension_avogadro_volume :
    Dimension.invAmount + Dimension.volume = Dimension.molarVolume := by decide

theorem dimension_BoltzmannTemperature :
    (Dimension.energy - Dimension.temperature) + Dimension.temperature =
      Dimension.energy := by decide

theorem dimension_gasConstant :
    Dimension.molarEnergy - Dimension.temperature =
      Dimension.energy - Dimension.temperature - Dimension.amount := by decide

theorem dimension_mayer_argument :
    Dimension.energy -
      ((Dimension.energy - Dimension.temperature) + Dimension.temperature) =
      Dimension.dimensionless := by decide

theorem dimension_compressibility_numerator :
    Dimension.pressure + Dimension.molarVolume = Dimension.molarEnergy := by decide

theorem dimension_compressibility_denominator :
    (Dimension.energy - Dimension.temperature - Dimension.amount) +
      Dimension.temperature = Dimension.molarEnergy := by decide

theorem dimension_B2 :
    Dimension.invAmount + (Dimension.area + Dimension.length) =
      Dimension.molarVolume := by decide

theorem avogadroUnit_toSI : avogadroUnit.toSI = 1 := rfl
theorem molarVolumeUnit_toSI : molarVolumeUnit.toSI = 1 := rfl
theorem cubicMeter_toSI : SIUnit.cubicMeter.toSI = 1 := rfl
theorem mole_toSI : SIUnit.mole.toSI = 1 := rfl

end

end ChemLean.B2PAIR
