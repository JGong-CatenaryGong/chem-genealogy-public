import Definitions
import Proofs.Core

namespace ChemLean.B2PAIR

open MeasureTheory Set
open ChemLean.Kernel

noncomputable section

/-! ## Main theorems -/

theorem hardSphereSecondVirialCoefficient_eq
    (C : PhysicalConstants) {T σ : ℝ} (hT : 0 < T) (hσ : 0 < σ) :
    hardSphereSecondVirialCoefficient C T σ = 2 * Real.pi * C.NA * σ ^ 3 / 3 := by
  unfold hardSphereSecondVirialCoefficient secondVirialCoefficientOfWeight
  have hfun : (fun r : ℝ => (hardSphereWeight σ r - 1) * r ^ 2) =
      fun r => hardSphereMayer σ r * r ^ 2 := rfl
  rw [hfun, hardSphereIntegral_eq hσ]
  ring

theorem hardSphereSecondVirialCoefficient_temperature_independent
    (C : PhysicalConstants) {σ : ℝ} (hσ : 0 < σ) {T₁ T₂ : ℝ}
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) :
    hardSphereSecondVirialCoefficient C T₁ σ =
      hardSphereSecondVirialCoefficient C T₂ σ := by
  rw [hardSphereSecondVirialCoefficient_eq C hT₁ hσ,
    hardSphereSecondVirialCoefficient_eq C hT₂ hσ]

theorem squareWell_isBoyleTemperature
    (C : PhysicalConstants) {σ lam ε : ℝ}
    (hσ : 0 < σ) (hlam : 1 < lam) (hε : 0 < ε) :
    IsBoyleTemperature
      (fun T => squareWellSecondVirialCoefficient C T σ lam ε)
      (boyleTemperature C lam ε) := by
  refine ⟨boyleTemperature_pos C hlam hε,
    squareWellSecondVirialCoefficient_eq_zero_at_boyleTemperature C hσ hlam hε, ?_, ?_⟩
  · intro T hT hlt
    exact squareWell_neg_below_boyle C hσ hlam hε hT hlt
  · intro T hgt
    exact squareWell_pos_above_boyle C hσ hlam hε hgt

theorem squareWellSecondVirialCoefficient_eq_zero_iff
    (C : PhysicalConstants) {σ lam ε T : ℝ}
    (hσ : 0 < σ) (hlam : 1 < lam) (hε : 0 < ε) (hT : 0 < T) :
    squareWellSecondVirialCoefficient C T σ lam ε = 0 ↔
      T = boyleTemperature C lam ε := by
  constructor
  · intro hzero
    exact IsBoyleTemperature.eq_of_eq_zero
      (squareWell_isBoyleTemperature C hσ hlam hε) hT hzero
  · intro hT_eq
    rw [hT_eq]
    exact squareWellSecondVirialCoefficient_eq_zero_at_boyleTemperature C hσ hlam hε

/-! ## General sign and monotonicity criteria -/

theorem secondVirialCoefficient_nonneg_of_repulsive
    (C : PhysicalConstants) {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu : ∀ r ∈ Set.Ici (0 : ℝ), 0 ≤ u r)
    (hconv : IntegrableOn
      (fun r : ℝ => mayerFunction C.kB T u r * r ^ 2) (Set.Ici 0)) :
    0 ≤ secondVirialCoefficient C T u := by
  have hden : 0 < C.kB * T := mul_pos C.kB_pos hT
  have hle : ∀ r ∈ Set.Ici (0 : ℝ), mayerFunction C.kB T u r * r ^ 2 ≤ 0 := by
    intro r hr
    have hnonneg : 0 ≤ u r := hu r hr
    have harg : -(u r) / (C.kB * T) ≤ 0 := by
      have hdiv : 0 ≤ u r / (C.kB * T) := div_nonneg hnonneg (le_of_lt hden)
      have heq : -(u r) / (C.kB * T) = -(u r / (C.kB * T)) := by ring
      rw [heq]
      linarith
    have hexp : Real.exp (-(u r) / (C.kB * T)) ≤ 1 := by
      have h := Real.exp_le_exp.mpr harg
      simpa using h
    have hmf : mayerFunction C.kB T u r ≤ 0 := by
      unfold mayerFunction boltzmannFactor
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hmf (sq_nonneg r)
  have hint : ∫ r in Set.Ici (0 : ℝ), mayerFunction C.kB T u r * r ^ 2 ≤ 0 :=
    setIntegral_nonpos measurableSet_Ici hle
  have hcoef : 0 < 2 * Real.pi * C.NA := by
    have hpi := Real.pi_pos
    have hNA := C.NA_pos
    positivity
  have heq : secondVirialCoefficient C T u =
      (2 * Real.pi * C.NA) *
        (-(∫ r in Set.Ici (0 : ℝ), mayerFunction C.kB T u r * r ^ 2)) := by
    unfold secondVirialCoefficient secondVirialIntegral
    ring
  rw [heq]
  exact mul_nonneg (le_of_lt hcoef) (neg_nonneg.mpr hint)

theorem secondVirialCoefficient_nonpos_of_attractive
    (C : PhysicalConstants) {T : ℝ} (hT : 0 < T) {u : ℝ → ℝ}
    (hu : ∀ r ∈ Set.Ici (0 : ℝ), u r ≤ 0)
    (hconv : IntegrableOn
      (fun r : ℝ => mayerFunction C.kB T u r * r ^ 2) (Set.Ici 0)) :
    secondVirialCoefficient C T u ≤ 0 := by
  have hden : 0 < C.kB * T := mul_pos C.kB_pos hT
  have hge : ∀ r ∈ Set.Ici (0 : ℝ), 0 ≤ mayerFunction C.kB T u r * r ^ 2 := by
    intro r hr
    have hu0 : u r ≤ 0 := hu r hr
    have harg : 0 ≤ -(u r) / (C.kB * T) :=
      div_nonneg (by linarith) (le_of_lt hden)
    have hexp : 1 ≤ Real.exp (-(u r) / (C.kB * T)) := by
      have h := Real.exp_le_exp.mpr harg
      simpa using h
    have hmf : 0 ≤ mayerFunction C.kB T u r := by
      unfold mayerFunction boltzmannFactor
      linarith
    exact mul_nonneg hmf (sq_nonneg r)
  have hint : 0 ≤ ∫ r in Set.Ici (0 : ℝ), mayerFunction C.kB T u r * r ^ 2 :=
    setIntegral_nonneg measurableSet_Ici hge
  have hcoef : 0 < 2 * Real.pi * C.NA := by
    have hpi := Real.pi_pos
    have hNA := C.NA_pos
    positivity
  have heq : secondVirialCoefficient C T u =
      (-2 * Real.pi * C.NA) *
        ∫ r in Set.Ici (0 : ℝ), mayerFunction C.kB T u r * r ^ 2 := rfl
  rw [heq]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hint

theorem secondVirialCoefficient_antitone_potential
    (C : PhysicalConstants) {T : ℝ} (hT : 0 < T) {u₁ u₂ : ℝ → ℝ}
    (hu : ∀ r ∈ Set.Ici (0 : ℝ), u₂ r ≤ u₁ r)
    (hconv₁ : IntegrableOn
      (fun r : ℝ => mayerFunction C.kB T u₁ r * r ^ 2) (Set.Ici 0))
    (hconv₂ : IntegrableOn
      (fun r : ℝ => mayerFunction C.kB T u₂ r * r ^ 2) (Set.Ici 0)) :
    secondVirialCoefficient C T u₂ ≤ secondVirialCoefficient C T u₁ := by
  have hden : 0 < C.kB * T := mul_pos C.kB_pos hT
  have hle : ∀ r ∈ Set.Ici (0 : ℝ),
      mayerFunction C.kB T u₁ r * r ^ 2 ≤ mayerFunction C.kB T u₂ r * r ^ 2 := by
    intro r hr
    have h1 : -(u₁ r) / (C.kB * T) ≤ -(u₂ r) / (C.kB * T) :=
      div_le_div_of_nonneg_right (by linarith [hu r hr]) (le_of_lt hden)
    have hexp : Real.exp (-(u₁ r) / (C.kB * T)) ≤
        Real.exp (-(u₂ r) / (C.kB * T)) := Real.exp_le_exp.mpr h1
    have hmf : mayerFunction C.kB T u₁ r ≤ mayerFunction C.kB T u₂ r := by
      unfold mayerFunction boltzmannFactor
      linarith
    exact mul_le_mul_of_nonneg_right hmf (sq_nonneg r)
  have hint : ∫ r in Set.Ici (0 : ℝ), mayerFunction C.kB T u₁ r * r ^ 2 ≤
      ∫ r in Set.Ici (0 : ℝ), mayerFunction C.kB T u₂ r * r ^ 2 :=
    setIntegral_mono_on hconv₁ hconv₂ measurableSet_Ici hle
  have hcoef : 0 < 2 * Real.pi * C.NA := by
    have hpi := Real.pi_pos
    have hNA := C.NA_pos
    positivity
  have hnegcoef : -2 * Real.pi * C.NA ≤ 0 := by linarith
  have hmul := mul_le_mul_of_nonpos_left hint hnegcoef
  unfold secondVirialCoefficient secondVirialIntegral
  exact hmul

/-! ## Leading-coefficient uniqueness -/

theorem secondVirialCoefficient_unique_of_expansion {Z : ℝ → ℝ} {B B' : ℝ}
    (h : IsSecondVirialExpansion Z B) (h' : IsSecondVirialExpansion Z B') :
    B = B' := by
  obtain ⟨e, he, M, hM, V₀, hV₀, hebound⟩ := h
  obtain ⟨e', he', M', hM', V₀', hV₀', he'bound⟩ := h'
  by_contra hne
  have hdiff_pos : 0 < |B - B'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  set V : ℝ := max (max V₀ V₀' + 1) ((M' + M) / |B - B'| + 1) with hVdef
  have hV_ge1 : max V₀ V₀' + 1 ≤ V := le_max_left _ _
  have hV_ge2 : (M' + M) / |B - B'| + 1 ≤ V := le_max_right _ _
  have hV₀le : V₀ ≤ V := by
    have hmax : V₀ ≤ max V₀ V₀' := le_max_left _ _
    linarith
  have hV₀'le : V₀' ≤ V := by
    have hmax : V₀' ≤ max V₀ V₀' := le_max_right _ _
    linarith
  have hVpos : 0 < V := by linarith [hV₀, hV₀le]
  have hVne : V ≠ 0 := ne_of_gt hVpos
  have hZ1 := he V hVpos
  have hZ2 := he' V hVpos
  have hsub : B / V + e V = B' / V + e' V := by linarith
  have hBdiff : B - B' = V * (e' V - e V) := by
    have hmul : V * (B / V + e V) = V * (B' / V + e' V) := by rw [hsub]
    field_simp [hVne] at hmul
    linarith
  have hbound1 : |e' V| ≤ M' / V ^ 2 := he'bound V hV₀'le
  have hbound2 : |e V| ≤ M / V ^ 2 := hebound V hV₀le
  have htriangle : |e' V - e V| ≤ |e' V| + |e V| := by
    calc |e' V - e V| = |e' V + (-e V)| := by ring_nf
      _ ≤ |e' V| + |(-e V)| := abs_add_le _ _
      _ = |e' V| + |e V| := by rw [abs_neg]
  have hle : |e' V - e V| ≤ (M' + M) / V ^ 2 := by
    have hsum : |e' V| + |e V| ≤ M' / V ^ 2 + M / V ^ 2 :=
      add_le_add hbound1 hbound2
    have heqsum : M' / V ^ 2 + M / V ^ 2 = (M' + M) / V ^ 2 := by ring
    linarith
  have habs : |B - B'| = V * |e' V - e V| := by
    rw [hBdiff, abs_mul, abs_of_pos hVpos]
  have hbound : |B - B'| ≤ (M' + M) / V := by
    rw [habs]
    calc V * |e' V - e V| ≤ V * ((M' + M) / V ^ 2) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt hVpos)
      _ = (M' + M) / V := by
          field_simp [hVne]
  have hlt : (M' + M) / V < |B - B'| := by
    rw [div_lt_iff₀ hVpos]
    have hVgt : (M' + M) / |B - B'| < V := by linarith
    have hm := (div_lt_iff₀ hdiff_pos).mp hVgt
    linarith
  linarith

/-! ## Non-triviality and concrete witnesses -/

theorem unitConstants_exists :
    ∃ C : PhysicalConstants, C.R = 1 ∧ C.kB = 1 ∧ C.NA = 1 :=
  ⟨unitConstants, rfl, rfl, rfl⟩

theorem unitHardSphereWitness :
    hardSphereSecondVirialCoefficient unitConstants 1 1 = 2 * Real.pi / 3 := by
  rw [hardSphereSecondVirialCoefficient_eq unitConstants
    (T := 1) (σ := 1) (by norm_num) (by norm_num)]
  simp [unitConstants]

theorem unitHardSphereWitness_pos :
    0 < hardSphereSecondVirialCoefficient unitConstants 1 1 := by
  rw [unitHardSphereWitness]
  have hpi := Real.pi_pos
  positivity

theorem sampleHardSphereWitness :
    hardSphereSecondVirialCoefficient unitConstants 2 3 = 18 * Real.pi := by
  rw [hardSphereSecondVirialCoefficient_eq unitConstants
    (T := 2) (σ := 3) (by norm_num) (by norm_num)]
  simp [unitConstants]
  ring

theorem squareWellWitness :
    IsBoyleTemperature
      (fun T => squareWellSecondVirialCoefficient unitConstants T 1 2 1)
      (boyleTemperature unitConstants 2 1) :=
  squareWell_isBoyleTemperature unitConstants
    (σ := 1) (lam := 2) (ε := 1) (by norm_num) (by norm_num) (by norm_num)

theorem squareWellWitness_zero :
    squareWellSecondVirialCoefficient unitConstants (boyleTemperature unitConstants 2 1) 1 2 1 = 0 :=
  squareWellWitness.2.1

theorem squareWellWitness_below :
    squareWellSecondVirialCoefficient unitConstants
      (boyleTemperature unitConstants 2 1 / 2) 1 2 1 < 0 := by
  have hpos : 0 < boyleTemperature unitConstants 2 1 := squareWellWitness.1
  exact squareWellWitness.2.2.1 _ (by linarith) (by linarith)

theorem squareWellWitness_above :
    0 < squareWellSecondVirialCoefficient unitConstants
      (2 * boyleTemperature unitConstants 2 1) 1 2 1 := by
  have hpos : 0 < boyleTemperature unitConstants 2 1 := squareWellWitness.1
  exact squareWellWitness.2.2.2 _ (by linarith)

theorem virialExpansionWitness :
    IsSecondVirialExpansion (exampleSecondVirialZ 2 1) 2 :=
  exampleSecondVirialZ_isExpansion 2 1

theorem virialExpansionWitness_unique (B' : ℝ)
    (h : IsSecondVirialExpansion (exampleSecondVirialZ 2 1) B') : B' = 2 :=
  (secondVirialCoefficient_unique_of_expansion (exampleSecondVirialZ_isExpansion 2 1) h).symm

end

end ChemLean.B2PAIR
