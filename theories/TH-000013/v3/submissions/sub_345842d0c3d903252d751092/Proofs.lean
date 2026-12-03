/-
  Relation proofs: the two-state BIND-to-WHAM bridge.

  The main construction realizes the BIND equilibrium occupancy as a
  normalized two-state WHAM density on the two-point grid `{-1,+1}` and
  then applies the WHAM normalization/gauge theorem.  This is a
  conditional composition on the declared two-state bridge, not a claim
  that WHAM determines `K_d` or that the full WHAM model is chemically
  equivalent to one-site binding.
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option maxHeartbeats 800000

noncomputable section

namespace ChemRelation

open WHAM BIND

/-! ## Bias and denominator reductions for the bridge windows -/

/-- The first bridge window has the same bias as the first WHAM witness. -/
theorem bindingBias_one (Kd ligand β : ℝ) (hKd : 0 < Kd) (hligand : 0 ≤ ligand)
    (x : ℝ) :
    WHAM.biasEnergy (bindingWindow1 Kd ligand β hKd hligand) x =
      WHAM.biasEnergy WHAM.witnessW1 x :=
  rfl

/-- The second bridge window has the same bias as the second WHAM witness. -/
theorem bindingBias_two (Kd ligand β : ℝ) (hKd : 0 < Kd) (hligand : 0 ≤ ligand)
    (x : ℝ) :
    WHAM.biasEnergy (bindingWindow2 Kd ligand β hKd hligand) x =
      WHAM.biasEnergy WHAM.witnessW2 x :=
  rfl

/-- The bridge denominator is the denominator over the reused witness
  windows; replacing the histograms does not change it. -/
theorem bindingDenom_eq (Kd ligand β : ℝ) (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) (x : ℝ) :
    WHAM.denominator WHAM.realExpLaw β (bindingF Kd ligand β)
      (bindingWindows Kd ligand β hKd hligand) x =
    bindingDenom β (bindingF Kd ligand β) x := by
  simp [bindingWindows, bindingWindow1, bindingWindow2, bindingDenom,
    WHAM.denominator, WHAM.sumMap, WHAM.witnessWindows, WHAM.biasEnergy]

/-! ## Positivity of the two-state partition sums -/

/-- The first two-state partition sum is positive. -/
theorem bindingI1_pos {Kd ligand β : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) :
    0 < bindingI1 Kd ligand β := by
  unfold bindingI1
  have h1 : 0 < 1 - bindingTheta Kd ligand := by
    linarith [bindingTheta_lt_one hKd hligand]
  have h2 : 0 ≤ bindingTheta Kd ligand * Real.exp (-(β * Real.log 3)) :=
    mul_nonneg (bindingTheta_nonneg hKd hligand) (Real.exp_pos _).le
  linarith

/-- The second two-state partition sum is positive. -/
theorem bindingI2_pos {Kd ligand β : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) :
    0 < bindingI2 Kd ligand β := by
  unfold bindingI2
  have h1 : 0 < 1 - bindingTheta Kd ligand := by
    linarith [bindingTheta_lt_one hKd hligand]
  have h2 : 0 < (1 - bindingTheta Kd ligand) * Real.exp (-(β * Real.log 3)) :=
    mul_pos h1 (Real.exp_pos _)
  have h3 : 0 ≤ bindingTheta Kd ligand := bindingTheta_nonneg hKd hligand
  linarith

/-! ## The bridge probabilities and the BIND odds ratio -/

/-- The bound-state bridge mass is the BIND occupancy. -/
theorem bindingPmf_one_eq (Kd ligand : ℝ) :
    bindingPmf Kd ligand 1 = bindingTheta Kd ligand := by
  simp [bindingPmf]
  norm_num

/-- The unbound-state bridge mass is one minus the BIND occupancy. -/
theorem bindingPmf_neg_one_eq (Kd ligand : ℝ) :
    bindingPmf Kd ligand (-1) = 1 - bindingTheta Kd ligand := by
  simp [bindingPmf]

/-- The bridge odds ratio is the BIND mass-action ratio `[L]/K_d`.
  This is the exact two-state interface used by the composition; it is not
  an additional chemical assumption. -/
theorem bindingPmf_odds {Kd ligand : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) :
    bindingPmf Kd ligand 1 / bindingPmf Kd ligand (-1) = ligand / Kd := by
  rw [bindingPmf_one_eq, bindingPmf_neg_one_eq]
  unfold bindingTheta BIND.fractionalOccupancy
  have hden : Kd + ligand ≠ 0 := by positivity
  have hKdne : Kd ≠ 0 := hKd.ne'
  field_simp [hden, hKdne]
  ring

/-- The declared two-state bridge premise holds by definitional unfolding
  of the bridge density. -/
theorem bridgePremise_holds : BridgePremise where
  bound_eq := by
    intro Kd ligand _ _
    exact bindingPmf_one_eq Kd ligand
  unbound_eq := by
    intro Kd ligand _ _
    exact bindingPmf_neg_one_eq Kd ligand

/-! ## The second WHAM equation for the bridge -/

/-- The first bridge offset inverts the first partition sum. -/
theorem bindingF_one_exp {Kd ligand β : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) (hβ : β ≠ 0) :
    Real.exp (-(β * bindingF Kd ligand β 1)) = bindingI1 Kd ligand β := by
  have hI := bindingI1_pos (β := β) hKd hligand
  simp only [bindingF]
  norm_num
  rw [show β * (β⁻¹ * Real.log (bindingI1 Kd ligand β)) =
      Real.log (bindingI1 Kd ligand β) by
    field_simp [hβ]]
  exact Real.exp_log hI

/-- The second bridge offset inverts the second partition sum. -/
theorem bindingF_two_exp {Kd ligand β : ℝ} (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) (hβ : β ≠ 0) :
    Real.exp (-(β * bindingF Kd ligand β 2)) = bindingI2 Kd ligand β := by
  have hI := bindingI2_pos (β := β) hKd hligand
  simp only [bindingF]
  norm_num
  rw [show β * (β⁻¹ * Real.log (bindingI2 Kd ligand β)) =
      Real.log (bindingI2 Kd ligand β) by
    field_simp [hβ]]
  exact Real.exp_log hI

/-- The first window's WHAM integral is the first partition sum. -/
theorem bindingIntegral_one (Kd ligand β : ℝ) (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) :
    WHAM.gridIntegral bindingGrid
      (fun x => Real.exp
        (-(β * WHAM.biasEnergy (bindingWindow1 Kd ligand β hKd hligand) x)) *
        bindingPmf Kd ligand x) = bindingI1 Kd ligand β := by
  simp [bindingGrid, WHAM.witnessGrid, WHAM.gridIntegral, bindingPmf, bindingI1,
    WHAM.biasEnergy, bindingWindow1, WHAM.witnessW1, WHAM.witnessK]
  norm_num
  ring

/-- The second window's WHAM integral is the second partition sum. -/
theorem bindingIntegral_two (Kd ligand β : ℝ) (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) :
    WHAM.gridIntegral bindingGrid
      (fun x => Real.exp
        (-(β * WHAM.biasEnergy (bindingWindow2 Kd ligand β hKd hligand) x)) *
        bindingPmf Kd ligand x) = bindingI2 Kd ligand β := by
  simp [bindingGrid, WHAM.witnessGrid, WHAM.gridIntegral, bindingPmf, bindingI2,
    WHAM.biasEnergy, bindingWindow2, WHAM.witnessW2, WHAM.witnessK]
  norm_num
  ring

/-- The first bridge window satisfies the second WHAM equation. -/
theorem binding_fEquation_one (Kd ligand β : ℝ) (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) (hβ : β ≠ 0) :
    WHAM.realExpLaw.exp
        (-(β * bindingF Kd ligand β
          (bindingWindow1 Kd ligand β hKd hligand).id)) =
      WHAM.gridIntegral bindingGrid
        (fun x => WHAM.realExpLaw.exp
          (-(β * WHAM.biasEnergy (bindingWindow1 Kd ligand β hKd hligand) x)) *
          bindingPmf Kd ligand x) := by
  simpa [WHAM.realExpLaw, bindingWindow1, WHAM.witnessW1] using
    (bindingF_one_exp (Kd := Kd) (ligand := ligand) (β := β) hKd hligand hβ).trans
      (bindingIntegral_one (Kd := Kd) (ligand := ligand) (β := β) hKd hligand).symm

/-- The second bridge window satisfies the second WHAM equation. -/
theorem binding_fEquation_two (Kd ligand β : ℝ) (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) (hβ : β ≠ 0) :
    WHAM.realExpLaw.exp
        (-(β * bindingF Kd ligand β
          (bindingWindow2 Kd ligand β hKd hligand).id)) =
      WHAM.gridIntegral bindingGrid
        (fun x => WHAM.realExpLaw.exp
          (-(β * WHAM.biasEnergy (bindingWindow2 Kd ligand β hKd hligand) x)) *
          bindingPmf Kd ligand x) := by
  simpa [WHAM.realExpLaw, bindingWindow2, WHAM.witnessW2] using
    (bindingF_two_exp (Kd := Kd) (ligand := ligand) (β := β) hKd hligand hβ).trans
      (bindingIntegral_two (Kd := Kd) (ligand := ligand) (β := β) hKd hligand).symm

/-! ## The first WHAM equation for the bridge -/

/-- The bridge density satisfies the first binned WHAM equation on the
  two-point grid. -/
theorem binding_pmfEquation (Kd ligand β : ℝ) (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) (x : ℝ) (hx : x ∈ bindingGrid) :
    bindingPmf Kd ligand x =
      WHAM.histogramSum (bindingWindows Kd ligand β hKd hligand) x /
        WHAM.denominator WHAM.realExpLaw β (bindingF Kd ligand β)
          (bindingWindows Kd ligand β hKd hligand) x := by
  rw [bindingDenom_eq (Kd := Kd) (ligand := ligand) (β := β) hKd hligand x]
  have hx' : x = -1 ∨ x = 1 := by
    simpa [bindingGrid, WHAM.witnessGrid] using hx
  rcases hx' with rfl | rfl
  · simp [WHAM.histogramSum, WHAM.sumMap, bindingWindows, bindingWindow1,
      bindingWindow2, bindingHist, bindingPmf]
    field_simp [bindingDenom_ne_zero]
  · simp [WHAM.histogramSum, WHAM.sumMap, bindingWindows, bindingWindow1,
      bindingWindow2, bindingHist, bindingPmf]
    norm_num
    field_simp [bindingDenom_ne_zero]

/-! ## The bridge WHAM solution -/

/-- The BIND two-state occupancy, read as a normalized WHAM solution on the
  two-point bridge grid. -/
def bindingWhamSolution (Kd ligand β : ℝ) (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) (hβ : β ≠ 0) :
    WHAM.WhamSolution WHAM.realExpLaw β bindingGrid
      (bindingWindows Kd ligand β hKd hligand) where
  pmf := bindingPmf Kd ligand
  f := bindingF Kd ligand β
  pmfEquation := by
    intro x hx
    exact binding_pmfEquation Kd ligand β hKd hligand x hx
  fEquation := by
    intro w hw
    simp only [bindingWindows, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact binding_fEquation_one Kd ligand β hKd hligand hβ
    · exact binding_fEquation_two Kd ligand β hKd hligand hβ
  denominatorNonzero := by
    intro x
    rw [bindingDenom_eq (Kd := Kd) (ligand := ligand) (β := β) hKd hligand x]
    exact bindingDenom_ne_zero β (bindingF Kd ligand β) x
  normalization := bindingPmf_mass_one hKd hligand
  pmfNonneg := by
    intro x hx
    have hx' : x = -1 ∨ x = 1 := by
      simpa [bindingGrid, WHAM.witnessGrid] using hx
    exact bindingPmf_nonneg hKd hligand hx'

/-- The bridge density's gauge rescaling has unit mass exactly at `C = 0`,
  by the WHAM normalization theorem. -/
theorem binding_gauge_normalized_iff (Kd ligand β C : ℝ) (hKd : 0 < Kd)
    (hligand : 0 ≤ ligand) (hβ : β ≠ 0) :
    WHAM.gridIntegral bindingGrid
      (WHAM.rescaledPmf WHAM.realExpLaw β C (bindingPmf Kd ligand)) = 1 ↔
      C = 0 := by
  let S := bindingWhamSolution Kd ligand β hKd hligand hβ
  have hS : S.pmf = bindingPmf Kd ligand := rfl
  simpa [hS] using
    (WHAM.gauge_rescaled_normalized_iff WHAM.realExpLaw β C hβ bindingGrid
      (bindingWindows Kd ligand β hKd hligand) S)

/-! ## Composition with BIND equilibrium occupancy -/

/-- Conditional composition: every BIND equilibrium occupancy is the
  bound-state mass of a normalized two-state WHAM solution, and the WHAM
  normalization theorem fixes the additive Boltzmann gauge of that
  solution at `C = 0`. -/
theorem binding_occupancy_two_state_gauge
    (rates : ChemLean.Kernel.PreEquilibriumApprox)
    (ligand totalReceptor freeReceptor complex β : ℝ)
    (hligand : 0 ≤ ligand) (htotal : 0 < totalReceptor)
    (hreceptor : 0 ≤ freeReceptor) (hcomplex : 0 ≤ complex)
    (hconservation : totalReceptor = freeReceptor + complex)
    (hbalance : rates.kForward * ligand * freeReceptor = rates.kReverse * complex)
    (hβ : β ≠ 0) (hb : BridgePremise) :
    ∃ S : WHAM.WhamSolution WHAM.realExpLaw β bindingGrid
        (bindingWindows (BIND.dissociationConstant rates) ligand β
          (BIND.dissociationConstant_pos rates) hligand),
      S.pmf 1 = complex / totalReceptor ∧
      (∀ C, WHAM.gridIntegral bindingGrid
        (WHAM.rescaledPmf WHAM.realExpLaw β C S.pmf) = 1 ↔ C = 0) := by
  have hKd : 0 < BIND.dissociationConstant rates := BIND.dissociationConstant_pos rates
  have hocc := BIND.equilibrium_occupancy rates ligand totalReceptor freeReceptor complex
    hligand htotal hreceptor hcomplex hconservation hbalance
  refine ⟨bindingWhamSolution (BIND.dissociationConstant rates) ligand β hKd hligand hβ,
    ?_, ?_⟩
  · change bindingPmf (BIND.dissociationConstant rates) ligand 1 =
      complex / totalReceptor
    rw [hb.bound_eq hKd hligand]
    exact hocc.symm
  · intro C
    exact binding_gauge_normalized_iff (BIND.dissociationConstant rates) ligand β C
      hKd hligand hβ

/-! ## Concrete non-vacuity witness -/

/-- At `[L] = K_d = 1`, the BIND occupancy is the half-saturation value
  `1/2`; this is the value used by the concrete bridge witness. -/
theorem binding_witness_occupancy :
    BIND.fractionalOccupancy 1 1 = 1 / 2 :=
  BIND.fractionalOccupancy_half (by norm_num)

/-- Concrete non-vacuity witness: the bridge density at `K_d = 1`, `[L] = 1`
  has bound-state mass `1/2`, its gauge rescaling has unit mass exactly at
  `C = 0`, and the nontrivial shift `C = 1` changes the mass. -/
theorem binding_witness :
    ∃ S : WHAM.WhamSolution WHAM.realExpLaw 1 bindingGrid
        (bindingWindows 1 1 1 (by norm_num) (by norm_num)),
      S.pmf 1 = BIND.fractionalOccupancy 1 1 ∧
      (∀ C, WHAM.gridIntegral bindingGrid
        (WHAM.rescaledPmf WHAM.realExpLaw 1 C S.pmf) = 1 ↔ C = 0) ∧
      WHAM.gridIntegral bindingGrid
        (WHAM.rescaledPmf WHAM.realExpLaw 1 0 S.pmf) = 1 ∧
      WHAM.gridIntegral bindingGrid
        (WHAM.rescaledPmf WHAM.realExpLaw 1 1 S.pmf) ≠ 1 := by
  let S := bindingWhamSolution 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · change bindingPmf 1 1 1 = BIND.fractionalOccupancy 1 1
    simp [bindingPmf, bindingTheta]
    norm_num
  · intro C
    exact binding_gauge_normalized_iff 1 1 1 C (by norm_num) (by norm_num) (by norm_num)
  · exact (binding_gauge_normalized_iff 1 1 1 0 (by norm_num) (by norm_num) (by norm_num)).mpr rfl
  · intro hm
    have h10 : (1 : ℝ) = 0 :=
      (binding_gauge_normalized_iff 1 1 1 1 (by norm_num) (by norm_num) (by norm_num)).mp hm
    norm_num at h10

end ChemRelation
