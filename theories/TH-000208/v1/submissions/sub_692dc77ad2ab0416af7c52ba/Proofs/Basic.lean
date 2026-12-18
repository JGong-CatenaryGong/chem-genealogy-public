import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section

namespace CONVEXPHASE

/-- Convex combinations of admissible compositions remain admissible. -/
theorem mixtureComposition_mem {xα xβ lam : ℝ}
    (hxα : xα ∈ compositionDomain) (hxβ : xβ ∈ compositionDomain)
    (hlam : lam ∈ compositionDomain) :
    mixtureComposition xα xβ lam ∈ compositionDomain := by
  have h := (convex_Icc (0 : ℝ) 1) hxα hxβ
    (sub_nonneg.mpr hlam.2) hlam.1 (by ring : (1 - lam) + lam = 1)
  simpa only [compositionDomain, mixtureComposition, smul_eq_mul] using h

/-- The lower convex envelope is below the energy of every feasible two-phase
    mixture. This is Jensen's inequality followed by the phase-wise bounds. -/
theorem envelope_le_twoPhaseMixture {ι : Type*} {phases : ι → PhaseCurve}
    {E : ℝ → ℝ} (hE : IsLowerConvexEnvelope phases E)
    (M : TwoPhaseMixture ι) :
    E M.overallComposition ≤ M.molarEnergy phases := by
  have hconv := hE.1.2 M.xα_mem M.xβ_mem
    (sub_nonneg.mpr M.fractionBeta_mem.2) M.fractionBeta_mem.1
    (by ring : (1 - M.fractionBeta) + M.fractionBeta = 1)
  have hα := hE.2.1 M.α M.xα M.xα_mem
  have hβ := hE.2.1 M.β M.xβ M.xβ_mem
  have hweightedα := mul_le_mul_of_nonneg_left hα
    (sub_nonneg.mpr M.fractionBeta_mem.2)
  have hweightedβ := mul_le_mul_of_nonneg_left hβ M.fractionBeta_mem.1
  simp only [smul_eq_mul] at hconv
  dsimp [TwoPhaseMixture.overallComposition, TwoPhaseMixture.molarEnergy,
    mixtureComposition, mixtureEnergy]
  linarith

/-- At a conserved overall composition, no feasible two-phase mixture lies
    below the lower convex envelope. -/
theorem envelope_le_feasible_mixture {ι : Type*} {phases : ι → PhaseCurve}
    {E : ℝ → ℝ} (hE : IsLowerConvexEnvelope phases E)
    (M : TwoPhaseMixture ι) {x : ℝ} (hx : M.FeasibleAt x) :
    E x ≤ M.molarEnergy phases := by
  rw [← hx]
  exact envelope_le_twoPhaseMixture hE M

/-- Every affine function is convex on every convex set. -/
theorem tangentLine_convexOn (m b : ℝ) {s : Set ℝ} (hs : Convex ℝ s) :
    ConvexOn ℝ s (tangentLine m b) := by
  refine ⟨hs, ?_⟩
  intro x hx y hy u v hu hv huv
  have hv' : v = 1 - u := by linarith
  subst v
  simp only [tangentLine, smul_eq_mul]
  apply le_of_eq
  ring

/-- A common tangent has equal derivatives, and either derivative equals the
    secant slope between the two distinct tangent points. -/
theorem common_tangent_slopes {ι : Type*} {phases : ι → PhaseCurve}
    {α β : ι} {xα xβ m b : ℝ}
    (T : CommonTangent phases α β xα xβ m b) (hne : xα ≠ xβ) :
    deriv (phases α).g xα = deriv (phases β).g xβ ∧
    deriv (phases β).g xβ =
      ((phases β).g xβ - (phases α).g xα) / (xβ - xα) := by
  refine ⟨T.slope_α.deriv.trans T.slope_β.deriv.symm, ?_⟩
  rw [T.slope_β.deriv]
  have hden : xβ - xα ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  apply (eq_div_iff hden).2
  rw [T.value_α, T.value_β]
  simp only [tangentLine]
  ring

/-- On a common tangent, the A chemical potential is the tangent intercept. -/
theorem common_tangent_muA_α {ι : Type*} {phases : ι → PhaseCurve}
    {α β : ι} {xα xβ m b : ℝ}
    (T : CommonTangent phases α β xα xβ m b) :
    chemicalPotentialA (phases α) xα = b := by
  unfold chemicalPotentialA
  rw [T.slope_α.deriv, T.value_α]
  simp only [tangentLine]
  ring

/-- On a common tangent, the A chemical potential in β is the same intercept. -/
theorem common_tangent_muA_β {ι : Type*} {phases : ι → PhaseCurve}
    {α β : ι} {xα xβ m b : ℝ}
    (T : CommonTangent phases α β xα xβ m b) :
    chemicalPotentialA (phases β) xβ = b := by
  unfold chemicalPotentialA
  rw [T.slope_β.deriv, T.value_β]
  simp only [tangentLine]
  ring

/-- On a common tangent, the B chemical potential is the tangent value at one. -/
theorem common_tangent_muB_α {ι : Type*} {phases : ι → PhaseCurve}
    {α β : ι} {xα xβ m b : ℝ}
    (T : CommonTangent phases α β xα xβ m b) :
    chemicalPotentialB (phases α) xα = m + b := by
  unfold chemicalPotentialB
  rw [T.slope_α.deriv, T.value_α]
  simp only [tangentLine]
  ring

/-- On a common tangent, the B chemical potential in β is the same value. -/
theorem common_tangent_muB_β {ι : Type*} {phases : ι → PhaseCurve}
    {α β : ι} {xα xβ m b : ℝ}
    (T : CommonTangent phases α β xα xβ m b) :
    chemicalPotentialB (phases β) xβ = m + b := by
  unfold chemicalPotentialB
  rw [T.slope_β.deriv, T.value_β]
  simp only [tangentLine]
  ring

/-- Equal tangent slopes and intercepts imply equality of both component
    chemical potentials in the coexisting phases. -/
theorem common_tangent_chemical_potentials {ι : Type*}
    {phases : ι → PhaseCurve} {α β : ι} {xα xβ m b : ℝ}
    (T : CommonTangent phases α β xα xβ m b) :
    chemicalPotentialA (phases α) xα = chemicalPotentialA (phases β) xβ ∧
    chemicalPotentialB (phases α) xα = chemicalPotentialB (phases β) xβ := by
  exact ⟨(common_tangent_muA_α T).trans (common_tangent_muA_β T).symm,
    (common_tangent_muB_α T).trans (common_tangent_muB_β T).symm⟩

/-- Closed-interval lever-rule bounds, including the pure-phase endpoints. -/
theorem betaFraction_mem_of_mem {xα x xβ : ℝ} (h : xα < xβ)
    (hx : x ∈ Set.Icc xα xβ) : betaFraction xα x xβ ∈ compositionDomain := by
  have hden : 0 < xβ - xα := sub_pos.mpr h
  have hnum : 0 ≤ x - xα := sub_nonneg.mpr hx.1
  have hle : x - xα ≤ xβ - xα := sub_le_sub_right hx.2 xα
  change 0 ≤ betaFraction xα x xβ ∧ betaFraction xα x xβ ≤ 1
  exact ⟨div_nonneg hnum hden.le, (div_le_one hden).2 hle⟩

/-- The β phase fraction is strictly between zero and one in the interior. -/
theorem betaFraction_pos {xα x xβ : ℝ} (hxα : xα < x) (hxβ : x < xβ) :
    0 < betaFraction xα x xβ := by
  exact div_pos (sub_pos.mpr hxα) (sub_pos.mpr (lt_trans hxα hxβ))

/-- The β phase fraction is strictly below one in the interior. -/
theorem betaFraction_lt_one {xα x xβ : ℝ} (hxα : xα < x) (hxβ : x < xβ) :
    betaFraction xα x xβ < 1 := by
  apply (div_lt_one (sub_pos.mpr (lt_trans hxα hxβ))).2
  exact sub_lt_sub_right hxβ xα

/-- Composition balance gives exactly the lever-rule β fraction. -/
theorem lever_composition {xα x xβ : ℝ} (h : xα < xβ)
    (_hx : x ∈ Set.Icc xα xβ) :
    x = mixtureComposition xα xβ (betaFraction xα x xβ) := by
  have hden : xβ - xα ≠ 0 := ne_of_gt (sub_pos.mpr h)
  unfold betaFraction mixtureComposition
  field_simp [hden] ; ring

/-- The complementary α fraction is the other lever arm divided by the full
    contact-composition interval. -/
theorem lever_alphaFraction {xα x xβ : ℝ} (h : xα < xβ) :
    1 - betaFraction xα x xβ = (xβ - x) / (xβ - xα) := by
  have hden : xβ - xα ≠ 0 := ne_of_gt (sub_pos.mpr h)
  unfold betaFraction
  field_simp [hden] ; ring

/-- The named α fraction agrees with `1-lam` and the opposite lever arm. -/
theorem alphaFraction_eq {xα x xβ : ℝ} (h : xα < xβ) :
    alphaFraction xα x xβ = (xβ - x) / (xβ - xα) := by
  exact lever_alphaFraction h

/-- A mixture with the lever-rule fraction has the tangent-line energy when
    the two endpoint energies are the two common-tangent contact values. -/
theorem mixtureEnergy_eq_tangentLine {ι : Type*} {phases : ι → PhaseCurve}
    {α β : ι} {xα xβ m b lam x : ℝ}
    (T : CommonTangent phases α β xα xβ m b)
    (hx : x = mixtureComposition xα xβ lam) :
    mixtureEnergy (phases α).g (phases β).g xα xβ lam = tangentLine m b x := by
  rw [hx]
  unfold mixtureEnergy mixtureComposition
  rw [T.value_α, T.value_β]
  simp only [tangentLine]
  ring

/-- Throughout the closed interval between the contacts, the lower convex
    envelope is realized by the common tangent. The upper bound comes from the
    explicit lever-rule mixture; the lower bound comes from global support and
    maximality of the convex envelope. -/
theorem equilibrium_eq_tangentLine_on {ι : Type*} {phases : ι → PhaseCurve}
    {E : ℝ → ℝ} (hE : IsLowerConvexEnvelope phases E)
    {α β : ι} {xα xβ m b : ℝ}
    (T : CommonTangent phases α β xα xβ m b)
    (horder : xα < xβ) {x : ℝ} (hx : x ∈ Set.Icc xα xβ) :
    E x = tangentLine m b x := by
  have hlam := betaFraction_mem_of_mem horder hx
  let M : TwoPhaseMixture ι :=
    { α := α
      β := β
      xα := xα
      xβ := xβ
      fractionBeta := betaFraction xα x xβ
      xα_mem := T.xα_mem
      xβ_mem := T.xβ_mem
      fractionBeta_mem := hlam }
  have hcomp : M.overallComposition = x := by
    change mixtureComposition xα xβ (betaFraction xα x xβ) = x
    exact (lever_composition horder hx).symm
  have hupper : E x ≤ M.molarEnergy phases := by
    rw [← hcomp]
    exact envelope_le_twoPhaseMixture hE M
  have henergy : M.molarEnergy phases = tangentLine m b x := by
    change mixtureEnergy (phases α).g (phases β).g xα xβ
      (betaFraction xα x xβ) = tangentLine m b x
    exact mixtureEnergy_eq_tangentLine T (lever_composition horder hx)
  rw [henergy] at hupper
  have hxmem : x ∈ compositionDomain := by
    change 0 ≤ x ∧ x ≤ 1
    exact ⟨T.xα_mem.1.trans hx.1, hx.2.trans T.xβ_mem.2⟩
  have hline : ConvexOn ℝ compositionDomain (tangentLine m b) :=
    tangentLine_convexOn m b (convex_Icc 0 1)
  have hlower : tangentLine m b x ≤ E x :=
    hE.2.2 (tangentLine m b) hline (fun i y hy => T.support i y hy) x hxmem
  exact le_antisymm hupper hlower

/-- The equilibrium energy is convex on the complete coexistence interval,
    because it agrees there with an affine common tangent. -/
theorem equilibrium_convexOn_coexistence {ι : Type*} {phases : ι → PhaseCurve}
    {E : ℝ → ℝ} (hE : IsLowerConvexEnvelope phases E)
    {α β : ι} {xα xβ m b : ℝ}
    (T : CommonTangent phases α β xα xβ m b) (horder : xα < xβ) :
    ConvexOn ℝ (Set.Icc xα xβ) E := by
  refine ⟨convex_Icc xα xβ, ?_⟩
  intro x hx y hy u v hu hv huv
  have hxy : u • x + v • y ∈ Set.Icc xα xβ :=
    (convex_Icc xα xβ) hx hy hu hv huv
  rw [equilibrium_eq_tangentLine_on hE T horder hxy,
    equilibrium_eq_tangentLine_on hE T horder hx,
    equilibrium_eq_tangentLine_on hE T horder hy]
  exact (tangentLine_convexOn m b (convex_Icc xα xβ)).2 hx hy hu hv huv

end CONVEXPHASE
