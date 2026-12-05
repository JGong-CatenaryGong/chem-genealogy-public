/-
  ChemRelation — proofs of the supporting lemmas for the relation between
  TH-000101 (`KKR`) and TH-000103 (`SHG`).

  Every proof below is complete: no proof placeholder, no custom foundational
  declaration and no compiler-trusting evaluation is used; only the standard Lean
  axioms occur.
-/
import Definitions

set_option maxHeartbeats 0

noncomputable section

namespace ChemRelation

open Filter MeasureTheory intervalIntegral Complex

/-! ### 1. The band truncations vanish in the lossless regime -/

/-- In the lossless regime (bridge B1) the even-part integrand `Ω χ''(Ω)/(Ω² - ω²)`
is identically zero, so every finite-band truncation of the even-part principal value
is zero. -/
theorem evenTruncation_eq_zero_of_lossless (χ : KKR.Susceptibility) (h : losslessRegime χ)
    (ω R : ℝ) : KKR.evenTruncation χ.chi_im ω R = 0 := by
  unfold KKR.evenTruncation
  have hfun : (fun Ω : ℝ => KKR.evenIntegrand χ.chi_im ω Ω) = fun _ : ℝ => (0 : ℂ) := by
    funext Ω
    simp [KKR.evenIntegrand, h Ω]
  rw [hfun]
  exact intervalIntegral.integral_zero

/-- If the dispersion part vanishes, the odd-part integrand `χ'(Ω)/(Ω² - ω²)` is
identically zero, so every finite-band truncation of the odd-part principal value is
zero. -/
theorem oddTruncation_eq_zero_of_dispersionless (χ : KKR.Susceptibility)
    (h : ∀ ω : ℝ, χ.chi_re ω = 0) (ω R : ℝ) : KKR.oddTruncation χ.chi_re ω R = 0 := by
  unfold KKR.oddTruncation
  have hfun : (fun Ω : ℝ => KKR.oddIntegrand χ.chi_re ω Ω) = fun _ : ℝ => (0 : ℂ) := by
    funext Ω
    simp [KKR.oddIntegrand, h Ω]
  rw [hfun]
  exact intervalIntegral.integral_zero

/-- The half-line principal value of the even part exists and equals `0` in the
lossless regime, under the left card's own truncation convention `KKR.PVEven`. -/
theorem PVEven_zero_of_lossless (χ : KKR.Susceptibility) (h : losslessRegime χ) (ω : ℝ) :
    KKR.PVEven χ.chi_im ω 0 := by
  unfold KKR.PVEven
  have hfun : KKR.evenTruncation χ.chi_im ω = fun _ : ℝ => (0 : ℂ) := by
    funext R
    exact evenTruncation_eq_zero_of_lossless χ h ω R
  rw [hfun]
  exact tendsto_const_nhds

/-- The half-line principal value of the odd part exists and equals `0` when the
dispersion part vanishes, under the left card's own truncation convention
`KKR.PVOdd`. -/
theorem PVOdd_zero_of_dispersionless (χ : KKR.Susceptibility)
    (h : ∀ ω : ℝ, χ.chi_re ω = 0) (ω : ℝ) : KKR.PVOdd χ.chi_re ω 0 := by
  unfold KKR.PVOdd
  have hfun : KKR.oddTruncation χ.chi_re ω = fun _ : ℝ => (0 : ℂ) := by
    funext R
    exact oddTruncation_eq_zero_of_dispersionless χ h ω R
  rw [hfun]
  exact tendsto_const_nhds

/-! ### 2. Lossless + Kramers–Kronig forces the trivial response -/

/-- **No absorption ⇒ no dispersion.**  If the absorption part vanishes on the whole
real frequency axis (bridge B1) and the susceptibility satisfies the left card's bare
Kramers–Kronig relations, then the dispersion part vanishes at every real frequency.

The proof uses the left card's own declarations only: the even-part relation
`KKR.BareKramersKronig`, the principal-value convention `KKR.PVEven`, the truncation
`KKR.evenTruncation` and uniqueness of limits in `ℂ`. -/
theorem chi_re_eq_zero_of_lossless_bareKK (χ : KKR.Susceptibility) (h : losslessRegime χ)
    (hb : KKR.BareKramersKronig χ) (ω : ℝ) : χ.chi_re ω = 0 := by
  obtain ⟨v, hv, he⟩ := hb.1 ω
  have hv0 : KKR.PVEven χ.chi_im ω 0 := PVEven_zero_of_lossless χ h ω
  have hveq : v = 0 := tendsto_nhds_unique hv hv0
  rw [hveq] at he
  have hc : (χ.chi_re ω : ℂ) = 0 := by
    rw [he]
    simp
  exact_mod_cast hc

/-- The absorption part of a lossless susceptibility is odd, as the left card requires
for its odd sector. -/
theorem oddAbsorption_of_lossless (χ : KKR.Susceptibility) (h : losslessRegime χ) :
    KKR.OddAbsorption χ := by
  intro ω
  simp [h ω, h (-ω)]

/-- In the joint regime the dispersion part is even, as the left card requires for its
even sector.  (Losslessness alone does not give this; the Kramers–Kronig relations are
what force the dispersion part to vanish, and hence to be even.) -/
theorem evenDispersion_of_lossless_bareKK (χ : KKR.Susceptibility) (h : losslessRegime χ)
    (hb : KKR.BareKramersKronig χ) : KKR.EvenDispersion χ := by
  intro ω
  rw [chi_re_eq_zero_of_lossless_bareKK χ h hb (-ω), chi_re_eq_zero_of_lossless_bareKK χ h hb ω]

/-- In the joint regime the whole susceptibility vanishes on the real frequency axis,
through the left card's decomposition field `KKR.Susceptibility.chi_ofReal`. -/
theorem chi_eq_zero_of_lossless_bareKK (χ : KKR.Susceptibility) (h : losslessRegime χ)
    (hb : KKR.BareKramersKronig χ) (ω : ℝ) : χ.chi (ω : ℂ) = 0 := by
  rw [χ.chi_ofReal ω, chi_re_eq_zero_of_lossless_bareKK χ h hb ω, h ω]
  simp

/-! ### 3. The converse: a vanishing response satisfies the Kramers–Kronig relations -/

theorem chi_re_eq_zero_of_chi_eq_zero (χ : KKR.Susceptibility)
    (hz : ∀ ω : ℝ, χ.chi (ω : ℂ) = 0) (ω : ℝ) : χ.chi_re ω = 0 := by
  have h := χ.chi_ofReal ω
  rw [hz ω] at h
  have hr := congrArg Complex.re h
  simp at hr
  linarith

theorem chi_im_eq_zero_of_chi_eq_zero (χ : KKR.Susceptibility)
    (hz : ∀ ω : ℝ, χ.chi (ω : ℂ) = 0) (ω : ℝ) : χ.chi_im ω = 0 := by
  have h := χ.chi_ofReal ω
  rw [hz ω] at h
  have hi := congrArg Complex.im h
  simp at hi
  linarith

/-- A susceptibility that vanishes on the real frequency axis satisfies the left card's
bare Kramers–Kronig relations: both principal values exist and are `0`. -/
theorem bareKK_of_chi_eq_zero (χ : KKR.Susceptibility)
    (hz : ∀ ω : ℝ, χ.chi (ω : ℂ) = 0) : KKR.BareKramersKronig χ := by
  have hre : ∀ ω : ℝ, χ.chi_re ω = 0 := chi_re_eq_zero_of_chi_eq_zero χ hz
  have him : ∀ ω : ℝ, χ.chi_im ω = 0 := chi_im_eq_zero_of_chi_eq_zero χ hz
  refine ⟨fun ω => ⟨0, PVEven_zero_of_lossless χ him ω, ?_⟩,
          fun ω => ⟨0, PVOdd_zero_of_dispersionless χ hre ω, ?_⟩⟩
  · rw [hre ω]
    simp
  · rw [him ω]
    simp

/-- **Exact characterisation of the joint regime.**  For a susceptibility in the right
card's lossless regime (bridge B1), the left card's bare Kramers–Kronig relations hold
**if and only if** the susceptibility vanishes on the whole real frequency axis. -/
theorem lossless_bareKK_iff_trivial (χ : KKR.Susceptibility) (h : losslessRegime χ) :
    KKR.BareKramersKronig χ ↔ ∀ ω : ℝ, χ.chi (ω : ℂ) = 0 :=
  ⟨chi_eq_zero_of_lossless_bareKK χ h, bareKK_of_chi_eq_zero χ⟩

/-! ### 4. The same collapse through the left card's primary theorem -/

/-- The trivial response is lossless (bridge B1 holds for it). -/
theorem zeroSusceptibility_lossless : losslessRegime zeroSusceptibility := fun _ => rfl

/-- The trivial response satisfies the left card's bare Kramers–Kronig relations. -/
theorem zeroSusceptibility_bareKK : KKR.BareKramersKronig zeroSusceptibility :=
  bareKK_of_chi_eq_zero zeroSusceptibility (fun _ => rfl)

theorem zeroSusceptibility_evenDispersion : KKR.EvenDispersion zeroSusceptibility :=
  fun _ => rfl

theorem zeroSusceptibility_oddAbsorption : KKR.OddAbsorption zeroSusceptibility :=
  fun _ => rfl

theorem zeroSusceptibility_conjugateSymmetry : KKR.ConjugateSymmetry zeroSusceptibility := by
  intro ω
  simp [zeroSusceptibility, KKR.star]

/-- The trivial response carries the left card's full upper-half-plane causal datum:
analytic, bounded and decaying. -/
theorem zeroSusceptibility_causalAnalyticData : KKR.CausalAnalyticData zeroSusceptibility where
  analytic_uhp := by
    intro z _
    exact analyticAt_const
  bounded := ⟨0, by
    intro z _
    simp [zeroSusceptibility]⟩
  decay := by
    show Filter.Tendsto (fun _ : ℂ => (0 : ℂ)) (Filter.comap Complex.re Filter.atTop) (nhds 0)
    exact tendsto_const_nhds

/-- The trivial response satisfies the left card's two Card relations. -/
theorem zeroSusceptibility_cardRelations :
    KKR.CardEvenRelation zeroSusceptibility ∧ KKR.CardOddRelation zeroSusceptibility :=
  (KKR.bareKramersKronig_iff_card_relations zeroSusceptibility).mp zeroSusceptibility_bareKK

/-- **The collapse read through the left card's primary theorem.**

`KKR.dispersion_determined_by_absorption` states that two susceptibilities with the same
absorption part and both satisfying the bare Kramers–Kronig relations have the same
dispersion part.  A lossless susceptibility has the same absorption part as the trivial
response, so its dispersion part equals that of the trivial response, i.e. `0`. -/
theorem chi_re_eq_zero_of_lossless_via_dispersion_uniqueness
    (χ : KKR.Susceptibility) (h : losslessRegime χ) (hb : KKR.BareKramersKronig χ) (ω : ℝ) :
    χ.chi_re ω = zeroSusceptibility.chi_re ω := by
  have hcard : KKR.CardEvenRelation χ ∧ KKR.CardOddRelation χ :=
    (KKR.bareKramersKronig_iff_card_relations χ).mp hb
  have habs : ∀ ω : ℝ, χ.chi_im ω = zeroSusceptibility.chi_im ω := by
    intro ω
    rw [h ω]
    rfl
  exact KKR.dispersion_determined_by_absorption χ zeroSusceptibility
    (oddAbsorption_of_lossless χ h) zeroSusceptibility_oddAbsorption hb zeroSusceptibility_bareKK
    habs hcard.1 zeroSusceptibility_cardRelations.1 ω

/-! ### 5. Exclusion points -/

/-- **Exclusion point.**  No susceptibility in the joint regime can have a nonzero
dispersion part: a lossless causal medium with nonzero dispersion does not exist inside
the left card's model class. -/
theorem no_lossless_bareKK_nonzero_dispersion :
    ¬ ∃ χ : KKR.Susceptibility, losslessRegime χ ∧ KKR.BareKramersKronig χ ∧ χ.chi_re 0 ≠ 0 := by
  rintro ⟨χ, h, hb, hne⟩
  exact hne (chi_re_eq_zero_of_lossless_bareKK χ h hb 0)

/-- **The naive lossless medium with a refractive index is refuted.**  The susceptibility
`constDispersionSusceptibility` (`χ' ≡ 1`, `χ'' ≡ 0`) is lossless in the sense of bridge B1
but does **not** satisfy the left card's bare Kramers–Kronig relations. -/
theorem not_bareKK_constDispersion : ¬ KKR.BareKramersKronig constDispersionSusceptibility := by
  intro hb
  have h := chi_re_eq_zero_of_lossless_bareKK constDispersionSusceptibility
    (fun _ => rfl) hb 0
  simp [constDispersionSusceptibility] at h

/-- The lossless hypothesis alone does **not** force triviality: it is the Kramers–Kronig
relations that do.  This shows the exclusion point above is not an artefact of the
definition of `losslessRegime`. -/
theorem lossless_does_not_imply_trivial :
    ∃ χ : KKR.Susceptibility, losslessRegime χ ∧ ¬ (∀ ω : ℝ, χ.chi (ω : ℂ) = 0) := by
  refine ⟨constDispersionSusceptibility, fun _ => rfl, ?_⟩
  intro hz
  have h := hz 0
  simp [constDispersionSusceptibility] at h

/-! ### 6. The right card's observable is even in the mismatch and in the length -/

/-- The right card's second-harmonic intensity is invariant under the sign flip of the
wave-vector mismatch `Δk ↦ -Δk`: the sign of the mismatch is not observable in `I₂`. -/
theorem shgIntensity_even_mismatch (eta I1 L dk : ℝ) :
    SHG.shgIntensity eta I1 L (-dk) = SHG.shgIntensity eta I1 L dk := by
  unfold SHG.shgIntensity
  have h : -dk * L / 2 = -(dk * L / 2) := by ring
  rw [h, Real.sinc_neg]

/-- The right card's second-harmonic intensity is invariant under `L ↦ -L`. -/
theorem shgIntensity_even_length (eta I1 L dk : ℝ) :
    SHG.shgIntensity eta I1 (-L) dk = SHG.shgIntensity eta I1 L dk := by
  unfold SHG.shgIntensity
  have h : dk * -L / 2 = -(dk * L / 2) := by ring
  rw [h, Real.sinc_neg, neg_sq]

end ChemRelation
