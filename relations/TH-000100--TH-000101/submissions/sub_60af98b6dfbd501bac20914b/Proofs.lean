/-
  Proofs for the conditional composition between TH-000100 (Strickler–Berg)
  and TH-000101 (Kramers–Kronig).

  The key step applies the right-hand theorem
  `KKR.dispersion_determined_by_absorption` to show that two susceptibilities
  with the same absorption part `χ''` and valid Kramers–Kronig relations have
  the same dispersion part `χ'`.  Bridge B1 then identifies their squared
  refractive indices `n² = 1 + χ'(ω₀)`, and the left-hand `SB.bandRate`
  formula therefore gives the same radiative rate.
-/
import Definitions

namespace ChemRelation

/-- Right-hand Kramers–Kronig dispersion determinacy transported to the
squared refractive index under bridge B1. -/
theorem bridge_n_sq_eq {χ₁ χ₂ : KKR.Susceptibility}
    (hodd₁ : KKR.OddAbsorption χ₁) (hodd₂ : KKR.OddAbsorption χ₂)
    (hbare₁ : KKR.BareKramersKronig χ₁) (hbare₂ : KKR.BareKramersKronig χ₂)
    (habs : ∀ ω : ℝ, χ₁.chi_im ω = χ₂.chi_im ω)
    (hce₁ : KKR.CardEvenRelation χ₁) (hce₂ : KKR.CardEvenRelation χ₂)
    (b₁ : OpticalBridge χ₁) (b₂ : OpticalBridge χ₂)
    (hω : b₁.omega0 = b₂.omega0) :
    b₁.n ^ 2 = b₂.n ^ 2 := by
  have hre := KKR.dispersion_determined_by_absorption χ₁ χ₂
    hodd₁ hodd₂ hbare₁ hbare₂ habs hce₁ hce₂
  rw [b₁.n_sq_eq, b₂.n_sq_eq, hω, hre b₂.omega0]

/-- **Main conditional-composition lemma.**  Two Kramers–Kronig susceptibilities
with the same absorption part `χ''`, together with bridge instances at the same
reference frequency, give the same Strickler–Berg band radiative rate for the
same band data, even if the two dispersion parts are not assumed equal in
advance. -/
theorem mappedBandRate_eq {N : ℕ} {χ₁ χ₂ : KKR.Susceptibility}
    {kappa gl gu : ℝ} {nu F eps : Fin N → ℝ}
    (hodd₁ : KKR.OddAbsorption χ₁) (hodd₂ : KKR.OddAbsorption χ₂)
    (hbare₁ : KKR.BareKramersKronig χ₁) (hbare₂ : KKR.BareKramersKronig χ₂)
    (habs : ∀ ω : ℝ, χ₁.chi_im ω = χ₂.chi_im ω)
    (hce₁ : KKR.CardEvenRelation χ₁) (hce₂ : KKR.CardEvenRelation χ₂)
    (b₁ : OpticalBridge χ₁) (b₂ : OpticalBridge χ₂)
    (hω : b₁.omega0 = b₂.omega0) :
    mappedBandRate b₁ kappa gl gu nu F eps =
      mappedBandRate b₂ kappa gl gu nu F eps := by
  have hsq := bridge_n_sq_eq hodd₁ hodd₂ hbare₁ hbare₂ habs hce₁ hce₂ b₁ b₂ hω
  unfold mappedBandRate SB.bandRate SB.sbRate
  rw [hsq]

/-- On a constant-transition-moment band, the bridged Strickler–Berg rate
equals the sum of the component single-line rates (using the accepted left
theorem `SB.bandRate_eq_sum_lineRates_constFun`). -/
theorem mappedBandRate_constMoment_eq_sum {N : ℕ} (hN : 0 < N)
    {χ : KKR.Susceptibility} (b : OpticalBridge χ)
    (nu : Fin N → ℝ) (hnu : ∀ i, 0 < nu i) (kappa gl gu g : ℝ) :
    mappedBandRate b kappa gl gu nu (SB.constMomentShape nu) (fun _ => g) =
      ∑ i, SB.lineRate kappa b.n gl gu g (nu i) := by
  unfold mappedBandRate
  exact SB.bandRate_eq_sum_lineRates_constFun hN nu hnu kappa b.n gl gu g

/-! ## Concrete nonempty witness: zero susceptibility and a one-line band -/

/-- Concrete zero susceptibility `χ = 0`. -/
noncomputable def zeroChi : KKR.Susceptibility where
  chi := fun _ => 0
  chi_re := fun _ => 0
  chi_im := fun _ => 0
  chi_ofReal := by
    intro ω
    simp

theorem zeroChi_oddAbsorption : KKR.OddAbsorption zeroChi := by
  intro ω
  simp [zeroChi]

theorem zeroChi_evenTruncation (ω R : ℝ) :
    KKR.evenTruncation zeroChi.chi_im ω R = 0 := by
  simp [KKR.evenTruncation, KKR.evenIntegrand, zeroChi]

theorem zeroChi_oddTruncation (ω R : ℝ) :
    KKR.oddTruncation zeroChi.chi_re ω R = 0 := by
  simp [KKR.oddTruncation, KKR.oddIntegrand, zeroChi]

theorem zeroChi_pvEven (ω : ℝ) : KKR.PVEven zeroChi.chi_im ω 0 := by
  unfold KKR.PVEven
  have h : KKR.evenTruncation zeroChi.chi_im ω = fun _ => (0 : ℂ) := by
    funext R
    exact zeroChi_evenTruncation ω R
  rw [h]
  exact tendsto_const_nhds

theorem zeroChi_pvOdd (ω : ℝ) : KKR.PVOdd zeroChi.chi_re ω 0 := by
  unfold KKR.PVOdd
  have h : KKR.oddTruncation zeroChi.chi_re ω = fun _ => (0 : ℂ) := by
    funext R
    exact zeroChi_oddTruncation ω R
  rw [h]
  exact tendsto_const_nhds

theorem zeroChi_bareKramersKronig : KKR.BareKramersKronig zeroChi := by
  constructor
  · intro ω
    refine ⟨0, zeroChi_pvEven ω, ?_⟩
    simp [zeroChi]
  · intro ω
    refine ⟨0, zeroChi_pvOdd ω, ?_⟩
    simp [zeroChi]

theorem zeroChi_cardEven : KKR.CardEvenRelation zeroChi :=
  ((KKR.bareKramersKronig_iff_card_relations zeroChi).mp
    zeroChi_bareKramersKronig).1

theorem zeroChi_cardOdd : KKR.CardOddRelation zeroChi :=
  ((KKR.bareKramersKronig_iff_card_relations zeroChi).mp
    zeroChi_bareKramersKronig).2

/-- Bridge witness at the zero susceptibility: `ω₀ = 1`, `n = 1`, so
`1² = 1 + χ'(1) = 1 + 0`. -/
noncomputable def zeroBridge : OpticalBridge zeroChi where
  omega0 := 1
  omega0_pos := by norm_num
  n := 1
  n_sq_eq := by
    simp [zeroChi]

/-- Bridge witness with `n = -1` on the same zero susceptibility; it has the
same squared refractive index `1` and hence the same mapped rate. -/
noncomputable def negBridge : OpticalBridge zeroChi where
  omega0 := 1
  omega0_pos := by norm_num
  n := -1
  n_sq_eq := by
    simp [zeroChi]

/-- Concrete one-component band at `ν̃ = 20000 cm⁻¹` with unit shape weight and
unit band-integral contribution. -/
def witnessNu : Fin 1 → ℝ := fun _ => 20000

def witnessF : Fin 1 → ℝ := fun _ => 1

def witnessEps : Fin 1 → ℝ := fun _ => 1

/-- Exact value of the concrete one-line Strickler–Berg rate:
`κ · 1² · (20000⁻³)⁻¹ · 1 · 1 = (288/10¹¹) · 20000³ = 23040`. -/
theorem witness_sbRate_value :
    SB.bandRate SB.kappaSB 1 1 1 witnessNu witnessF witnessEps = 23040 := by
  unfold SB.bandRate SB.sbRate SB.avgInvCube SB.integratedAbsorption
  simp [SB.kappaSB, witnessNu, witnessF, witnessEps]
  norm_num

theorem witness_zeroBridge_rate :
    mappedBandRate zeroBridge SB.kappaSB 1 1 witnessNu witnessF witnessEps = 23040 := by
  unfold mappedBandRate zeroBridge
  exact witness_sbRate_value

/-- The negative-index bridge instance gives the same concrete rate. -/
theorem witness_negBridge_rate :
    mappedBandRate negBridge SB.kappaSB 1 1 witnessNu witnessF witnessEps = 23040 := by
  unfold mappedBandRate negBridge
  have hsq : (-1 : ℝ) ^ 2 = (1 : ℝ) ^ 2 := by norm_num
  rw [show SB.bandRate SB.kappaSB (-1) 1 1 witnessNu witnessF witnessEps =
      SB.bandRate SB.kappaSB 1 1 1 witnessNu witnessF witnessEps by
    unfold SB.bandRate SB.sbRate
    rw [hsq]]
  exact witness_sbRate_value

/-- Concrete distinct-bridge instance: `n = 1` and `n = -1` have the same
square and therefore yield the same mapped rate. -/
theorem witness_two_bridges :
    mappedBandRate zeroBridge SB.kappaSB 1 1 witnessNu witnessF witnessEps =
      mappedBandRate negBridge SB.kappaSB 1 1 witnessNu witnessF witnessEps := by
  rw [witness_zeroBridge_rate, witness_negBridge_rate]

/-! ## Exclusion / distinguishability boundary when bridge B1 fails -/

/-- Without bridge B1, the Strickler–Berg refractive index is an independent
scalar: doubling `n` multiplies the band rate by four while the absorption band
data are unchanged. -/
theorem boundary_doubling_n :
    SB.bandRate SB.kappaSB 2 1 1 witnessNu witnessF witnessEps =
      4 * SB.bandRate SB.kappaSB 1 1 1 witnessNu witnessF witnessEps := by
  unfold SB.bandRate
  simpa using (SB.sbRate_two_mul_n (kappa := SB.kappaSB) (n := 1)
    (gl := 1) (gu := 1)
    (avgCubed := SB.avgInvCube witnessNu witnessF)
    (integratedAbs := SB.integratedAbsorption witnessEps))

/-- The concrete rates at `n = 1` and `n = 2` differ, so without the bridge
constraint `n² = 1 + χ'` the radiative rate is not determined by the absorption
part alone. -/
theorem boundary_rate_distinguishes_n :
    SB.bandRate SB.kappaSB 2 1 1 witnessNu witnessF witnessEps ≠
      SB.bandRate SB.kappaSB 1 1 1 witnessNu witnessF witnessEps := by
  rw [boundary_doubling_n, witness_sbRate_value]
  norm_num

end ChemRelation
