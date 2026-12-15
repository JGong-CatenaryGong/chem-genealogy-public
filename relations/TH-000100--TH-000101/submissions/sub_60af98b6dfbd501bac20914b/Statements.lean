/-
  Public statements for the relation between TH-000100 (Strickler–Berg
  integrated absorption–emission relation) and TH-000101 (Kramers–Kronig
  causal optical-response relations).

  The main declaration `ChemRelation.Result` is a conditional composition:
  given two right-hand susceptibilities with the same absorption part, both
  satisfying the bare Kramers–Kronig relations and the even dispersion relation,
  and given explicit bridge instances `OpticalBridge` at the same reference
  frequency identifying `n² = 1 + χ'(ω₀)`, the right-hand theorem
  `KKR.dispersion_determined_by_absorption` forces their dispersion parts (and
  hence their squared refractive indices) to agree, so the left-hand
  `SB.bandRate` evaluates to the same value on the same band data.

  Concrete witnesses use the zero susceptibility, the bridge instances
  `zeroBridge` (`n = 1`) and `negBridge` (`n = -1`), and the one-line band at
  `20000 cm⁻¹` with exact rate `23040`.  The boundary theorem
  `boundary_rate_distinguishes_n` records that without bridge B1 the
  Strickler–Berg index can be doubled to multiply the rate by four at fixed
  absorption data.
-/
import Proofs

namespace ChemRelation

/-- **Main relation declaration.**  Conditional composition of right-hand
Kramers–Kronig dispersion determinacy with the left-hand Strickler–Berg band
radiative-rate formula under the explicit optical bridge B1
(`ChemRelation.OpticalBridge`).

  Given two susceptibilities `χ₁`, `χ₂` with the same absorption part
  `χ''`, satisfying `OddAbsorption`, `BareKramersKronig` and
  `CardEvenRelation`, and bridge instances `b₁`, `b₂` at a common reference
  frequency `ω₀` with `n² = 1 + χ'(ω₀)`, the theorem proves:
  * their dispersion parts agree at every real frequency;
  * their squared bridge refractive indices agree;
  * the corresponding Strickler–Berg band rates agree for identical band
    data `nu, F, eps` and parameters `kappa, gl, gu`.

  This is not a model equivalence or result equivalence: the bridge B1 is an
  explicit, non-derived optical hypothesis, and without it the two interfaces
  have no shared dispersion–refraction identification (see
  `boundary_rate_distinguishes_n`). -/
theorem Result {N : ℕ} {χ₁ χ₂ : KKR.Susceptibility}
    {kappa gl gu : ℝ} {nu F eps : Fin N → ℝ}
    (hodd₁ : KKR.OddAbsorption χ₁) (hodd₂ : KKR.OddAbsorption χ₂)
    (hbare₁ : KKR.BareKramersKronig χ₁) (hbare₂ : KKR.BareKramersKronig χ₂)
    (habs : ∀ ω : ℝ, χ₁.chi_im ω = χ₂.chi_im ω)
    (hce₁ : KKR.CardEvenRelation χ₁) (hce₂ : KKR.CardEvenRelation χ₂)
    (b₁ : OpticalBridge χ₁) (b₂ : OpticalBridge χ₂)
    (hω : b₁.omega0 = b₂.omega0) :
    (∀ ω : ℝ, χ₁.chi_re ω = χ₂.chi_re ω) ∧
    b₁.n ^ 2 = b₂.n ^ 2 ∧
    mappedBandRate b₁ kappa gl gu nu F eps =
      mappedBandRate b₂ kappa gl gu nu F eps := by
  have hre := KKR.dispersion_determined_by_absorption χ₁ χ₂
    hodd₁ hodd₂ hbare₁ hbare₂ habs hce₁ hce₂
  refine ⟨hre, ?_, ?_⟩
  · rw [b₁.n_sq_eq, b₂.n_sq_eq, hω, hre b₂.omega0]
  · exact mappedBandRate_eq hodd₁ hodd₂ hbare₁ hbare₂ habs hce₁ hce₂ b₁ b₂ hω

/-- Concrete application of the main theorem to the zero-susceptibility bridge. -/
theorem witness_Result :
    (∀ ω : ℝ, zeroChi.chi_re ω = zeroChi.chi_re ω) ∧
    zeroBridge.n ^ 2 = zeroBridge.n ^ 2 ∧
    mappedBandRate zeroBridge SB.kappaSB 1 1 witnessNu witnessF witnessEps =
      mappedBandRate zeroBridge SB.kappaSB 1 1 witnessNu witnessF witnessEps :=
  Result zeroChi_oddAbsorption zeroChi_oddAbsorption
    zeroChi_bareKramersKronig zeroChi_bareKramersKronig
    (fun _ => rfl) zeroChi_cardEven zeroChi_cardEven
    zeroBridge zeroBridge rfl

/-- Concrete witness with explicit rate value on the zero-susceptibility bridge. -/
theorem witness_concrete :
    mappedBandRate zeroBridge SB.kappaSB 1 1 witnessNu witnessF witnessEps = 23040 ∧
    mappedBandRate negBridge SB.kappaSB 1 1 witnessNu witnessF witnessEps = 23040 ∧
    mappedBandRate zeroBridge SB.kappaSB 1 1 witnessNu witnessF witnessEps =
      mappedBandRate negBridge SB.kappaSB 1 1 witnessNu witnessF witnessEps :=
  ⟨witness_zeroBridge_rate, witness_negBridge_rate, witness_two_bridges⟩

/-- **Exclusion boundary.**  Without bridge B1's identification `n² = 1 + χ'`,
  the left-hand rate is not determined by the absorption data alone: doubling
  the refractive index multiplies the concrete rate by four, so the rate at
  `n = 2` differs from the rate at `n = 1` while the band data are identical. -/
theorem boundary_rate_distinguishes_n_statement :
    SB.bandRate SB.kappaSB 2 1 1 witnessNu witnessF witnessEps ≠
      SB.bandRate SB.kappaSB 1 1 1 witnessNu witnessF witnessEps :=
  boundary_rate_distinguishes_n

end ChemRelation
