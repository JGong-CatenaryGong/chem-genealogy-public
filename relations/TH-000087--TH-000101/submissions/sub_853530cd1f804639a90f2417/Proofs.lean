/-
Assembled relation result for the FCPOIS ↔ KKR study.

`ChemRelation.Result` bundles every proved statement of the study.  Each field is
relative to the candidate space `CS` of `report.json` and to the explicit bridge
premise `ChemRelation.SymmetricLorentzKKR` where indicated.

本文件组装关系研究的主声明 `ChemRelation.Result`，逐字段引用 `Statements.lean`
中的具体定理；桥前提 `SymmetricLorentzKKR` 只在 `collapse` 字段中作为显式假设
出现，其余字段不依赖它。
-/
import Definitions
import Statements

open Filter MeasureTheory intervalIntegral Complex
open scoped BigOperators

namespace ChemRelation

noncomputable section

/-- The full relation content of this study.

Left theory TH-000087 supplies the Franck–Condon weights `P_v = e^{-S}S^v/v!`
and its sum/mean/variance theorems; right theory TH-000101 supplies the
Kramers–Kronig admissibility class, the even/odd sector algebra and the rigidity
of dispersion with respect to absorption.  The fields below record exactly what
is proved when the two are composed into the vibronic band `poissonBand`. -/
structure Claim : Prop where
  /-- **S1.**  The Franck–Condon intensities are a probability law. -/
  probability : ∀ S : ℝ, 0 ≤ S →
    (∑' v : ℕ, FCPOIS.fcIntensity S v = 1) ∧
      (∀ v : ℕ, 0 ≤ FCPOIS.fcIntensity S v ∧ FCPOIS.fcIntensity S v ≤ 1)
  /-- **S2.**  Spectral-moment dictionary: total strength, centroid, width. -/
  moments : ∀ S Ωg ω : ℝ,
    (∑' v : ℕ, FCPOIS.fcIntensity S v = 1) ∧
      (∑' v : ℕ, lineFreq Ωg ω v * FCPOIS.fcIntensity S v = Ωg + ω * S) ∧
      (∑' v : ℕ, (lineFreq Ωg ω v - (Ωg + ω * S)) ^ 2 * FCPOIS.fcIntensity S v = ω ^ 2 * S)
  /-- **S3.**  The Poisson band is conjugate symmetric (a real response). -/
  conjugate : ∀ (S : ℝ) (N : ℕ) (Ωg ω γ : ℝ), KKR.ConjugateSymmetry (poissonBand S N Ωg ω γ)
  /-- **S4.**  Its dispersion is even and its absorption odd. -/
  sectors : ∀ (S : ℝ) (N : ℕ) (Ωg ω γ : ℝ),
    KKR.EvenDispersion (poissonBand S N Ωg ω γ) ∧
      KKR.OddAbsorption (poissonBand S N Ωg ω γ)
  /-- **S5.**  KKR rigidity: any KKR-consistent susceptibility with the band's
  absorption has the band's dispersion. -/
  rigidity : ∀ (a : ℕ → ℝ) (N : ℕ) (Ωg ω γ : ℝ),
    KKR.BareKramersKronig (band a N Ωg ω γ) → ∀ χ : KKR.Susceptibility,
      KKR.OddAbsorption χ → KKR.BareKramersKronig χ →
      (∀ x : ℝ, χ.chi_im x = bandIm a N Ωg ω γ x) →
      ∀ x : ℝ, χ.chi_re x = bandRe a N Ωg ω γ x
  /-- **S6.**  Zero-displacement collapse and its KKR admissibility. -/
  collapse : ∀ (N : ℕ) (Ωg ω γ : ℝ), 0 < γ → SymmetricLorentzKKR →
    (bandRe (FCPOIS.fcIntensity 0) N Ωg ω γ = symAbs Ωg γ) ∧
      (bandIm (FCPOIS.fcIntensity 0) N Ωg ω γ = symDisp Ωg γ) ∧
      KKR.BareKramersKronig (poissonBand 0 N Ωg ω γ)
  /-- **S7.**  Finite-band total strength increases to one, and never exceeds it. -/
  strength : ∀ S : ℝ, 0 ≤ S →
    Tendsto (fun N : ℕ => ∑ v ∈ Finset.range N, FCPOIS.fcIntensity S v) atTop (nhds 1) ∧
      ∀ N : ℕ, ∑ v ∈ Finset.range N, FCPOIS.fcIntensity S v ≤ 1
  /-- **S8.**  The sector weights `2/π` and `-2ω/π` of the right theory. -/
  sectorWeights : (2 / (Real.pi : ℂ)) ≠ 0 ∧
    (∀ ω : ℝ, (-(2 * (ω : ℂ) / (Real.pi : ℂ))) = -(2 * (ω : ℂ)) / (Real.pi : ℂ))
  /-- **S9.**  Concrete non-vacuity witnesses at `S = 2`, `Ωg = ω = γ = 1`. -/
  witness : (poissonBand 2 0 1 1 1).chi_im 1 = Real.exp (-2) / 5 ∧
    (poissonBand 2 0 1 1 1).chi_im 1 ≠ 0 ∧
    (∑' v : ℕ, lineFreq 1 1 v * FCPOIS.fcIntensity 2 v = 3) ∧
    (∑' v : ℕ, (lineFreq 1 1 v - 3) ^ 2 * FCPOIS.fcIntensity 2 v = 2)

/-- **Main declaration `ChemRelation.Result`.** -/
theorem Result : Claim where
  probability := fun S hS => poisson_probability S hS
  moments := fun S Ωg ω => poisson_moments S Ωg ω
  conjugate := fun S N Ωg ω γ => poissonBand_conjugate S N Ωg ω γ
  sectors := fun S N Ωg ω γ => poissonBand_sectors S N Ωg ω γ
  rigidity := fun a N Ωg ω γ hbare χ hodd hχ habs =>
    dispersion_unique a N Ωg ω γ hbare χ hodd hχ habs
  collapse := fun N Ωg ω γ hγ h => band_collapse N Ωg ω γ hγ h
  strength := fun S hS =>
    ⟨partial_strength_tendsto S, fun N => partial_strength_le_one S hS N⟩
  sectorWeights := sector_weights
  witness := ⟨witness_absorb, witness_nonzero, witness_moments.1, witness_moments.2⟩

end

end ChemRelation