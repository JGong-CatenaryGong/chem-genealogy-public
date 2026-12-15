/-
Relation statements for the FCPOIS ↔ KKR study.

All statements are relative to the candidate space and the explicit bridge
premise `ChemRelation.SymmetricLorentzKKR` recorded in `report.json`.

* **S1 `poisson_probability`** — the left theory's intensities are a probability
  law on the vibrational quantum number (normalization, nonnegativity, `≤ 1`).
* **S2 `poisson_moments`** — the *spectral-moment dictionary*: total strength
  `1`, first moment (band centroid) `Ωg + ωS`, second central moment (band
  width squared) `ω²S`.  These are exactly the moments that a Kramers–Kronig
  dispersion encodes at high frequency; the left theory computes them from the
  Huang–Rhys factor alone.
* **S3 `poissonBand_conjugate`** — the Poisson band is conjugate symmetric, i.e. a
  real time-domain response.
* **S4 `poissonBand_sectors`** — via the right theory's own lemma
  `KKR.even_odd_of_conjugateSymmetry`, its dispersion is even and its absorption
  odd.
* **S5 `dispersion_unique`** — KKR rigidity: any KKR-consistent susceptibility
  with the band's absorption has the band's dispersion.
* **S6 `band_collapse`** — at zero displacement (`S = 0`) the Poisson band is
  exactly one symmetric Lorentz line, and this single line satisfies the bare
  Kramers–Kronig relations under `SymmetricLorentzKKR`.
* **S7 `partial_strength`** — the finite-band (`N`-line) total strength increases
  to one.
* **S8 `sector_weights`** — the right theory's sector weights `2/π` and `-2ω/π`.
* **S9 `witness_*`** — concrete non-vacuity witnesses at `S = 2, Ωg = 1, ω = 1`.

本文件给出关系研究的逐条陈述与证明，全部相对于 `report.json` 中的候选空间与
显式桥前提 `ChemRelation.SymmetricLorentzKKR`。
-/
import Definitions

open Filter MeasureTheory intervalIntegral Complex
open scoped BigOperators

namespace ChemRelation

noncomputable section

/-! ### S1: the Poisson intensities form a probability law -/

/-- The Franck–Condon intensities are normalized, nonnegative and bounded by one
whenever the Huang–Rhys factor is nonnegative. -/
theorem poisson_probability (S : ℝ) (hS : 0 ≤ S) :
    (∑' v : ℕ, FCPOIS.fcIntensity S v = 1) ∧
      (∀ v : ℕ, 0 ≤ FCPOIS.fcIntensity S v ∧ FCPOIS.fcIntensity S v ≤ 1) :=
  ⟨FCPOIS.fcIntensity_tsum_sum S,
    fun v => FCPOIS.fcIntensity_mem_unitInterval S hS v⟩

/-! ### S2: the spectral-moment dictionary -/

/-- First moment of the Poisson band: the band centroid equals the electronic
origin plus `ω` times the Huang–Rhys factor. -/
theorem hasSum_centroid (S Ωg ω : ℝ) :
    HasSum (fun v : ℕ => lineFreq Ωg ω v * FCPOIS.fcIntensity S v) (Ωg + ω * S) := by
  have h1 : HasSum (fun v : ℕ => Ωg * FCPOIS.fcIntensity S v) (Ωg * 1) :=
    HasSum.mul_left Ωg (FCPOIS.hasSum_fcIntensity S)
  have h2 : HasSum (fun v : ℕ => ω * ((v : ℝ) * FCPOIS.fcIntensity S v)) (ω * S) :=
    HasSum.mul_left ω (FCPOIS.hasSum_fcIntensity_mean S)
  have h := h1.add h2
  rw [mul_one] at h
  have hfun : (fun v : ℕ =>
        Ωg * FCPOIS.fcIntensity S v + ω * ((v : ℝ) * FCPOIS.fcIntensity S v))
      = (fun v : ℕ => lineFreq Ωg ω v * FCPOIS.fcIntensity S v) := by
    funext v
    unfold lineFreq
    ring
  simpa only [hfun] using h

/-- Second central moment of the Poisson band: the squared band width equals
`ω²` times the Huang–Rhys factor. -/
theorem hasSum_secondCentral (S Ωg ω : ℝ) :
    HasSum (fun v : ℕ => (lineFreq Ωg ω v - (Ωg + ω * S)) ^ 2 * FCPOIS.fcIntensity S v)
      (ω ^ 2 * S) := by
  have h : HasSum
      (fun v : ℕ => ω ^ 2 * (((v : ℝ) - S) ^ 2 * FCPOIS.fcIntensity S v)) (ω ^ 2 * S) :=
    HasSum.mul_left (ω ^ 2) (FCPOIS.hasSum_fcIntensity_variance S)
  have hfun : (fun v : ℕ => ω ^ 2 * (((v : ℝ) - S) ^ 2 * FCPOIS.fcIntensity S v))
      = (fun v : ℕ => (lineFreq Ωg ω v - (Ωg + ω * S)) ^ 2 * FCPOIS.fcIntensity S v) := by
    funext v
    unfold lineFreq
    ring
  simpa only [hfun] using h

theorem tsum_centroid (S Ωg ω : ℝ) :
    ∑' v : ℕ, lineFreq Ωg ω v * FCPOIS.fcIntensity S v = Ωg + ω * S :=
  (hasSum_centroid S Ωg ω).tsum_eq

theorem tsum_secondCentral (S Ωg ω : ℝ) :
    ∑' v : ℕ, (lineFreq Ωg ω v - (Ωg + ω * S)) ^ 2 * FCPOIS.fcIntensity S v = ω ^ 2 * S :=
  (hasSum_secondCentral S Ωg ω).tsum_eq

/-- **The spectral-moment dictionary.**  Total strength one, centroid `Ωg + ωS`,
squared width `ω²S`. -/
theorem poisson_moments (S Ωg ω : ℝ) :
    (∑' v : ℕ, FCPOIS.fcIntensity S v = 1) ∧
      (∑' v : ℕ, lineFreq Ωg ω v * FCPOIS.fcIntensity S v = Ωg + ω * S) ∧
      (∑' v : ℕ, (lineFreq Ωg ω v - (Ωg + ω * S)) ^ 2 * FCPOIS.fcIntensity S v = ω ^ 2 * S) :=
  ⟨FCPOIS.fcIntensity_tsum_sum S, tsum_centroid S Ωg ω, tsum_secondCentral S Ωg ω⟩

/-! ### S3–S4: the Poisson band is a conjugate-symmetric sector response -/

theorem star_of_re_im (A B : ℝ) :
    KKR.star ((A : ℂ) + Complex.I * (B : ℂ)) = (A : ℂ) - (B : ℂ) * Complex.I := by
  unfold KKR.star
  have h1 : ((A : ℂ) + Complex.I * (B : ℂ)).re = A := by simp
  have h2 : ((A : ℂ) + Complex.I * (B : ℂ)).im = B := by simp
  rw [h1, h2]

/-- The Poisson band is conjugate symmetric: `χ(-ω) = χ*(ω)` on the real axis. -/
theorem poissonBand_conjugate (S : ℝ) (N : ℕ) (Ωg ω γ : ℝ) :
    KKR.ConjugateSymmetry (poissonBand S N Ωg ω γ) := by
  intro x
  have hA : bandRe (FCPOIS.fcIntensity S) N Ωg ω γ (-x)
      = bandRe (FCPOIS.fcIntensity S) N Ωg ω γ x :=
    bandRe_neg (FCPOIS.fcIntensity S) N Ωg ω γ x
  have hB : bandIm (FCPOIS.fcIntensity S) N Ωg ω γ (-x)
      = -bandIm (FCPOIS.fcIntensity S) N Ωg ω γ x :=
    bandIm_neg (FCPOIS.fcIntensity S) N Ωg ω γ x
  show (bandRe (FCPOIS.fcIntensity S) N Ωg ω γ (-x) : ℂ)
      + Complex.I * (bandIm (FCPOIS.fcIntensity S) N Ωg ω γ (-x) : ℂ)
      = KKR.star ((bandRe (FCPOIS.fcIntensity S) N Ωg ω γ x : ℂ)
        + Complex.I * (bandIm (FCPOIS.fcIntensity S) N Ωg ω γ x : ℂ))
  rw [hA, hB, star_of_re_im]
  push_cast
  ring

/-- **Sectors.**  By the right theory's lemma `KKR.even_odd_of_conjugateSymmetry`,
the Poisson band has even dispersion and odd absorption. -/
theorem poissonBand_sectors (S : ℝ) (N : ℕ) (Ωg ω γ : ℝ) :
    KKR.EvenDispersion (poissonBand S N Ωg ω γ) ∧
      KKR.OddAbsorption (poissonBand S N Ωg ω γ) :=
  KKR.even_odd_of_conjugateSymmetry _ (poissonBand_conjugate S N Ωg ω γ)

/-- **S4b.**  The Poisson band itself satisfies the right theory's odd-absorption
condition (needed to apply the rigidity theorem to it). -/
theorem poissonBand_odd (S : ℝ) (N : ℕ) (Ωg ω γ : ℝ) :
    KKR.OddAbsorption (poissonBand S N Ωg ω γ) :=
  (poissonBand_sectors S N Ωg ω γ).2

/-! ### S5: KKR rigidity on the vibronic band -/

/-- **KKR rigidity.**  Fix the bridge premise that the band is KKR-admissible.
Then every KKR-consistent susceptibility with the same absorption part has the
band's dispersion part.  (Right theory: `KKR.dispersion_determined_by_absorption`.) -/
theorem dispersion_unique (a : ℕ → ℝ) (N : ℕ) (Ωg ω γ : ℝ)
    (hbare : KKR.BareKramersKronig (band a N Ωg ω γ))
    (χ : KKR.Susceptibility) (hodd : KKR.OddAbsorption χ) (hχ : KKR.BareKramersKronig χ)
    (habs : ∀ x : ℝ, χ.chi_im x = bandIm a N Ωg ω γ x) :
    ∀ x : ℝ, χ.chi_re x = bandRe a N Ωg ω γ x := by
  have hcχ : KKR.CardEvenRelation χ :=
    ((KKR.bareKramersKronig_iff_card_relations χ).mp hχ).1
  have hcb : KKR.CardEvenRelation (band a N Ωg ω γ) :=
    ((KKR.bareKramersKronig_iff_card_relations (band a N Ωg ω γ)).mp hbare).1
  exact KKR.dispersion_determined_by_absorption χ (band a N Ωg ω γ) hodd
    (bandOddAbsorption a N Ωg ω γ) hχ hbare habs hcχ hcb

/-- **S6: zero-displacement collapse.**  At `S = 0` the Poisson band is exactly the
single symmetric Lorentz line at `Ωg`, and — under the bridge premise — that line
satisfies the bare Kramers–Kronig relations. -/
theorem band_collapse (N : ℕ) (Ωg ω γ : ℝ) (hγ : 0 < γ) (h : SymmetricLorentzKKR) :
    (bandRe (FCPOIS.fcIntensity 0) N Ωg ω γ = symAbs Ωg γ) ∧
      (bandIm (FCPOIS.fcIntensity 0) N Ωg ω γ = symDisp Ωg γ) ∧
      KKR.BareKramersKronig (poissonBand 0 N Ωg ω γ) := by
  refine ⟨bandRe_zero N Ωg ω γ, bandIm_zero N Ωg ω γ, ?_⟩
  obtain ⟨hE, hO⟩ := h Ωg γ hγ
  constructor
  · intro x
    obtain ⟨v, hv, hval⟩ := hE x
    exact ⟨v, by simpa only [poissonBand, band, bandIm_zero] using hv,
      by simpa only [poissonBand, band, bandRe_zero] using hval⟩
  · intro x
    obtain ⟨w, hw, hval⟩ := hO x
    exact ⟨w, by simpa only [poissonBand, band, bandRe_zero] using hw,
      by simpa only [poissonBand, band, bandIm_zero] using hval⟩

/-! ### S7: finite-band strength increases to one -/

theorem partial_strength_tendsto (S : ℝ) :
    Tendsto (fun N : ℕ => ∑ v ∈ Finset.range N, FCPOIS.fcIntensity S v) atTop (nhds 1) :=
  (FCPOIS.hasSum_fcIntensity S).tendsto_sum_nat

theorem partial_strength_le_one (S : ℝ) (hS : 0 ≤ S) (N : ℕ) :
    ∑ v ∈ Finset.range N, FCPOIS.fcIntensity S v ≤ 1 := by
  have hsum : Summable (FCPOIS.fcIntensity S) := (FCPOIS.hasSum_fcIntensity S).summable
  have hnn : ∀ i, 0 ≤ FCPOIS.fcIntensity S i := fun i => FCPOIS.fcIntensity_nonneg S hS i
  have hle := hsum.sum_le_tsum (Finset.range N) (fun i _ => hnn i)
  rwa [FCPOIS.fcIntensity_tsum_sum] at hle

/-! ### S8: the sector weights of the right theory -/

/-- A trivial susceptibility, used only to instantiate the right theory's
`KKR.relation_weights`. -/
def zeroSusceptibility : KKR.Susceptibility where
  chi := fun _ => 0
  chi_re := fun _ => 0
  chi_im := fun _ => 0
  chi_ofReal := by intro x; simp

theorem sector_weights :
    (2 / (Real.pi : ℂ)) ≠ 0 ∧
      (∀ ω : ℝ, (-(2 * (ω : ℂ) / (Real.pi : ℂ))) = -(2 * (ω : ℂ)) / (Real.pi : ℂ)) :=
  KKR.relation_weights zeroSusceptibility

/-! ### S9: concrete non-vacuity witnesses -/

/-- The `v = 0` line at `Ωg = ω = γ = 1` has absorption weight `1/5`, so the band
absorption is not identically zero there. -/
theorem symDisp_one : symDisp 1 1 1 = 1 / 5 := by
  unfold symDisp lineDisp dispersive
  norm_num

theorem witness_absorb : (poissonBand 2 0 1 1 1).chi_im 1 = Real.exp (-2) / 5 := by
  have hsum : (poissonBand 2 0 1 1 1).chi_im 1
      = FCPOIS.fcIntensity 2 0 * symDisp (lineFreq 1 1 0) 1 1 := by
    show bandIm (FCPOIS.fcIntensity 2) 0 1 1 1 1 = _
    unfold bandIm
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [hsum]
  have hf : lineFreq 1 1 0 = 1 := by simp [lineFreq]
  rw [hf, symDisp_one]
  simp [FCPOIS.fcIntensity]
  ring

/-- The witness is not the zero response. -/
theorem witness_nonzero : (poissonBand 2 0 1 1 1).chi_im 1 ≠ 0 := by
  rw [witness_absorb]
  have h : (0 : ℝ) < Real.exp (-2) / 5 := by positivity
  exact ne_of_gt h

/-- Concrete moment values at `S = 2, Ωg = 1, ω = 1`: centroid `3`, squared width
`ω²S = 2`, total strength `1`. -/
theorem witness_moments :
    (∑' v : ℕ, lineFreq 1 1 v * FCPOIS.fcIntensity 2 v = 3) ∧
      (∑' v : ℕ, (lineFreq 1 1 v - 3) ^ 2 * FCPOIS.fcIntensity 2 v = 2) := by
  constructor
  · have h := tsum_centroid 2 1 1
    rw [show (1 + 1 * 2 : ℝ) = 3 by norm_num] at h
    exact h
  · have h := tsum_secondCentral 2 1 1
    rw [show (1 + 1 * 2 : ℝ) = 3 by norm_num] at h
    simpa using h

end

end ChemRelation