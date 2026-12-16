import Statements
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Order.Field

set_option linter.unusedVariables false

/-!
# ChemRelation — proofs
-/

namespace ChemRelation

open Filter
open scoped BigOperators Topology

/-! ## Elementary expansions of the Morse transition gaps -/

theorem morseNu_zero (hbar omega De : ℝ) :
    morseNu hbar omega De 0 = hbar * omega * (1 - 2 * MORSE.anharmonicity hbar omega De) := by
  unfold morseNu MORSE.spacing MORSE.anharmonicity
  push_cast
  ring

theorem morseNu_one (hbar omega De : ℝ) :
    morseNu hbar omega De 1 = hbar * omega * (1 - 4 * MORSE.anharmonicity hbar omega De) := by
  unfold morseNu MORSE.spacing MORSE.anharmonicity
  push_cast
  ring

theorem morseBand_pos (hbar omega De : ℝ) (hh : 0 < hbar) (hw : 0 < omega) (hDe : 0 < De)
    (hx : MORSE.anharmonicity hbar omega De < 1 / 4) :
    SB.BandWavenumbers (morseBand hbar omega De) := by
  intro i
  have hprod : 0 < hbar * omega := mul_pos hh hw
  fin_cases i
  · show 0 < morseBand hbar omega De 0
    rw [show morseBand hbar omega De 0 = morseNu hbar omega De 0 from rfl, morseNu_zero]
    have : 0 < 1 - 2 * MORSE.anharmonicity hbar omega De := by linarith
    exact mul_pos hprod this
  · show 0 < morseBand hbar omega De 1
    rw [show morseBand hbar omega De 1 = morseNu hbar omega De 1 from rfl, morseNu_one]
    have : 0 < 1 - 4 * MORSE.anharmonicity hbar omega De := by linarith
    exact mul_pos hprod this

/-! ## The two-component inverse-cube spectral average -/

theorem morseBand_avg (hbar omega De : ℝ) :
    SB.avgInvCube (morseBand hbar omega De) flatW
      = (((morseNu hbar omega De 0) ^ 3)⁻¹ + ((morseNu hbar omega De 1) ^ 3)⁻¹) / 2 := by
  unfold SB.avgInvCube morseBand flatW
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

theorem harmonicBand_avg (hbar omega : ℝ) (ha : hbar * omega ≠ 0) :
    SB.avgInvCube (harmonicBand hbar omega) flatW = ((hbar * omega) ^ 3)⁻¹ := by
  unfold SB.avgInvCube harmonicBand flatW
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num

/-! ## Strict anharmonic shift of the spectral average -/

theorem morseBand_shift (hbar omega De : ℝ) (hh : 0 < hbar) (hw : 0 < omega) (hDe : 0 < De)
    (hxpos : 0 < MORSE.anharmonicity hbar omega De)
    (hxlt : MORSE.anharmonicity hbar omega De < 1 / 4) :
    ((hbar * omega) ^ 3)⁻¹ < SB.avgInvCube (morseBand hbar omega De) flatW := by
  set a : ℝ := hbar * omega with ha_def
  set x : ℝ := MORSE.anharmonicity hbar omega De with hx_def
  have ha : 0 < a := mul_pos hh hw
  have hν0 : morseNu hbar omega De 0 = a * (1 - 2 * x) := by
    rw [ha_def, hx_def]; exact morseNu_zero hbar omega De
  have hν1 : morseNu hbar omega De 1 = a * (1 - 4 * x) := by
    rw [ha_def, hx_def]; exact morseNu_one hbar omega De
  have hpos0 : 0 < morseNu hbar omega De 0 := by
    rw [hν0]
    have : 0 < 1 - 2 * x := by linarith
    exact mul_pos ha this
  have hpos1 : 0 < morseNu hbar omega De 1 := by
    rw [hν1]
    have : 0 < 1 - 4 * x := by linarith
    exact mul_pos ha this
  have hlt0 : morseNu hbar omega De 0 < a := by
    rw [hν0]; nlinarith
  have hlt1 : morseNu hbar omega De 1 < morseNu hbar omega De 0 := by
    rw [hν0, hν1]; nlinarith
  have hcube0 : (morseNu hbar omega De 0) ^ 3 < a ^ 3 := by
    exact pow_lt_pow_left₀ hlt0 (le_of_lt hpos0) (by norm_num : (3 : ℕ) ≠ 0)
  have hcube1 : (morseNu hbar omega De 1) ^ 3 < (morseNu hbar omega De 0) ^ 3 := by
    exact pow_lt_pow_left₀ hlt1 (le_of_lt hpos1) (by norm_num : (3 : ℕ) ≠ 0)
  have hinv0 : (a ^ 3)⁻¹ < ((morseNu hbar omega De 0) ^ 3)⁻¹ :=
    (inv_lt_inv₀ (pow_pos ha 3) (pow_pos hpos0 3)).mpr hcube0
  have hinv1 : ((morseNu hbar omega De 0) ^ 3)⁻¹ < ((morseNu hbar omega De 1) ^ 3)⁻¹ :=
    (inv_lt_inv₀ (pow_pos hpos0 3) (pow_pos hpos1 3)).mpr hcube1
  rw [morseBand_avg]
  linarith

theorem morseBand_harmonic_iff (hbar omega De : ℝ) (hh : 0 < hbar) (hw : 0 < omega)
    (hDe : 0 < De) (hx0 : 0 ≤ MORSE.anharmonicity hbar omega De)
    (hx1 : MORSE.anharmonicity hbar omega De < 1 / 4) :
    (SB.avgInvCube (morseBand hbar omega De) flatW = ((hbar * omega) ^ 3)⁻¹ ↔
      MORSE.anharmonicity hbar omega De = 0) := by
  constructor
  · intro heq
    by_contra hne
    have hxpos : 0 < MORSE.anharmonicity hbar omega De := lt_of_le_of_ne hx0 (Ne.symm hne)
    have hgt := morseBand_shift hbar omega De hh hw hDe hxpos hx1
    linarith
  · intro hx
    have hband : morseBand hbar omega De = harmonicBand hbar omega := by
      funext i
      fin_cases i
      · simp [morseBand, harmonicBand, morseNu_zero, hx]
      · simp [morseBand, harmonicBand, morseNu_one, hx]
    rw [hband]
    exact harmonicBand_avg hbar omega (ne_of_gt (mul_pos hh hw))

/-! ## The Strickler–Berg rate on the Morse band -/

theorem sbRate_shift (kappa n gl gu b hbar omega De : ℝ) (hκ : 0 < kappa) (hn : 0 < n)
    (hgl : 0 < gl) (hgu : 0 < gu) (hb : 0 < b) (hh : 0 < hbar) (hw : 0 < omega)
    (hDe : 0 < De) (hxpos : 0 < MORSE.anharmonicity hbar omega De)
    (hxlt : MORSE.anharmonicity hbar omega De < 1 / 4) :
    SB.sbRate kappa n gl gu (SB.avgInvCube (morseBand hbar omega De) flatW) b <
      SB.sbRate kappa n gl gu ((hbar * omega) ^ 3)⁻¹ b := by
  refine SB.sbRate_antitone_avgCubed hκ hn hgl hgu hb ?_ ?_
  · exact inv_pos.mpr (pow_pos (mul_pos hh hw) 3)
  · exact morseBand_shift hbar omega De hh hw hDe hxpos hxlt

/-! ## The harmonic limit `D_e → ∞` -/

theorem morseNu_tendsto (hbar omega : ℝ) (v : ℕ) :
    Tendsto (fun De : ℝ => morseNu hbar omega De v) atTop (𝓝 (hbar * omega)) := by
  have hfun : (fun De : ℝ => morseNu hbar omega De v)
      = fun De : ℝ => hbar * omega +
          (-(hbar * omega * (hbar * omega) * ((v : ℝ) + 1) / 2)) * De⁻¹ := by
    funext De
    unfold morseNu MORSE.spacing MORSE.anharmonicity
    ring_nf
  rw [hfun]
  have hinv : Tendsto (fun De : ℝ => De⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h := (tendsto_const_nhds (x := hbar * omega)).add
    (hinv.const_mul (-(hbar * omega * (hbar * omega) * ((v : ℝ) + 1) / 2)))
  simpa using h

theorem morseBand_limit (hbar omega : ℝ) (hh : 0 < hbar) (hw : 0 < omega) :
    Tendsto (fun De : ℝ => SB.avgInvCube (morseBand hbar omega De) flatW) atTop
      (𝓝 (((hbar * omega) ^ 3)⁻¹)) := by
  set a : ℝ := hbar * omega with ha_def
  have ha : 0 < a := mul_pos hh hw
  have hν : ∀ v : ℕ, Tendsto (fun De : ℝ => morseNu hbar omega De v) atTop (𝓝 a) := by
    intro v
    rw [ha_def]
    exact morseNu_tendsto hbar omega v
  have h3 : ∀ v : ℕ, Tendsto (fun De : ℝ => (morseNu hbar omega De v) ^ 3) atTop (𝓝 (a ^ 3)) :=
    fun v => (hν v).pow 3
  have hinv3 : ∀ v : ℕ,
      Tendsto (fun De : ℝ => ((morseNu hbar omega De v) ^ 3)⁻¹) atTop (𝓝 ((a ^ 3)⁻¹)) := by
    intro v
    exact (h3 v).inv₀ (ne_of_gt (pow_pos ha 3))
  have hsum := (hinv3 0).add (hinv3 1)
  have hdiv := hsum.div_const 2
  have hrew : (fun De : ℝ => SB.avgInvCube (morseBand hbar omega De) flatW)
      = fun De : ℝ => (((morseNu hbar omega De 0) ^ 3)⁻¹ + ((morseNu hbar omega De 1) ^ 3)⁻¹) / 2 := by
    funext De
    exact morseBand_avg hbar omega De
  rw [hrew]
  have hlim : ((a ^ 3)⁻¹ + (a ^ 3)⁻¹) / 2 = (a ^ 3)⁻¹ := by ring
  rw [hlim] at hdiv
  exact hdiv

/-! ## Reuse of the SB band identity -/

theorem bandIdentity (kappa n gl gu g hbar omega De : ℝ) (hh : 0 < hbar) (hw : 0 < omega)
    (hDe : 0 < De) (hx : MORSE.anharmonicity hbar omega De < 1 / 4) :
    SB.bandRate kappa n gl gu (morseBand hbar omega De)
        (SB.constMomentShape (morseBand hbar omega De)) (fun _ => g)
      = ∑ i, SB.lineRate kappa n gl gu g (morseBand hbar omega De i) :=
  SB.bandRate_eq_sum_lineRates_constFun (N := 2) (by norm_num) (morseBand hbar omega De)
    (morseBand_pos hbar omega De hh hw hDe hx) kappa n gl gu g

/-! ## Composite result -/

theorem Result : ResultStatement := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hbar omega De hh hw hDe hx
    exact morseBand_pos hbar omega De hh hw hDe hx
  · intro hbar omega De
    exact morseBand_avg hbar omega De
  · intro hbar omega ha
    exact harmonicBand_avg hbar omega ha
  · intro hbar omega De hh hw hDe hxpos hx
    exact morseBand_shift hbar omega De hh hw hDe hxpos hx
  · intro hbar omega De hh hw hDe hx0 hx1
    exact morseBand_harmonic_iff hbar omega De hh hw hDe hx0 hx1
  · intro kappa n gl gu b hbar omega De hκ hn hgl hgu hb hh hw hDe hxpos hx
    exact sbRate_shift kappa n gl gu b hbar omega De hκ hn hgl hgu hb hh hw hDe hxpos hx
  · intro hbar omega hh hw
    exact morseBand_limit hbar omega hh hw
  · intro kappa n gl gu g hbar omega De hh hw hDe hx
    exact bandIdentity kappa n gl gu g hbar omega De hh hw hDe hx

/-! ## Concrete witness -/

def witnessStatement : Prop :=
  MORSE.spacing 1 2 10 0 = 2 * (1 - 2 * (1 * 2 / (4 * 10))) ∧
  MORSE.spacing 1 2 10 1 = 2 * (1 - 2 * (1 * 2 / (4 * 10)) * 2) ∧
  SB.avgInvCube (harmonicBand 1 2) flatW = (8 : ℝ)⁻¹ ∧
  ((1 * 2 : ℝ) ^ 3)⁻¹ < SB.avgInvCube (morseBand 1 2 10) flatW

theorem witness : witnessStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold MORSE.spacing MORSE.anharmonicity
    norm_num
  · unfold MORSE.spacing MORSE.anharmonicity
    norm_num
  · have := harmonicBand_avg 1 2 (by norm_num : (1 : ℝ) * 2 ≠ 0)
    norm_num at this ⊢
    exact this
  · have := morseBand_shift 1 2 10 (by norm_num) (by norm_num) (by norm_num)
      (by unfold MORSE.anharmonicity; norm_num) (by unfold MORSE.anharmonicity; norm_num)
    norm_num at this ⊢
    exact this

end ChemRelation
