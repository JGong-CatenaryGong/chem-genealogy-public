/-
  ChemLean relation task — proofs.

  Main declaration: `ChemRelation.Result`.

  Every proof below is closed: no `sorry`, no `admit`, no project-specific
  axiom, no `native_decide`, no `unsafe`.  The only non-derived inputs are the
  two accepted interfaces (`Proofs/LeftInterface.lean`,
  `Proofs/RightInterface.lean`), whose declarations are copied verbatim.
-/
import Statements

open Filter

namespace ChemRelation

/-! ### Left endpoint: the offset operation is an invariance -/

/-- (L) Restatement of `StokesShift.genericShift_offset_invariant` through the
    bridge symbol `upperOffset`. -/
theorem leftOffsetInvariance : LeftOffsetInvariance := by
  intro S0 S1 c qAbs qEm
  show StokesShift.genericShift S0 (fun q => S1 q + c) qAbs qEm
      = StokesShift.genericShift S0 S1 qAbs qEm
  exact StokesShift.genericShift_offset_invariant S0 S1 c qAbs qEm

/-- (L′) The left endpoint's quantitative content, quoted from the interface. -/
theorem stokesShiftTwoLambda : StokesShiftTwoLambda :=
  StokesShift.stokes_shift_eq_two_lambda

/-- Concrete left witness: at `λ = 1` the shift is `2` for `e00 = 0` and stays
    `2` at `e00 = 5`, while the absorption energy moves from `1` to `6`.  The
    offset is therefore invisible to the shift and visible to the absolute
    energies, exactly as the left card states. -/
theorem leftWitness :
    StokesShift.stokesShift 1 0 = 2 ∧ StokesShift.stokesShift 1 5 = 2
      ∧ StokesShift.absorptionEnergy 1 0 = 1
      ∧ StokesShift.absorptionEnergy 1 5 = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [StokesShift.stokes_shift_eq_two_lambda]; norm_num
  · rw [StokesShift.stokes_shift_eq_two_lambda]; norm_num
  · rw [StokesShift.absorptionEnergy_eq]; norm_num
  · rw [StokesShift.absorptionEnergy_eq]; norm_num

/-! ### Right endpoint: the offset operation is forbidden -/

/-- The identically zero susceptibility satisfies the bare Kramers–Kronig
    relations: both principal values exist and vanish, and the `2/π` and
    `-2ω/π` weights act on zero. -/
theorem zero_bareKK : KKR.BareKramersKronig zeroSusceptibility := by
  constructor
  · intro ω
    refine ⟨0, ?_, ?_⟩
    · have hzero : KKR.evenTruncation zeroSusceptibility.chi_im ω = fun _ => (0 : ℂ) := by
        funext R
        simp [KKR.evenTruncation, KKR.evenIntegrand, zeroSusceptibility]
      show Tendsto (KKR.evenTruncation zeroSusceptibility.chi_im ω) Filter.atTop (nhds 0)
      rw [hzero]
      exact tendsto_const_nhds
    · simp [zeroSusceptibility]
  · intro ω
    refine ⟨0, ?_, ?_⟩
    · have hzero : KKR.oddTruncation zeroSusceptibility.chi_re ω = fun _ => (0 : ℂ) := by
        funext R
        simp [KKR.oddTruncation, KKR.oddIntegrand, zeroSusceptibility]
      show Tendsto (KKR.oddTruncation zeroSusceptibility.chi_re ω) Filter.atTop (nhds 0)
      rw [hzero]
      exact tendsto_const_nhds
    · simp [zeroSusceptibility]

/-- (R) Offset rigidity of the right endpoint.  The even Kramers–Kronig relation
    determines `χ′(ω)` as `(2/π)` times the principal value of `Ωχ″(Ω)/(Ω²−ω²)`;
    since that principal value depends on `χ″` only, adding a constant `c` to
    `χ′` preserves the relation exactly when `c = 0`.  Analyticity, boundedness
    and decay are *not* used: the rigidity is a property of the integral form
    itself. -/
theorem rightOffsetRigidity : RightOffsetRigidity := by
  intro χ c h
  constructor
  · intro hc
    obtain ⟨v, hv, he⟩ := h.1 0
    obtain ⟨v', hv', he'⟩ := hc.1 0
    have hsame : KKR.evenTruncation (dispersionOffset χ c).chi_im 0
        = KKR.evenTruncation χ.chi_im 0 := by
      simp [dispersionOffset]
    have hvT : Tendsto (KKR.evenTruncation χ.chi_im 0) Filter.atTop (nhds v) := by
      simpa [KKR.PVEven] using hv
    have hv'T : Tendsto (KKR.evenTruncation χ.chi_im 0) Filter.atTop (nhds v') := by
      have h' : KKR.PVEven (dispersionOffset χ c).chi_im 0 v' := hv'
      simp only [KKR.PVEven] at h'
      rwa [hsame] at h'
    have hvv : v' = v := tendsto_nhds_unique hv'T hvT
    have hc0 : (χ.chi_re 0 + c : ℂ) = (χ.chi_re 0 : ℂ) := by
      calc (χ.chi_re 0 + c : ℂ) = ((dispersionOffset χ c).chi_re 0 : ℂ) := by
            simp [dispersionOffset]
        _ = (2 / (Real.pi : ℂ)) * v' := he'
        _ = (2 / (Real.pi : ℂ)) * v := by rw [hvv]
        _ = (χ.chi_re 0 : ℂ) := he.symm
    have hreal : χ.chi_re 0 + c = χ.chi_re 0 := by
      exact_mod_cast hc0
    linarith
  · intro hc
    subst hc
    simpa [KKR.BareKramersKronig, dispersionOffset] using h

/-- Compatibility boundary at `c = 0`. -/
theorem zeroOffsetBoundary : ZeroOffsetBoundary := by
  intro χ h
  exact (rightOffsetRigidity χ 0 h).2 rfl

/-- The explicit exclusion point. -/
theorem exclusionPoint : ExclusionPoint := by
  refine ⟨zero_bareKK, ?_, ?_⟩
  · intro hbad
    have h0 : (1 : ℝ) = 0 :=
      (rightOffsetRigidity zeroSusceptibility 1 zero_bareKK).1 hbad
    norm_num at h0
  · intro e00
    exact StokesShift.stokes_shift_independent_of_e00 1 e00 0

/-- The two frameworks are distinguishable by the constant-offset operation. -/
theorem gaugeDistinguishable : GaugeDistinguishable := by
  refine ⟨1, zeroSusceptibility, by norm_num, zero_bareKK, ?_, ?_⟩
  · intro hbad
    have h0 : (1 : ℝ) = 0 :=
      (rightOffsetRigidity zeroSusceptibility 1 zero_bareKK).1 hbad
    norm_num at h0
  · intro e00
    exact StokesShift.stokes_shift_independent_of_e00 1 e00 0

/-- The candidate bridge premise is false. -/
theorem notGaugeBridge : ¬ GaugeBridge := by
  intro hb
  have hbad : KKR.BareKramersKronig (dispersionOffset zeroSusceptibility 1) :=
    hb.2 zeroSusceptibility 1 zero_bareKK
  have h0 : (1 : ℝ) = 0 :=
    (rightOffsetRigidity zeroSusceptibility 1 zero_bareKK).1 hbad
  norm_num at h0

/-! ### Joint consistency of the two interfaces -/

/-- `λ = 1`, `e00 = 0`, `χ = 0` satisfy both interfaces simultaneously. -/
theorem jointlyConsistent : JointlyConsistent := by
  refine ⟨1, 0, zeroSusceptibility, by norm_num, ?_, ?_, zero_bareKK⟩
  · exact StokesShift.stokes_shift_eq_two_lambda 1 0
  · refine ⟨?_, ?_, ?_⟩
    · intro z _
      exact analyticAt_const
    · exact ⟨0, by intro z _; simp [zeroSusceptibility]⟩
    · exact tendsto_const_nhds

/-! ### Main declaration -/

/-- **Primary declaration.**  Conjunction of the left invariance, the left
    quantitative law, the right rigidity, the zero-offset boundary, the
    exclusion point, distinguishability and joint consistency. -/
theorem Result : ResultStatement :=
  ⟨leftOffsetInvariance, stokesShiftTwoLambda, rightOffsetRigidity,
    zeroOffsetBoundary, exclusionPoint, gaugeDistinguishable, jointlyConsistent⟩

end ChemRelation
