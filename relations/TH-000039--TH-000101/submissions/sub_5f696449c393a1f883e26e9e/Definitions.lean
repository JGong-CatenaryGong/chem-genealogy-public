/-
  ChemLean relation task — bridge premises and symbol mappings.

  LEFT  endpoint: TH-000039 v3 (Stokes Shift, `sub_ac7fe162f522d9c79053609c`)
  RIGHT endpoint: TH-000101 v3 (Kramers–Kronig causal optical-response relations,
                  `sub_750224b48ef20fea4fc9a82f`)

  The two accepted interfaces share no primitive symbol: the left one is an
  algebraic two-surface energy model on a dimensionless nuclear coordinate
  `q : ℝ`; the right one is a complex-analytic model of a linear susceptibility
  `χ : ℂ → ℂ` on the frequency axis.  The only structural operation that both
  interfaces contain is a *constant offset of the "upper / real" component*:

  * left  — adding a constant `c` to the excited-state surface `S₁` (this is
            exactly a change of the zero–zero energy `e00`);
  * right — adding a constant `c` to the dispersion part `χ′`.

  This file records that candidate symbol mapping and the candidate bridge
  premise built on it.  The bridge premise is *not* assumed anywhere: it is
  stated as a `Prop` (`GaugeBridge`) and refuted in `Proofs.lean`.
-/
import ChemLean.Kernel.Units
import Mathlib.Analysis.Analytic.Constructions
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-! ### Candidate symbol mapping -/

/-- Candidate symbol mapping (left → right): the left interface's excited-state
    surface `S₁` is read as the right interface's dispersion part `χ′`.  Both are
    real-valued functions of one real axis (nuclear coordinate vs. angular
    frequency); the map is the identity on the function, so nothing quantitative
    is transported by it. -/
def upperToDispersion (S1 : ℝ → ℝ) : ℝ → ℝ := S1

/-- Candidate symbol mapping (right → left): the right interface's dispersion
    part `χ′` is read as a real function on the shared axis. -/
def dispersionToUpper (χ : KKR.Susceptibility) : ℝ → ℝ := χ.chi_re

/-! ### Shared candidate operation: constant offset of the upper / real component -/

/-- Left-side offset: add a constant `c` to the excited-state surface.  On the
    declared model this is exactly the substitution `e00 ↦ e00 + c`. -/
def upperOffset (S1 : ℝ → ℝ) (c : ℝ) : ℝ → ℝ := fun q => S1 q + c

/-- Right-side offset: add a real constant `c` to the dispersion part `χ′` (and,
    for coherence of the complex function, to `χ` itself), leaving the
    absorption part `χ″` untouched. -/
def dispersionOffset (χ : KKR.Susceptibility) (c : ℝ) : KKR.Susceptibility where
  chi := fun z => χ.chi z + (c : ℂ)
  chi_re := fun ω => χ.chi_re ω + c
  chi_im := χ.chi_im
  chi_ofReal := by
    intro ω
    rw [χ.chi_ofReal ω]
    push_cast
    ring

/-- The identically zero susceptibility: no absorption and no dispersion.  It is
    the concrete witness used to show that the right interface's hypothesis
    class is inhabited. -/
def zeroSusceptibility : KKR.Susceptibility where
  chi := fun _ => 0
  chi_re := fun _ => 0
  chi_im := fun _ => 0
  chi_ofReal := by
    intro ω
    simp

/-! ### Candidate bridge premise and its refutation target -/

/-- **Candidate bridge premise** (`GaugeBridge`): a constant offset of the
    "upper / real" component is unobservable in *both* frameworks — invariant
    for the Stokes shift and invariant for the Kramers–Kronig relations.  If it
    held, the two interfaces could be aligned by a gauge/offset identification.
    It is refuted by `ChemRelation.notGaugeBridge`. -/
def GaugeBridge : Prop :=
  (∀ (S0 S1 : ℝ → ℝ) (c qAbs qEm : ℝ),
      StokesShift.genericShift S0 (upperOffset S1 c) qAbs qEm
        = StokesShift.genericShift S0 S1 qAbs qEm)
  ∧ (∀ (χ : KKR.Susceptibility) (c : ℝ),
      KKR.BareKramersKronig χ → KKR.BareKramersKronig (dispersionOffset χ c))

/-- **Distinguishability witness schema**: there is a non-zero constant offset
    and a susceptibility satisfying the Kramers–Kronig relations such that the
    offset destroys the Kramers–Kronig content, while the same offset leaves the
    Stokes-shift content untouched.  This is the formal content of the
    distinguishability verdict. -/
def GaugeDistinguishable : Prop :=
  ∃ (c : ℝ) (χ : KKR.Susceptibility),
    c ≠ 0 ∧ KKR.BareKramersKronig χ
      ∧ ¬ KKR.BareKramersKronig (dispersionOffset χ c)
      ∧ (∀ e00 : ℝ, StokesShift.stokesShift 1 e00 = StokesShift.stokesShift 1 0)

/-- **Joint inhabitation** of the two interfaces: some left model and some right
    model satisfy both interfaces at once.  This certifies that the candidate
    space is non-empty and that the two assumption sets are jointly consistent
    (they are orthogonal, not contradictory). -/
def JointlyConsistent : Prop :=
  ∃ (lam e00 : ℝ) (χ : KKR.Susceptibility),
    0 < lam ∧ StokesShift.stokesShift lam e00 = 2 * lam
      ∧ KKR.CausalAnalyticData χ ∧ KKR.BareKramersKronig χ

end ChemRelation
