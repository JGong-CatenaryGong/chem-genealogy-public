/-
  Theory TH-000013 — Weighted Histogram Analysis Method (WHAM)
  (加权直方图分析方法)

  Statements module: the card-level normalization identity and its
  immediate gauge corollaries.

  Theory Card (statement_en): For a finite grid, a finite list of biased
  windows, an exponential law `ExpLaw` satisfying positivity and
  `exp x = 1 ↔ x = 0`, `β ≠ 0`, and a normalized WHAM solution `S` with
  offsets `C`, multiplying the probability density by `exp (-β C)` leaves
  total mass one if and only if `C = 0`.  Thus normalization determines the
  additive gauge of the WHAM free energies but not their absolute zero.

  The primary declaration is `gauge_rescaled_normalized_iff`.  The other
  results record the exact mass rescaling, the additive composition of
  gauge shifts, and the fact that a gauge-shifted bias-only solution exists
  for every `C` (so the additive zero is not fixed).
-/
import Proofs

set_option maxHeartbeats 800000

noncomputable section

namespace WHAM

/-- The gauge transformation rescales the total mass of a normalized WHAM
  solution by exactly `exp (-β C)`. -/
theorem gauge_rescaled_mass (E : ExpLaw) (β C : ℝ) (grid : List ℝ)
    (ws : List Window) (S : WhamSolution E β grid ws) :
    gridIntegral grid (rescaledPmf E β C S.pmf) = E.exp (-(β * C)) :=
  gaugeSolution_normalization E β C grid ws S

/-- Normalization fixes the additive gauge: for a normalized WHAM solution
  and `β ≠ 0`, the density rescaled by `exp (-β C)` has unit total mass if
  and only if `C = 0`.

  This is the card's normalization identity.  It shows that the
  normalization condition fixes the additive constant of the window free
  energies but not their absolute zero. -/
theorem gauge_rescaled_normalized_iff (E : ExpLaw) (β C : ℝ)
    (hβ : β ≠ 0) (grid : List ℝ) (ws : List Window)
    (S : WhamSolution E β grid ws) :
    gridIntegral grid (rescaledPmf E β C S.pmf) = 1 ↔ C = 0 :=
  gaugeSolution_normalized_iff E β C hβ grid ws S

/-- Additive gauge shifts of the window offsets compose additively. -/
theorem gauge_offset_add (f : Nat → ℝ) (C D : ℝ) :
    gaugeShift (gaugeShift f C) D = gaugeShift f (C + D) :=
  gaugeShift_add f C D

/-- The bias-only denominator scales by `exp (β C)` under the gauge shift
  `f ↦ f + C`. -/
theorem gauge_denominator_scales (E : ExpLaw) (β C : ℝ) (f : Nat → ℝ)
    (ws : List Window) (x : ℝ) :
    denominator E β (gaugeShift f C) ws x =
      E.exp (β * C) * denominator E β f ws x :=
  denominator_gauge E β C f ws x

/-- Every additive gauge shift of a bias-only WHAM solution is again a
  bias-only WHAM solution, with density rescaled by `exp (-β C)` and
  offsets shifted by `C`.  Hence the additive zero of the window free
  energies is not fixed by the self-consistent equations alone. -/
theorem gauge_shift_preserves_wham_equations (E : ExpLaw) (β C : ℝ)
    (grid : List ℝ) (ws : List Window) (S : BiasOnlySolution E β grid ws) :
    ∃ S' : BiasOnlySolution E β grid ws,
      S'.pmf = rescaledPmf E β C S.pmf ∧ S'.f = gaugeShift S.f C :=
  ⟨gaugeSolution E β C grid ws S, rfl, rfl⟩

end WHAM
