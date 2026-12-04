/-
  Relation statements: the primary conditional-composition declaration and
  the boundary/exclusion points that delimit it.

  The relation is only asserted inside the declared two-state bridge and
  the BIND positivity/equilibrium assumptions.  The boundary lemmas show
  why the nonzero-temperature and positive-`K_d` hypotheses are retained
  rather than silently dropped.
-/
import Proofs

set_option maxHeartbeats 800000

noncomputable section

namespace ChemRelation

open WHAM BIND

/-- Conditional composition: every BIND equilibrium occupancy satisfying
  the one-site, conservation, mass-action, positivity, and nonzero-`β`
  hypotheses is realized as the bound-state mass of a normalized two-state
  WHAM solution.  On that solution the WHAM normalization theorem fixes the
  additive Boltzmann gauge at `C = 0`.

  The theorem does not claim that WHAM estimates `K_d`, that the full
  finite-grid WHAM model is equivalent to one-site binding, or that the
  two-state bridge is the only possible correspondence. -/
theorem Result
    (rates : ChemLean.Kernel.PreEquilibriumApprox)
    (ligand totalReceptor freeReceptor complex β : ℝ)
    (hligand : 0 ≤ ligand) (htotal : 0 < totalReceptor)
    (hreceptor : 0 ≤ freeReceptor) (hcomplex : 0 ≤ complex)
    (hconservation : totalReceptor = freeReceptor + complex)
    (hbalance : rates.kForward * ligand * freeReceptor = rates.kReverse * complex)
    (hβ : β ≠ 0) (hb : BridgePremise) :
    ∃ S : WHAM.WhamSolution WHAM.realExpLaw β bindingGrid
        (bindingWindows (BIND.dissociationConstant rates) ligand β
          (BIND.dissociationConstant_pos rates) hligand),
      S.pmf 1 = complex / totalReceptor ∧
      (∀ C, WHAM.gridIntegral bindingGrid
        (WHAM.rescaledPmf WHAM.realExpLaw β C S.pmf) = 1 ↔ C = 0) :=
  binding_occupancy_two_state_gauge rates ligand totalReceptor freeReceptor complex β
    hligand htotal hreceptor hcomplex hconservation hbalance hβ hb

/-- Closed form of the composition: the declared two-state bridge premise is
  itself proved by `bridgePremise_holds`, so the main result can be exported
  without carrying it as an undischarged hypothesis. -/
theorem Result_closed
    (rates : ChemLean.Kernel.PreEquilibriumApprox)
    (ligand totalReceptor freeReceptor complex β : ℝ)
    (hligand : 0 ≤ ligand) (htotal : 0 < totalReceptor)
    (hreceptor : 0 ≤ freeReceptor) (hcomplex : 0 ≤ complex)
    (hconservation : totalReceptor = freeReceptor + complex)
    (hbalance : rates.kForward * ligand * freeReceptor = rates.kReverse * complex)
    (hβ : β ≠ 0) :
    ∃ S : WHAM.WhamSolution WHAM.realExpLaw β bindingGrid
        (bindingWindows (BIND.dissociationConstant rates) ligand β
          (BIND.dissociationConstant_pos rates) hligand),
      S.pmf 1 = complex / totalReceptor ∧
      (∀ C, WHAM.gridIntegral bindingGrid
        (WHAM.rescaledPmf WHAM.realExpLaw β C S.pmf) = 1 ↔ C = 0) :=
  Result rates ligand totalReceptor freeReceptor complex β
    hligand htotal hreceptor hcomplex hconservation hbalance hβ
    bridgePremise_holds

/-- Boundary point: at `β = 0` the gauge action is the identity on every
  density, so unit mass cannot distinguish `C = 0` from any other `C`.
  This is why the main statement keeps `β ≠ 0`. -/
theorem beta_zero_gauge_action_trivial (E : WHAM.ExpLaw) (grid : List ℝ)
    (p : ℝ → ℝ) (C : ℝ) :
    WHAM.gridIntegral grid (WHAM.rescaledPmf E 0 C p) =
      WHAM.gridIntegral grid p := by
  unfold WHAM.rescaledPmf
  have h : -(0 * C) = 0 := by ring
  rw [h, E.exp_zero]
  simp

/-- Boundary point: with `β = 0`, a normalized density and `C = 1` also
  have unit mass, so the iff of the main statement genuinely fails outside
  its nonzero-`β` hypothesis. -/
theorem beta_zero_not_gauge_fixing (E : WHAM.ExpLaw) (grid : List ℝ)
    (p : ℝ → ℝ) (hmass : WHAM.gridIntegral grid p = 1) :
    WHAM.gridIntegral grid (WHAM.rescaledPmf E 0 1 p) = 1 ∧
      (1 : ℝ) ≠ 0 :=
  ⟨by rw [beta_zero_gauge_action_trivial, hmass], by norm_num⟩

/-- Boundary point: at `K_d = 0` the BIND occupancy formula saturates at
  `1` for positive ligand concentration, so the positivity hypothesis on
  `K_d` is not cosmetic in the bridge construction. -/
theorem zero_Kd_saturates :
    BIND.fractionalOccupancy 0 1 = 1 := by
  norm_num [BIND.fractionalOccupancy]

end ChemRelation
