/-
  Proofs for the conditional composition between TH-000221 (`EXF`) and
  TH-000235 (`CISEAM`).  The only cross-theory implication uses the explicit
  positive-gap-to-non-nodal bridge `bridgePremise`; no identification of an
  electronic node with a conical intersection is assumed.
-/
import Definitions

namespace ChemRelation

noncomputable section

/-- CISEAM's seam-exclusion premise gives strict pointwise positivity on `D`. -/
theorem positiveGap_of_seam_disjoint {Q : Type*} [TopologicalSpace Q]
    (a b d : Q → ℝ) (D : Set Q) (hdisj : D ∩ CISEAM.seam a b d = ∅) :
    positiveGapOn D a b d :=
  (CISEAM.seam_disjoint_iff_gap_pos a b d D).mp hdisj

/-- The explicit bridge turns positive-gap applicability into EXF non-nodal
applicability on the same confined domain. -/
theorem nonNodal_of_bridge {Q E : Type*} [TopologicalSpace Q] [Zero E]
    {D : Set Q} {Ψ : Q → E} {a b d : Q → ℝ}
    (hpos : positiveGapOn D a b d) (hBridge : bridgePremise D Ψ a b d) :
    nonNodalOn D Ψ := by
  intro q hq
  exact hBridge q hq (hpos q hq)

/-- A family already known to be non-nodal on `D` discharges B1 immediately. -/
theorem bridgePremise_of_nonNodal {Q E : Type*} [TopologicalSpace Q] [Zero E]
    {D : Set Q} {Ψ : Q → E} (a b d : Q → ℝ) (hΨ : nonNodalOn D Ψ) :
    bridgePremise D Ψ a b d := by
  intro q hq _
  exact hΨ q hq

/-- **Conditional composition.**  CISEAM supplies pointwise gap positivity from
seam exclusion.  B1 converts this into the non-nodal premise needed by EXF.
The conclusion combines that transferred premise with CISEAM's uniform gap and
path exclusion and EXF's pointwise exact factorization. -/
theorem result {Q E : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b d : Q → ℝ) (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    {D : Set Q} (hcompact : IsCompact D) (hdisj : D ∩ CISEAM.seam a b d = ∅)
    (hbar : ℝ) (hhbar : hbar ≠ 0) (S : Q → ℝ) (Ψ : Q → E)
    (hBridge : bridgePremise D Ψ a b d) :
    ResultStatement hbar S Ψ a b d D := by
  have hpos : positiveGapOn D a b d := positiveGap_of_seam_disjoint a b d D hdisj
  have hΨ : nonNodalOn D Ψ := nonNodal_of_bridge hpos hBridge
  refine ⟨hΨ,
    CISEAM.exists_pos_gap_of_seam_disjoint a b d ha hb hd hcompact hdisj,
    ?_, ?_⟩
  · intro γ
    exact CISEAM.no_path_reaches_seam a b d hdisj γ
  · intro q hq
    have h := EXF.exact_factorization_at hbar hhbar (Ψ q) (hΨ q hq) (S q)
    refine ⟨?_, ?_, ?_⟩
    · simpa only [EXF.chi, EXF.phi] using h.1
    · simpa only [EXF.chi, EXF.phi] using h.2.1
    · simpa only [EXF.chi] using h.2.2

end

end ChemRelation
