/-
  Public statements, concrete witnesses, and compatibility boundaries for the
  relation package TH-000221 × TH-000235.

  Primary declaration: `ChemRelation.Result`.
  Relation kind: `conditionalComposition` with an explicit premise dependency.
-/
import Proofs
import Mathlib.Tactic.NormNum

namespace ChemRelation

noncomputable section

/-- **Primary relation declaration.**  Under CISEAM's continuity, compactness,
and seam-exclusion hypotheses, and the explicit bridge B1, every positive-gap
point in `D` is non-nodal.  The conclusion combines CISEAM's uniform positive
gap and confined-path exclusion with EXF's exact factorization, partial
normalization, and marginal identity at every point of `D`. -/
theorem Result {Q E : Type*} [TopologicalSpace Q]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b d : Q → ℝ) (ha : Continuous a) (hb : Continuous b) (hd : Continuous d)
    {D : Set Q} (hcompact : IsCompact D) (hdisj : D ∩ CISEAM.seam a b d = ∅)
    (hbar : ℝ) (hhbar : hbar ≠ 0) (S : Q → ℝ) (Ψ : Q → E)
    (hBridge : bridgePremise D Ψ a b d) :
    bridgePremise D Ψ a b d ∧ ResultStatement hbar S Ψ a b d D :=
  ⟨hBridge, result a b d ha hb hd hcompact hdisj hbar hhbar S Ψ hBridge⟩

/-! ## Concrete non-empty witness -/

/-- Physical reduced Planck constant from the left interface's witness record. -/
def witHb : ℝ := EXF.hbar EXF.witnessConstants

/-- Zero phase field for the concrete witness. -/
def witS : ℝ → ℝ := fun _ => 0

lemma wit_hb_ne : witHb ≠ 0 := EXF.hbar_ne_zero EXF.witnessConstants

/-- The confined domain `[0,1]` is disjoint from the positive witness's empty
seam. -/
lemma witness_disjoint :
    CISEAM.witnessDomain ∩
      CISEAM.seam CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD = ∅ := by
  rw [CISEAM.witness_seam_eq_empty]
  exact Set.inter_empty CISEAM.witnessDomain

/-- The constant unit family is non-nodal on the nonempty interval `[0,1]`. -/
lemma witness_one_nonNodal :
    nonNodalOn CISEAM.witnessDomain (oneFamily (Q := ℝ)) := by
  intro q hq
  norm_num [oneFamily]

/-- B1 is proved, not assumed, for the concrete unit family. -/
lemma witness_bridge :
    bridgePremise CISEAM.witnessDomain (oneFamily (Q := ℝ))
      CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD :=
  bridgePremise_of_nonNodal CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD
    witness_one_nonNodal

/-- **Non-empty concrete instance of `ChemRelation.Result`.**  Here `Q = ℝ`,
`E = ℂ`, `D = [0,1]`, `Ψ(q) = 1`, and CISEAM's positive witness has gap
`sqrt 5`.  All side conditions and B1 are discharged by accepted theorems or
the explicit lemmas above. -/
theorem witness_Result :
    bridgePremise CISEAM.witnessDomain (oneFamily (Q := ℝ))
      CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD ∧
    ResultStatement witHb witS (oneFamily (Q := ℝ))
      CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD CISEAM.witnessDomain :=
  Result CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD
    continuous_const continuous_const continuous_const
    CISEAM.witnessDomain_isCompact witness_disjoint
    witHb wit_hb_ne witS (oneFamily (Q := ℝ)) witness_bridge

/-- Explicit values at the interior witness point `q = 0`: the domain is
nonempty, the CISEAM gap is `sqrt 5`, the EXF marginal density is `1`, and the
conditional amplitude has norm `1`. -/
theorem witness_concrete_values :
    (0 : ℝ) ∈ CISEAM.witnessDomain ∧
    CISEAM.gap CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD 0 = Real.sqrt 5 ∧
    EXF.marginalDensity ((oneFamily (Q := ℝ)) 0) = 1 ∧
    ‖EXF.phi witHb witS (oneFamily (Q := ℝ)) 0‖ = 1 := by
  have hq : (0 : ℝ) ∈ CISEAM.witnessDomain := by
    norm_num [CISEAM.witnessDomain]
  have hfactor := witness_Result.2.2.2.2 0 hq
  refine ⟨hq, CISEAM.witness_gap 0, ?_, hfactor.2.1⟩
  norm_num [EXF.marginalDensity, oneFamily]

/-! ## Compatibility boundaries and exclusion examples -/

/-- **The unbridged right-to-left implication is false.**  CISEAM's accepted
positive-gap witness has compact `D = [0,1]`, empty seam, and strictly positive
gap everywhere.  Nevertheless the zero wavefunction family violates B1 and its
EXF conditional amplitude has norm `0`, never `1`, at every point of `D`.
Thus positive gap alone does not supply EXF non-nodality. -/
theorem positive_gap_does_not_imply_nonnodal :
    IsCompact CISEAM.witnessDomain ∧
    CISEAM.witnessDomain ∩
      CISEAM.seam CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD = ∅ ∧
    positiveGapOn CISEAM.witnessDomain
      CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD ∧
    ¬ bridgePremise CISEAM.witnessDomain (zeroFamily (Q := ℝ))
      CISEAM.witnessA CISEAM.witnessB CISEAM.witnessD ∧
    ∀ q ∈ CISEAM.witnessDomain,
      ‖EXF.phi witHb witS (zeroFamily (Q := ℝ)) q‖ ≠ 1 := by
  refine ⟨CISEAM.witnessDomain_isCompact, witness_disjoint, ?_, ?_, ?_⟩
  · intro q hq
    exact CISEAM.witness_gap_pos q
  · intro hBridge
    have hq : (0 : ℝ) ∈ CISEAM.witnessDomain := by
      norm_num [CISEAM.witnessDomain]
    have hne := hBridge 0 hq (CISEAM.witness_gap_pos 0)
    exact hne rfl
  · intro q hq hnorm
    have hzero := (EXF.nodal_obstruction (E := ℂ)
      (EXF.chi witHb witS (zeroFamily (Q := ℝ)) q)).2
    have hzero' : ‖EXF.phi witHb witS (zeroFamily (Q := ℝ)) q‖ = 0 := by
      simpa only [EXF.phi, zeroFamily] using hzero
    rw [hzero'] at hnorm
    norm_num at hnorm

/-- **The unbridged left-to-right implication is also false.**  The constant
unit family is non-nodal and exactly factorized everywhere, while CISEAM's
accepted crossing witness has compact `D = {0}`, meets its seam, has an
accessible zero-gap point, and therefore cannot have a strictly positive gap
throughout `D`. -/
theorem nonnodal_does_not_imply_positive_gap :
    nonNodalOn CISEAM.witnessCrossDomain (oneFamily (Q := ℝ)) ∧
    IsCompact CISEAM.witnessCrossDomain ∧
    (CISEAM.witnessCrossDomain ∩
      CISEAM.seam CISEAM.witnessCrossA CISEAM.witnessCrossB
        CISEAM.witnessCrossD).Nonempty ∧
    ¬ positiveGapOn CISEAM.witnessCrossDomain
      CISEAM.witnessCrossA CISEAM.witnessCrossB CISEAM.witnessCrossD ∧
    (∃ q ∈ CISEAM.witnessCrossDomain,
      CISEAM.gap CISEAM.witnessCrossA CISEAM.witnessCrossB
        CISEAM.witnessCrossD q = 0) ∧
    (∀ q ∈ CISEAM.witnessCrossDomain,
      (oneFamily (Q := ℝ)) q =
          EXF.chi witHb witS (oneFamily (Q := ℝ)) q •
            EXF.phi witHb witS (oneFamily (Q := ℝ)) q ∧
        ‖EXF.phi witHb witS (oneFamily (Q := ℝ)) q‖ = 1 ∧
        ‖EXF.chi witHb witS (oneFamily (Q := ℝ)) q‖ ^ 2 =
          EXF.marginalDensity ((oneFamily (Q := ℝ)) q)) := by
  have hΨ : ∀ q : ℝ, (oneFamily (Q := ℝ)) q ≠ 0 := by
    intro q
    norm_num [oneFamily]
  have hEF := EXF.exact_factorization witHb wit_hb_ne
    (oneFamily (Q := ℝ)) hΨ witS
  refine ⟨?_, CISEAM.witnessCrossDomain_isCompact,
    CISEAM.witnessCross_inter_nonempty, ?_, CISEAM.witness_zero_gap_accessible, ?_⟩
  · intro q hq
    exact hΨ q
  · intro hpos
    have hq : (0 : ℝ) ∈ CISEAM.witnessCrossDomain := by
      simp [CISEAM.witnessCrossDomain]
    have hp := hpos 0 hq
    rw [CISEAM.witnessCross_gap_zero] at hp
    exact (lt_irrefl 0 hp)
  · intro q hq
    exact ⟨hEF.1 q, hEF.2.1 q, hEF.2.2 q⟩

end

end ChemRelation
