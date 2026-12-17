/-
ChemRelation — statements and proofs for the TH-000053 v3 (HFSCF) ↔ TH-000216 v1 (SCI)
relation package.

Relation kind: conditionalComposition (conditional composition of the HF variational
upper bound with the SCI selected-subspace variational bound through the Rayleigh
realization bridge), with a refuted candidate identification of the HF correlation
energy with the SCI second-order estimate `ePT2`.
-/
import Definitions

namespace ChemRelation

open HFSCF SCI

noncomputable section

/-! ## Elementary facts about the Rayleigh realization -/

lemma rayleighHFRayleigh_EHF {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : RayleighHFDatum E) :
    (rayleighHFRayleigh D).EHF = D.T.rayleighQuotient D.hf := rfl

lemma rayleighHFRayleigh_Eexact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : RayleighHFDatum E) :
    (rayleighHFRayleigh D).Eexact =
      ⨅ x : {x : E // x ≠ 0}, D.T.rayleighQuotient (x : E) := rfl

lemma nontrivial_span_singleton {E : Type*} [AddCommGroup E] [Module ℝ E]
    {hf : E} (hhf : hf ≠ 0) :
    Nontrivial (Submodule.span ℝ ({hf} : Set E)) := by
  refine ⟨⟨⟨hf, Submodule.mem_span_singleton_self hf⟩, 0, ?_⟩⟩
  intro h
  exact hhf (by simpa using congrArg Subtype.val h)

/-- The Rayleigh infimum over the one-dimensional subspace `span ℝ {hf}` equals the
Rayleigh quotient at `hf` (for `hf ≠ 0`).  This is the elementary equality that turns
the SCI subspace bound at `S = span ℝ {hf}` into the HF variational bound. -/
theorem iInf_rayleigh_span_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : E →L[ℝ] E) {hf : E} (hhf : hf ≠ 0) :
    (⨅ x : {x : Submodule.span ℝ ({hf} : Set E) // x ≠ 0},
        T.rayleighQuotient ((x : Submodule.span ℝ ({hf} : Set E)) : E))
      = T.rayleighQuotient hf := by
  let S := Submodule.span ℝ ({hf} : Set E)
  haveI : Nontrivial S := nontrivial_span_singleton hhf
  have hmem : hf ∈ S := Submodule.mem_span_singleton_self hf
  have hne : (⟨hf, hmem⟩ : S) ≠ 0 := by
    intro h
    exact hhf (by simpa using congrArg Subtype.val h)
  haveI : Nonempty {x : S // x ≠ 0} := ⟨⟨⟨hf, hmem⟩, hne⟩⟩
  change (⨅ x : {x : S // x ≠ 0}, T.rayleighQuotient ((x : S) : E)) =
    T.rayleighQuotient hf
  apply le_antisymm
  · exact ciInf_le (rayleigh_bddBelow_sub T S) (⟨⟨hf, hmem⟩, hne⟩ : {x : S // x ≠ 0})
  · apply le_ciInf
    intro xs
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp xs.1.property
    have hcne : c ≠ 0 := by
      intro h
      apply xs.2
      apply Subtype.ext
      have hzero : ((xs.1 : S) : E) = 0 := by
        rw [← hc]
        simp [h]
      simpa using hzero
    have hx : ((xs.1 : S) : E) = c • hf := hc.symm
    show T.rayleighQuotient hf ≤ T.rayleighQuotient ((xs.1 : S) : E)
    rw [hx]
    exact le_of_eq (T.rayleigh_smul (c := c) hf hcne).symm

/-- **Composition theorem**: for every Rayleigh datum `D` and every nontrivial subspace
`S` containing the HF ray `span ℝ {hf}`,

  `E_exact = ⨅ R_T ≤ E_S = ⨅_{S} R_T ≤ R_T hf = E_HF`.

The lower inequality `E_exact ≤ E_S` is the SCI theorem
`SCI.variational_selected_subspace_ge_ground`; the upper inequality `E_S ≤ R_T hf`
is the SCI monotonicity `SCI.variational_enlargement_le` applied to
`span ℝ {hf} ≤ S`, combined with `iInf_rayleigh_span_singleton`. -/
theorem hf_bound_chain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : RayleighHFDatum E) (S : Submodule ℝ E) [Nontrivial S]
    (hS : Submodule.span ℝ ({D.hf} : Set E) ≤ S) :
    (⨅ x : {x : E // x ≠ 0}, D.T.rayleighQuotient (x : E)) ≤
        (⨅ x : {x : S // x ≠ 0}, D.T.rayleighQuotient ((x : S) : E)) ∧
    (⨅ x : {x : S // x ≠ 0}, D.T.rayleighQuotient ((x : S) : E)) ≤
        D.T.rayleighQuotient D.hf := by
  haveI : Nontrivial E := ⟨⟨D.hf, 0, D.hf_ne_zero⟩⟩
  haveI : Nontrivial (Submodule.span ℝ ({D.hf} : Set E)) :=
    nontrivial_span_singleton D.hf_ne_zero
  refine ⟨SCI.variational_selected_subspace_ge_ground D.T S, ?_⟩
  have h := SCI.variational_enlargement_le D.T
    (Submodule.span ℝ ({D.hf} : Set E)) S hS
  rw [iInf_rayleigh_span_singleton D.T D.hf_ne_zero] at h
  exact h

/-- The HF bound of the Rayleigh realization is literally the SCI subspace bound at
`S = span ℝ {hf}`: the right-hand ray energy is `(rayleighHFRayleigh D).EHF`, and the
left theorem `HFSCF.HFRayleigh.hf_energy_ge_exact` holds for this instance. -/
theorem hf_bound_via_sci_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (D : RayleighHFDatum E) :
    (rayleighHFRayleigh D).Eexact ≤ (rayleighHFRayleigh D).EHF ∧
    (⨅ x : {x : Submodule.span ℝ ({D.hf} : Set E) // x ≠ 0},
        D.T.rayleighQuotient ((x : Submodule.span ℝ ({D.hf} : Set E)) : E))
      = (rayleighHFRayleigh D).EHF := by
  refine ⟨HFSCF.HFRayleigh.hf_energy_ge_exact (rayleighHFRayleigh D), ?_⟩
  rw [rayleighHFRayleigh_EHF]
  exact iInf_rayleigh_span_singleton D.T D.hf_ne_zero

/-! ## Coordinate operator of a full-CI model: `ciOperator` represents `quadForm` -/

lemma ciLin_inl {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : SCI.FullCIModel Ref Ext) (x : Ref ⊕ Ext → ℝ) (P : Ref) :
    ciLin M x (Sum.inl P) =
      M.refEnergy P * x (Sum.inl P) + ∑ I : Ext, M.coupling I P * x (Sum.inr I) := rfl

lemma ciLin_inr {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : SCI.FullCIModel Ref Ext) (x : Ref ⊕ Ext → ℝ) (I : Ext) :
    ciLin M x (Sum.inr I) =
      M.diag I * x (Sum.inr I) + ∑ P : Ref, M.coupling I P * x (Sum.inl P)
        + ∑ J : Ext, M.externalCoupling I J * x (Sum.inr J) := rfl

lemma euclidEquiv_apply {ι : Type*} [Fintype ι]
    (v : EuclideanSpace ℝ ι) (i : ι) :
    (EuclideanSpace.equiv ι ℝ v) i = v i := rfl

lemma ciOperator_apply {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : SCI.FullCIModel Ref Ext) (v : EuclideanSpace ℝ (Ref ⊕ Ext)) :
    ciOperator M v =
      (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ).symm
        (ciLin M (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v)) := rfl

lemma ciOperator_coord {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : SCI.FullCIModel Ref Ext) (v : EuclideanSpace ℝ (Ref ⊕ Ext)) (i : Ref ⊕ Ext) :
    (ciOperator M v) i = ciLin M (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v) i := by
  rw [ciOperator_apply]
  rfl

/-- The inner product `⟪v, ciOperator M v⟫` is the full-CI quadratic form `quadForm M`
evaluated at the coordinates of `v`. -/
theorem inner_ciOperator {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : SCI.FullCIModel Ref Ext) (v : EuclideanSpace ℝ (Ref ⊕ Ext)) :
    inner ℝ v (ciOperator M v) =
      M.quadForm (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v) := by
  set x : Ref ⊕ Ext → ℝ := EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v with hx
  have hv : ∀ i, v i = x i := fun i => euclidEquiv_apply v i
  have hw : ∀ i, (ciOperator M v) i = ciLin M x i := fun i => ciOperator_coord M v i
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply, hv, hw]
  rw [Fintype.sum_sum_type]
  have hL : (∑ P : Ref, x (Sum.inl P) * ciLin M x (Sum.inl P))
      = (∑ P : Ref, M.refEnergy P * x (Sum.inl P) ^ 2)
        + ∑ P : Ref, ∑ I : Ext, M.coupling I P * x (Sum.inl P) * x (Sum.inr I) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun P _ => by
      rw [ciLin_inl, mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl (fun I _ => by ring))
  have hR : (∑ I : Ext, x (Sum.inr I) * ciLin M x (Sum.inr I))
      = (∑ I : Ext, M.diag I * x (Sum.inr I) ^ 2)
        + (∑ I : Ext, ∑ P : Ref, M.coupling I P * x (Sum.inr I) * x (Sum.inl P))
        + (∑ I : Ext, ∑ J : Ext,
            M.externalCoupling I J * x (Sum.inr I) * x (Sum.inr J)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun I _ => by
      rw [ciLin_inr, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have hp : (∑ P : Ref, x (Sum.inr I) * (M.coupling I P * x (Sum.inl P)))
          = ∑ P : Ref, M.coupling I P * x (Sum.inr I) * x (Sum.inl P) :=
        Finset.sum_congr rfl (fun P _ => by ring)
      have hj : (∑ J : Ext, x (Sum.inr I) * (M.externalCoupling I J * x (Sum.inr J)))
          = ∑ J : Ext, M.externalCoupling I J * x (Sum.inr I) * x (Sum.inr J) :=
        Finset.sum_congr rfl (fun J _ => by ring)
      rw [hp, hj]
      ring)
  have hC : (∑ P : Ref, ∑ I : Ext, M.coupling I P * x (Sum.inl P) * x (Sum.inr I))
      = ∑ I : Ext, ∑ P : Ref, M.coupling I P * x (Sum.inr I) * x (Sum.inl P) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun I _ =>
      Finset.sum_congr rfl (fun P _ => by ring))
  rw [hL, hR, hC, SCI.FullCIModel.quadForm]
  ring

/-- The squared Euclidean norm is the SCI squared norm `dot` of the coordinates. -/
theorem norm_sq_ciOperator {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (v : EuclideanSpace ℝ (Ref ⊕ Ext)) :
    ‖v‖ ^ 2 = SCI.FullCIModel.dot (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [euclidEquiv_apply, SCI.FullCIModel.dot]

/-- Rayleigh quotient of the coordinate operator = `quadForm / dot`. -/
theorem rayleigh_ciOperator {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]
    (M : SCI.FullCIModel Ref Ext) (v : EuclideanSpace ℝ (Ref ⊕ Ext)) :
    (ciOperator M).rayleighQuotient v
      = M.quadForm (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v)
          / SCI.FullCIModel.dot (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v) := by
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      real_inner_comm v (ciOperator M v), inner_ciOperator, norm_sq_ciOperator]
  simp

/-! ## Concrete witness: `SCI.modelSingle` as a Rayleigh datum -/

lemma quadForm_modelSingle_vecSingleRef :
    SCI.FullCIModel.quadForm SCI.modelSingle SCI.vecSingleRef = 0 := by
  simp [SCI.FullCIModel.quadForm, SCI.modelSingle, SCI.vecSingleRef]

lemma dot_modelSingle_vecSingleRef :
    SCI.FullCIModel.dot SCI.vecSingleRef = 1 := by
  rw [SCI.FullCIModel.dot, Fintype.sum_sum_type]
  simp [SCI.vecSingleRef]

lemma quadForm_modelSingle_vecSingle :
    SCI.FullCIModel.quadForm SCI.modelSingle SCI.vecSingle = -20 := by
  simp [SCI.FullCIModel.quadForm, SCI.modelSingle, SCI.vecSingle, Fintype.sum_unique]
  norm_num

lemma dot_modelSingle_vecSingle :
    SCI.FullCIModel.dot SCI.vecSingle = 5 := by
  rw [SCI.FullCIModel.dot, Fintype.sum_sum_type]
  simp [SCI.vecSingle, Fintype.sum_unique]
  norm_num

lemma modelSingleDatum_EHF :
    (rayleighHFRayleigh modelSingleDatum).EHF = 0 := by
  rw [rayleighHFRayleigh_EHF]
  unfold modelSingleDatum
  rw [rayleigh_ciOperator]
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  rw [quadForm_modelSingle_vecSingleRef, dot_modelSingle_vecSingleRef]
  norm_num

lemma modelSingleDatum_Eexact :
    (rayleighHFRayleigh modelSingleDatum).Eexact = -4 := by
  obtain ⟨hle, happ⟩ := SCI.modelSingle_ground
  change (⨅ x : {x : EuclideanSpace ℝ (Unit ⊕ Unit) // x ≠ 0},
      (ciOperator SCI.modelSingle).rayleighQuotient
        (x : EuclideanSpace ℝ (Unit ⊕ Unit))) = -4
  apply le_antisymm
  · obtain ⟨x, hxne, hxeq⟩ := happ
    let v : EuclideanSpace ℝ (Unit ⊕ Unit) :=
      (EuclideanSpace.equiv (Unit ⊕ Unit) ℝ).symm x
    have hvne : v ≠ 0 := by
      intro hv
      apply hxne
      have h' : (EuclideanSpace.equiv (Unit ⊕ Unit) ℝ) v = 0 := by
        rw [hv]; simp
      simpa [v] using h'
    have hRx : (ciOperator SCI.modelSingle).rayleighQuotient v = -4 := by
      rw [rayleigh_ciOperator]
      have hxe : (EuclideanSpace.equiv (Unit ⊕ Unit) ℝ) v = x := by
        simpa [v] using ContinuousLinearEquiv.apply_symm_apply
          (EuclideanSpace.equiv (Unit ⊕ Unit) ℝ) x
      rw [hxe]
      have hdot0 : SCI.FullCIModel.dot x ≠ 0 := by
        intro hd
        have hnorm : ‖v‖ ^ 2 = 0 := by
          rw [norm_sq_ciOperator, hxe]
          exact hd
        have hnorm0 : ‖v‖ = 0 := by
          have := norm_nonneg v
          nlinarith
        exact hvne (norm_eq_zero.mp hnorm0)
      rw [hxeq]
      exact mul_div_cancel_right₀ (-4) hdot0
    calc (⨅ x : {x : EuclideanSpace ℝ (Unit ⊕ Unit) // x ≠ 0},
            (ciOperator SCI.modelSingle).rayleighQuotient
              (x : EuclideanSpace ℝ (Unit ⊕ Unit)))
          ≤ (ciOperator SCI.modelSingle).rayleighQuotient v :=
            ciInf_le (rayleigh_bddBelow _) ⟨v, hvne⟩
      _ = -4 := hRx
  · haveI : Nonempty {x : EuclideanSpace ℝ (Unit ⊕ Unit) // x ≠ 0} :=
      ⟨⟨modelSingleDatum.hf, modelSingleDatum.hf_ne_zero⟩⟩
    apply le_ciInf
    intro v
    have hxne : (EuclideanSpace.equiv (Unit ⊕ Unit) ℝ) v ≠ 0 := by
      intro h
      apply v.2
      have := congrArg (EuclideanSpace.equiv (Unit ⊕ Unit) ℝ).symm h
      simpa using this
    have hdotpos : 0 < SCI.FullCIModel.dot ((EuclideanSpace.equiv (Unit ⊕ Unit) ℝ) v) := by
      rw [← norm_sq_ciOperator]
      exact pow_pos (norm_pos_iff.mpr v.2) 2
    rw [rayleigh_ciOperator]
    exact (le_div_iff₀ hdotpos).mpr
      (hle ((EuclideanSpace.equiv (Unit ⊕ Unit) ℝ) v) hxne)

lemma modelSingleDatum_corr :
    (rayleighHFRayleigh modelSingleDatum).correlationEnergy = -4 := by
  unfold HFSCF.HFRayleigh.correlationEnergy
  rw [modelSingleDatum_Eexact, modelSingleDatum_EHF]
  norm_num

lemma modelSingleDatum_strict :
    (rayleighHFRayleigh modelSingleDatum).Eexact <
      (rayleighHFRayleigh modelSingleDatum).EHF := by
  rw [modelSingleDatum_Eexact, modelSingleDatum_EHF]
  norm_num

lemma modelSingle_ePT2_pos : 0 < (SCI.modelSingle).ePT2 := by
  rw [SCI.modelSingle_ePT2]
  norm_num

lemma modelSingleDatum_corr_ne_ePT2 :
    (rayleighHFRayleigh modelSingleDatum).correlationEnergy ≠ (SCI.modelSingle).ePT2 := by
  rw [modelSingleDatum_corr, SCI.modelSingle_ePT2]
  norm_num

/-- The HF correlation energy is nonpositive for every `HFRayleigh` instance, whereas
the SCI second-order estimate can be positive (`4/3` in `modelSingle`). -/
theorem corr_nonpos_ePT2_pos :
    (∀ {State : Type*} (V : HFSCF.HFRayleigh State), V.correlationEnergy ≤ 0) ∧
    0 < (SCI.modelSingle).ePT2 :=
  ⟨fun V => HFSCF.HFRayleigh.correlationEnergy_nonpos V, modelSingle_ePT2_pos⟩

lemma modelSingleDatum_Eexact_le_EHF :
    (rayleighHFRayleigh modelSingleDatum).Eexact ≤
      (rayleighHFRayleigh modelSingleDatum).EHF :=
  HFSCF.HFRayleigh.hf_energy_ge_exact (rayleighHFRayleigh modelSingleDatum)

/-! ## The packaged relation claim and its proof -/

/-- The relation claim for HFSCF ↔ SCI:
`conditionalComposition` via the Rayleigh realization, with the refuted identification
`E_corr = E_PT2` recorded in `modelSingle_witness`. -/
structure Claim : Prop where
  hf_rayleigh_realization :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : RayleighHFDatum E),
      (rayleighHFRayleigh D).Eexact ≤ (rayleighHFRayleigh D).EHF ∧
      (rayleighHFRayleigh D).EHF = D.T.rayleighQuotient D.hf
  hf_bound_is_sci_span_bound :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : RayleighHFDatum E),
      (⨅ x : {x : Submodule.span ℝ ({D.hf} : Set E) // x ≠ 0},
          D.T.rayleighQuotient ((x : Submodule.span ℝ ({D.hf} : Set E)) : E))
        = (rayleighHFRayleigh D).EHF
  composition_chain :
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : RayleighHFDatum E)
      (S : Submodule ℝ E) [Nontrivial S],
      Submodule.span ℝ ({D.hf} : Set E) ≤ S →
      (⨅ x : {x : E // x ≠ 0}, D.T.rayleighQuotient (x : E)) ≤
          (⨅ x : {x : S // x ≠ 0}, D.T.rayleighQuotient ((x : S) : E)) ∧
      (⨅ x : {x : S // x ≠ 0}, D.T.rayleighQuotient ((x : S) : E)) ≤
          D.T.rayleighQuotient D.hf
  ci_coordinate_operator :
    ∀ {Ref Ext : Type} [Fintype Ref] [Fintype Ext] (M : SCI.FullCIModel Ref Ext)
      (v : EuclideanSpace ℝ (Ref ⊕ Ext)),
      inner ℝ v (ciOperator M v) = M.quadForm (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v) ∧
      ‖v‖ ^ 2 = SCI.FullCIModel.dot (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v) ∧
      (ciOperator M).rayleighQuotient v
        = M.quadForm (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v)
            / SCI.FullCIModel.dot (EuclideanSpace.equiv (Ref ⊕ Ext) ℝ v)
  modelSingle_witness :
    (rayleighHFRayleigh modelSingleDatum).Eexact = -4 ∧
    (rayleighHFRayleigh modelSingleDatum).EHF = 0 ∧
    (rayleighHFRayleigh modelSingleDatum).correlationEnergy = -4 ∧
    (rayleighHFRayleigh modelSingleDatum).Eexact < (rayleighHFRayleigh modelSingleDatum).EHF ∧
    (SCI.modelSingle).ePT2 = 4 / 3 ∧
    (rayleighHFRayleigh modelSingleDatum).correlationEnergy ≠ (SCI.modelSingle).ePT2
  correction_distinguishability :
    (∀ {State : Type} (V : HFSCF.HFRayleigh State), V.correlationEnergy ≤ 0) ∧
    0 < (SCI.modelSingle).ePT2

theorem Result : Claim where
  hf_rayleigh_realization := by
    intro E _ _ D
    exact ⟨HFSCF.HFRayleigh.hf_energy_ge_exact (rayleighHFRayleigh D),
      rayleighHFRayleigh_EHF D⟩
  hf_bound_is_sci_span_bound := by
    intro E _ _ D
    rw [rayleighHFRayleigh_EHF]
    exact iInf_rayleigh_span_singleton D.T D.hf_ne_zero
  composition_chain := by
    intro E _ _ D S _ hS
    exact hf_bound_chain D S hS
  ci_coordinate_operator := by
    intro Ref Ext _ _ M v
    exact ⟨inner_ciOperator M v, norm_sq_ciOperator v, rayleigh_ciOperator M v⟩
  modelSingle_witness :=
    ⟨modelSingleDatum_Eexact, modelSingleDatum_EHF, modelSingleDatum_corr,
      modelSingleDatum_strict, SCI.modelSingle_ePT2, modelSingleDatum_corr_ne_ePT2⟩
  correction_distinguishability := corr_nonpos_ePT2_pos

end

end ChemRelation