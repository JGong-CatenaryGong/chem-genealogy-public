import Statements

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ChemRelation

open scoped BigOperators Matrix
open Classical

section

variable {Ref Ext : Type*} [Fintype Ref] [Fintype Ext]

theorem entry_symm (M : SCI.FullCIModel Ref Ext) :
    ∀ z w : Ref ⊕ Ext, entry M z w = entry M w z := by
  rintro (P | I) (Q | J)
  · by_cases h : P = Q
    · subst h; simp [entry]
    · simp only [entry, h, Ne.symm h, ite_false]
  · rfl
  · rfl
  · by_cases h : I = J
    · subst h; simp [entry]
    · simp only [entry, h, Ne.symm h, ite_false]
      exact M.externalCoupling_symm I J

theorem fullCIMatrix_isSymm (M : SCI.FullCIModel Ref Ext) :
    (fullCIMatrix M).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, fullCIMatrix, Matrix.of_apply]
  exact entry_symm M _ _

theorem toState_toCoeff (x : Ref ⊕ Ext → ℝ) : toState (toCoeff x) = x := by
  funext z; simp [toState, toCoeff]

theorem toCoeff_toState (c : detIndex Ref Ext → ℝ) : toCoeff (toState c) = c := by
  funext i; simp [toState, toCoeff]

theorem dot_eq (c : detIndex Ref Ext → ℝ) :
    SCI.FullCIModel.dot (toState c) = c ⬝ᵥ c := by
  have h1 : SCI.FullCIModel.dot (toState c) = ∑ i, (c i) ^ 2 := by
    unfold SCI.FullCIModel.dot toState
    exact Equiv.sum_comp (detEquiv Ref Ext) (fun i => (c i) ^ 2)
  have h2 : c ⬝ᵥ c = ∑ i, (c i) ^ 2 := by
    simp [dotProduct, sq]
  rw [h1, h2]

theorem dotMatrix_eq_doubleSum (M : SCI.FullCIModel Ref Ext) (c : detIndex Ref Ext → ℝ) :
    c ⬝ᵥ (fullCIMatrix M *ᵥ c)
      = ∑ z : Ref ⊕ Ext, ∑ w : Ref ⊕ Ext,
          entry M z w * toState c z * toState c w := by
  have h1 : c ⬝ᵥ (fullCIMatrix M *ᵥ c)
      = ∑ i : detIndex Ref Ext, ∑ j : detIndex Ref Ext,
          c i * (fullCIMatrix M i j * c j) := by
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [h1]
  rw [← Equiv.sum_comp (detEquiv Ref Ext)
    (fun i : detIndex Ref Ext => ∑ j : detIndex Ref Ext, c i * (fullCIMatrix M i j * c j))]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Equiv.sum_comp (detEquiv Ref Ext)
    (fun j : detIndex Ref Ext => c (detEquiv Ref Ext z) * (fullCIMatrix M (detEquiv Ref Ext z) j * c j))]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  simp only [fullCIMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
  unfold toState
  ring

theorem quadForm_eq_doubleSum (M : SCI.FullCIModel Ref Ext) (x : Ref ⊕ Ext → ℝ) :
    SCI.FullCIModel.quadForm M x
      = ∑ z : Ref ⊕ Ext, ∑ w : Ref ⊕ Ext, entry M z w * x z * x w := by
  have hsplit :
      (∑ z : Ref ⊕ Ext, ∑ w : Ref ⊕ Ext, entry M z w * x z * x w)
        = (∑ P : Ref, ∑ Q : Ref, entry M (Sum.inl P) (Sum.inl Q) * x (Sum.inl P) * x (Sum.inl Q))
        + (∑ P : Ref, ∑ J : Ext, entry M (Sum.inl P) (Sum.inr J) * x (Sum.inl P) * x (Sum.inr J))
        + (∑ I : Ext, ∑ Q : Ref, entry M (Sum.inr I) (Sum.inl Q) * x (Sum.inr I) * x (Sum.inl Q))
        + (∑ I : Ext, ∑ J : Ext, entry M (Sum.inr I) (Sum.inr J) * x (Sum.inr I) * x (Sum.inr J)) := by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]
    ring
  have b1 :
      (∑ P : Ref, ∑ Q : Ref, entry M (Sum.inl P) (Sum.inl Q) * x (Sum.inl P) * x (Sum.inl Q))
        = ∑ P : Ref, M.refEnergy P * x (Sum.inl P) ^ 2 := by
    refine Finset.sum_congr rfl (fun P _ => ?_)
    trans ∑ Q : Ref, (if P = Q then M.refEnergy P * x (Sum.inl P) * x (Sum.inl Q) else 0)
    · refine Finset.sum_congr rfl (fun Q _ => ?_)
      by_cases h : P = Q <;> simp [entry, h]
    · rw [Finset.sum_eq_single P]
      · simp; ring
      · intro Q _ hQ; simp [Ne.symm hQ]
      · intro h; simp at h
  have hE : ∀ I J : Ext, entry M (Sum.inr I) (Sum.inr J)
      = M.externalCoupling I J + (if I = J then M.diag I else 0) := by
    intro I J
    by_cases h : I = J
    · subst h; simp [entry]; ring
    · simp [entry, h]
  have b4 :
      (∑ I : Ext, ∑ J : Ext, entry M (Sum.inr I) (Sum.inr J) * x (Sum.inr I) * x (Sum.inr J))
        = (∑ I : Ext, M.diag I * x (Sum.inr I) ^ 2)
          + (∑ I : Ext, ∑ J : Ext, M.externalCoupling I J * x (Sum.inr I) * x (Sum.inr J)) := by
    have h1 : (∑ I : Ext, ∑ J : Ext, entry M (Sum.inr I) (Sum.inr J) * x (Sum.inr I) * x (Sum.inr J))
        = ∑ I : Ext, ∑ J : Ext, (M.externalCoupling I J * x (Sum.inr I) * x (Sum.inr J)
            + (if I = J then M.diag I * x (Sum.inr I) * x (Sum.inr J) else 0)) := by
      refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun J _ => ?_))
      rw [hE I J]
      split_ifs <;> ring
    rw [h1]
    simp only [Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl (fun I _ => ?_)
    rw [Finset.sum_eq_single I]
    · simp; ring
    · intro J _ hJ; simp [Ne.symm hJ]
    · intro h; simp at h
  have hcross :
      (∑ P : Ref, ∑ J : Ext, entry M (Sum.inl P) (Sum.inr J) * x (Sum.inl P) * x (Sum.inr J))
        + (∑ I : Ext, ∑ Q : Ref, entry M (Sum.inr I) (Sum.inl Q) * x (Sum.inr I) * x (Sum.inl Q))
        = 2 * (∑ I : Ext, ∑ P : Ref, M.coupling I P * x (Sum.inr I) * x (Sum.inl P)) := by
    have c1 : (∑ P : Ref, ∑ J : Ext, entry M (Sum.inl P) (Sum.inr J) * x (Sum.inl P) * x (Sum.inr J))
        = ∑ J : Ext, ∑ P : Ref, M.coupling J P * x (Sum.inl P) * x (Sum.inr J) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun J _ => Finset.sum_congr rfl (fun P _ => ?_))
      simp [entry]
    have c1' : (∑ J : Ext, ∑ P : Ref, M.coupling J P * x (Sum.inl P) * x (Sum.inr J))
        = ∑ I : Ext, ∑ P : Ref, M.coupling I P * x (Sum.inr I) * x (Sum.inl P) := by
      refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun P _ => ?_))
      ring
    have c2 : (∑ I : Ext, ∑ Q : Ref, entry M (Sum.inr I) (Sum.inl Q) * x (Sum.inr I) * x (Sum.inl Q))
        = ∑ I : Ext, ∑ P : Ref, M.coupling I P * x (Sum.inr I) * x (Sum.inl P) := by
      refine Finset.sum_congr rfl (fun I _ => Finset.sum_congr rfl (fun P _ => ?_))
      simp [entry]
    rw [c1, c2, c1', two_mul]
  have hQ : (∑ z : Ref ⊕ Ext, ∑ w : Ref ⊕ Ext, entry M z w * x z * x w)
      = (∑ P : Ref, M.refEnergy P * x (Sum.inl P) ^ 2)
        + (∑ I : Ext, M.diag I * x (Sum.inr I) ^ 2)
        + 2 * (∑ I : Ext, ∑ P : Ref, M.coupling I P * x (Sum.inr I) * x (Sum.inl P))
        + (∑ I : Ext, ∑ J : Ext, M.externalCoupling I J * x (Sum.inr I) * x (Sum.inr J)) := by
    rw [hsplit, b1, b4]
    linear_combination hcross
  rw [hQ]
  unfold SCI.FullCIModel.quadForm
  ring

theorem quadForm_eq_dotMatrix (M : SCI.FullCIModel Ref Ext) (c : detIndex Ref Ext → ℝ) :
    SCI.FullCIModel.quadForm M (toState c) = c ⬝ᵥ (fullCIMatrix M *ᵥ c) := by
  rw [quadForm_eq_doubleSum, dotMatrix_eq_doubleSum]

theorem variationalEnergy_one {K : ℕ} (A : LinearVariation.ExactHamiltonian K)
    (c : Fin K → ℝ) :
    LinearVariation.variationalEnergy A 1 c = (c ⬝ᵥ (A *ᵥ c)) / (c ⬝ᵥ c) := by
  unfold LinearVariation.variationalEnergy LinearVariation.energyNumerator
    LinearVariation.overlapDenominator LinearVariation.trialState
  simp

theorem dotProduct_self_nonneg {K : ℕ} (c : Fin K → ℝ) : 0 ≤ c ⬝ᵥ c := by
  have h : c ⬝ᵥ c = ∑ i, (c i) ^ 2 := by
    simp [dotProduct, sq]
  rw [h]
  exact Finset.sum_nonneg (fun i _ => sq_nonneg (c i))

theorem isGroundEnergy_matrix {K : ℕ} (A : LinearVariation.ExactHamiltonian K)
    (R : LinearVariation.SpectralResolution A) :
    SCI.IsGroundEnergy (fun c : Fin K → ℝ => c ⬝ᵥ (A *ᵥ c)) (fun c => c ⬝ᵥ c)
      (R.energy R.lowest) := by
  constructor
  · intro c hc
    have hnn : 0 ≤ c ⬝ᵥ c := dotProduct_self_nonneg c
    have hne : c ⬝ᵥ c ≠ 0 := by
      intro h0
      exact hc (LinearVariation.eq_zero_of_dotProduct_self_eq_zero c h0)
    have hpos : 0 < c ⬝ᵥ c := lt_of_le_of_ne hnn (Ne.symm hne)
    have hov : LinearVariation.overlapMatrix (1 : LinearVariation.BasisFunctions K K) = 1 := by
      simp [LinearVariation.overlapMatrix]
    have hden : LinearVariation.overlapDenominator (1 : LinearVariation.BasisFunctions K K) c ≠ 0 := by
      rw [LinearVariation.overlapDenominator_eq, hov, Matrix.one_mulVec]
      exact hne
    have hbound := R.ground_le_variationalEnergy (1 : LinearVariation.BasisFunctions K K) c hden
    rw [variationalEnergy_one] at hbound
    have := (le_div_iff₀ hpos).mp hbound
    simpa [mul_comm] using this
  · refine ⟨R.eigenvec R.lowest, ?_, ?_⟩
    · have h1 := R.orthonorm R.lowest R.lowest
      simp only [ite_true] at h1
      intro hv
      rw [hv] at h1
      simp at h1
    · have heig := R.eigen R.lowest
      have h1 := R.orthonorm R.lowest R.lowest
      simp only [ite_true] at h1
      have hsm : R.eigenvec R.lowest ⬝ᵥ (R.energy R.lowest • R.eigenvec R.lowest)
          = R.energy R.lowest * (R.eigenvec R.lowest ⬝ᵥ R.eigenvec R.lowest) := by
        simp [dotProduct, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      simp only
      rw [heig, hsm, h1, mul_one]

theorem isGroundEnergy_quadForm (M : SCI.FullCIModel Ref Ext)
    (R : LinearVariation.SpectralResolution (fullCIMatrix M)) :
    SCI.IsGroundEnergy (SCI.FullCIModel.quadForm M) (SCI.FullCIModel.dot) (R.energy R.lowest) := by
  have hmat := isGroundEnergy_matrix (fullCIMatrix M) R
  constructor
  · intro x hx
    have hc : toCoeff x ≠ 0 := by
      intro h0
      apply hx
      have hx1 : x = toState (toCoeff x) := (toState_toCoeff x).symm
      rw [hx1, h0]
      funext z
      simp [toState]
    have h := hmat.1 (toCoeff x) hc
    have hx1 : toState (toCoeff x) = x := toState_toCoeff x
    rw [← hx1, quadForm_eq_dotMatrix M (toCoeff x), dot_eq (toCoeff x)]
    exact h
  · obtain ⟨c, hc0, hcQ⟩ := hmat.2
    refine ⟨toState c, ?_, ?_⟩
    · intro h0
      have hdot : c ⬝ᵥ c = 0 := by
        have h := dot_eq c
        rw [h0] at h
        rw [← h]
        simp [SCI.FullCIModel.dot]
      exact hc0 (LinearVariation.eq_zero_of_dotProduct_self_eq_zero c hdot)
    · rw [quadForm_eq_dotMatrix M c, dot_eq c]
      exact hcQ

end

section Witness

def zeroMatrix1 : LinearVariation.ExactHamiltonian 1 := 0

noncomputable def trivialResolution : LinearVariation.SpectralResolution zeroMatrix1 where
  dim_pos := by norm_num
  energy := fun _ => (0 : ℝ)
  ground := fun _ => le_rfl
  eigenvec := fun _ => fun _ => (1 : ℝ)
  orthonorm := by
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [dotProduct]
  eigen := by
    intro k
    simp [zeroMatrix1]
  complete := by
    intro x
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    rw [hi]
    simp [dotProduct]

def witnessStatement : Prop :=
    trivialResolution.energy trivialResolution.lowest = 0 ∧
    SCI.IsGroundEnergy (fun c : Fin 1 → ℝ => c ⬝ᵥ (zeroMatrix1 *ᵥ c))
      (fun c => c ⬝ᵥ c) (trivialResolution.energy trivialResolution.lowest) ∧
    SCI.IsGroundEnergy (SCI.FullCIModel.quadForm SCI.modelSingle) SCI.FullCIModel.dot (-4) ∧
    SCI.FullCIModel.ePT2 SCI.modelSingle = 4 / 3

theorem witness : witnessStatement := by
  refine ⟨rfl, ?_, SCI.modelSingle_ground, SCI.modelSingle_ePT2⟩
  exact isGroundEnergy_matrix zeroMatrix1 trivialResolution

end Witness

theorem Result : ResultStatement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Ref Ext _ _ M
    exact fullCIMatrix_isSymm M
  · intro Ref Ext _ _ M c
    exact quadForm_eq_dotMatrix M c
  · intro Ref Ext _ _ M c
    exact dot_eq c
  · intro Ref Ext _ _ M R
    exact isGroundEnergy_quadForm M R

end ChemRelation


