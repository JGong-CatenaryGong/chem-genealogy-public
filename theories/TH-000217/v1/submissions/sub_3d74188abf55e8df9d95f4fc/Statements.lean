/-
  Main statements and proofs for TH-000217: Matrix Product State Variational
  Energy Bounds.

  TH-000217 主陈述与证明：有限维 Hamilton 量下键维 `M` 的归一化 MPS 流形能量
  `E_M` 的变分上界 `E_0 ≤ E_M`、键维单调性 `M₁ ≤ M₂ → E_{M₂} ≤ E_{M₁}`，
  以及当精确基态的最大 Schmidt 秩不超过 `M` 时的精确恢复 `E_M = E_0`。
-/
import Definitions

open scoped BigOperators Matrix

namespace MPS

/-- Computational basis state concentrated at the first basis vector. -/
def basisState (D : ℕ) (hD : 0 < D) : State D :=
  fun i => if i = ⟨0, hD⟩ then (1 : ℂ) else 0

lemma normSq_basisState (D : ℕ) (hD : 0 < D) :
    normSq (basisState D hD) = 1 := by
  unfold normSq basisState
  simp

/-- Coordinate unit vector of length `n` supported at `i₀`. -/
def unitVec (n : ℕ) (i₀ : Fin n) : Fin n → ℂ :=
  fun i => if i = i₀ then (1 : ℂ) else 0

lemma schmidtMatrix_basisState {D : ℕ} (c : BondCut D) (hD : 0 < D) :
    c.schmidtMatrix (basisState D hD) =
      Matrix.vecMulVec (unitVec c.leftDim (c.reindex ⟨0, hD⟩).1)
        (unitVec c.rightDim (c.reindex ⟨0, hD⟩).2) := by
  ext i j
  unfold BondCut.schmidtMatrix basisState unitVec
  rw [Matrix.vecMulVec_apply]
  set z : Fin c.leftDim × Fin c.rightDim := c.reindex ⟨0, hD⟩ with hz
  have hiff : c.reindex.symm (i, j) = ⟨0, hD⟩ ↔ (i, j) = z := by
    rw [Equiv.symm_apply_eq, hz]
  have hprod : (i, j) = z ↔ i = z.1 ∧ j = z.2 := by
    rw [Prod.ext_iff]
  by_cases hi : i = z.1
  · subst i
    by_cases hj : j = z.2
    · subst j
      have h3 : c.reindex.symm z = ⟨0, hD⟩ := by rw [hz]; simp
      simp [h3]
    · have h3 : ¬ c.reindex.symm (z.1, j) = ⟨0, hD⟩ :=
        fun h => hj ((hiff.trans hprod).mp h).2
      simp [hj, h3]
  · by_cases hj : j = z.2
    · subst j
      have h3 : ¬ c.reindex.symm (i, z.2) = ⟨0, hD⟩ :=
        fun h => hi ((hiff.trans hprod).mp h).1
      simp [hi, h3]
    · have h3 : ¬ c.reindex.symm (i, j) = ⟨0, hD⟩ :=
        fun h => hi ((hiff.trans hprod).mp h).1
      simp [hi, hj, h3]

lemma schmidtRank_basisState_le_one {D : ℕ} (c : BondCut D) (hD : 0 < D) :
    c.schmidtRank (basisState D hD) ≤ 1 := by
  rw [BondCut.schmidtRank, schmidtMatrix_basisState c hD]
  exact Matrix.rank_vecMulVec_le _ _

lemma basisState_isBondDimLE {D : ℕ} (G : MPSGeometry D) {M : ℕ} (hD : 0 < D)
    (hM : 1 ≤ M) :
    G.IsBondDimLE M (basisState D hD) := by
  refine ⟨normSq_basisState D hD, fun k => ?_⟩
  exact le_trans (schmidtRank_basisState_le_one (G.cuts k) hD) hM

lemma energySet_nonempty {D : ℕ} (sys : FiniteHamiltonian D) (G : MPSGeometry D)
    {M : ℕ} (hM : 1 ≤ M) :
    (energySet sys G M).Nonempty := by
  refine ⟨expectation sys.H (basisState D sys.dim_pos), ?_⟩
  exact ⟨basisState D sys.dim_pos, basisState_isBondDimLE G sys.dim_pos hM, rfl⟩

lemma energySet_bddBelow {D : ℕ} (sys : FiniteHamiltonian D) (G : MPSGeometry D)
    (M : ℕ) :
    BddBelow (energySet sys G M) := by
  refine ⟨sys.groundEnergy, ?_⟩
  rintro e ⟨ψ, hψ, rfl⟩
  exact sys.ground_le ψ hψ.1

/-- Variational upper bound: every normalized bond-dimension-`M` matrix product
    state has energy at least the exact ground-state energy, hence the manifold
    minimum satisfies `E_0 ≤ E_M`. -/
theorem variational_upper_bound {D : ℕ} (sys : FiniteHamiltonian D) (G : MPSGeometry D)
    {M : ℕ} (hM : 1 ≤ M) :
    sys.groundEnergy ≤ manifoldEnergy sys G M := by
  unfold manifoldEnergy
  refine le_csInf (energySet_nonempty sys G hM) ?_
  rintro e ⟨ψ, hψ, rfl⟩
  exact sys.ground_le ψ hψ.1

/-- Enlarging the bond dimension cannot increase the variational minimum:
    zero-padding unused Schmidt channels embeds `M_{M₁}` into `M_{M₂}`,
    hence `E_{M₂} ≤ E_{M₁}` whenever `M₁ ≤ M₂`. -/
theorem manifoldEnergy_antitone {D : ℕ} (sys : FiniteHamiltonian D) (G : MPSGeometry D)
    {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hle : M₁ ≤ M₂) :
    manifoldEnergy sys G M₂ ≤ manifoldEnergy sys G M₁ := by
  unfold manifoldEnergy
  refine csInf_le_csInf ?bdd ?nonempty ?subset
  · exact energySet_bddBelow sys G M₂
  · exact energySet_nonempty sys G hM₁
  · rintro e ⟨ψ, hψ, rfl⟩
    refine ⟨ψ, ?_, rfl⟩
    exact ⟨hψ.1, fun k => le_trans (hψ.2 k) hle⟩

/-- Exact recovery: if the exact ground state has maximum Schmidt rank
    `r_max ≤ M` over all bipartition cuts, then the exact ground state belongs
    to the bond-dimension-`M` manifold and `E_M = E_0`. -/
theorem exact_recovery_of_maxSchmidtRank_le {D : ℕ} (sys : FiniteHamiltonian D)
    (G : MPSGeometry D) {M : ℕ} (hr : G.maxSchmidtRank sys.groundState ≤ M) :
    manifoldEnergy sys G M = sys.groundEnergy := by
  have hmem : sys.groundEnergy ∈ energySet sys G M := by
    refine ⟨sys.groundState, ?_, sys.groundState_expectation.symm⟩
    exact (G.isBondDimLE_iff_maxSchmidtRank_le M sys.groundState).mpr
      ⟨sys.groundState_normalized, hr⟩
  have hle : manifoldEnergy sys G M ≤ sys.groundEnergy := by
    unfold manifoldEnergy
    exact csInf_le (energySet_bddBelow sys G M) hmem
  have hge : sys.groundEnergy ≤ manifoldEnergy sys G M := by
    unfold manifoldEnergy
    refine le_csInf ⟨sys.groundEnergy, hmem⟩ ?_
    rintro e ⟨ψ, hψ, rfl⟩
    exact sys.ground_le ψ hψ.1
  exact le_antisymm hle hge

/-- Cut-wise form of exact recovery: a uniform bound `r` on every bipartition
    Schmidt rank of the exact ground state with `r ≤ M` yields `E_M = E_0`. -/
theorem exact_recovery_of_cutRank_bound {D : ℕ} (sys : FiniteHamiltonian D)
    (G : MPSGeometry D) {r M : ℕ}
    (hr : ∀ k : Fin G.numCuts, (G.cuts k).schmidtRank sys.groundState ≤ r)
    (hM : r ≤ M) :
    manifoldEnergy sys G M = sys.groundEnergy := by
  apply exact_recovery_of_maxSchmidtRank_le sys G
  unfold MPSGeometry.maxSchmidtRank
  calc
    Finset.univ.sup (fun k : Fin G.numCuts => (G.cuts k).schmidtRank sys.groundState)
        ≤ r := Finset.sup_le (fun k _ => hr k)
    _ ≤ M := hM

end MPS
