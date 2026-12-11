/-
  ChemRelation — Proofs/Boundary.lean
  The exclusion points: facts that delimit the composition and show that the relation is not an
  equivalence.

  【中文】排除点：界定条件组合范围的事实，说明该关系不是等价关系。

  1. The left theory's secular equation is homogeneous over any commutative ring
     (`secular_smul`, `stationary_smul`), so it cannot fix the scale of a solution and cannot
     supply the bridge premise BP-NORM; the unnormalized symmetric orbital $(1,1)$ still solves
     the secular equation while the Mulliken total gross population of two electrons is
     $128/25$ instead of $2$ (`unnormalized_secular`, `unnormalized_total`).
  2. The Mulliken model does not depend on the bonding/antibonding labels
     (`toMulliken_swapLabels`); exchanging them changes the sign of the bond order
     (`bondOrder_swapLabels`).
-/
import Proofs.Regime

open scoped BigOperators

namespace ChemRelation

open Finset

universe v

variable {n m : ℕ} {Atom : Type*} [Fintype Atom] [DecidableEq Atom]

/-- **The left theory's secular equation is homogeneous** over any commutative ring: a scalar
multiple of a solution is a solution. -/
theorem secular_smul {K : Type v} [CommRing K] {k : ℕ} (H S : Fin k → Fin k → K) (E : K)
    (c : Fin k → K) (r : K) (h : LCAO.Secular H S E c) :
    LCAO.Secular H S E (fun μ => r * c μ) := by
  intro μ
  have hμ := h μ
  simp only [LCAO.residual] at hμ ⊢
  calc
    (∑ ν, (H μ ν - E * S μ ν) * (r * c ν)) = r * ∑ ν, (H μ ν - E * S μ ν) * c ν := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro ν _
      ring
    _ = 0 := by rw [hμ, mul_zero]

/-- Homogeneity in the stationary form of the accepted `LCAO.stationary_iff_secular`. -/
theorem stationary_smul {K : Type v} [CommRing K] {k : ℕ} (H S : Fin k → Fin k → K) (E : K)
    (c : Fin k → K) (r : K) (h : LCAO.Stationary (LCAO.residual H S E c)) :
    LCAO.Stationary (LCAO.residual H S E (fun μ => r * c μ)) :=
  (LCAO.stationary_iff_secular H S E (fun μ => r * c μ)).2
    (secular_smul H S E c r ((LCAO.stationary_iff_secular H S E c).1 h))

/-- The unnormalized symmetric orbital $(1,1)$ solves the same secular equation as the
normalized orbital $(\tfrac58,\tfrac58)$ of the H₂ model. -/
theorem unnormalized_secular :
    LCAO.Secular (symH (-1) (-1 / 2)) (symS (7 / 25)) (h2Energy 0) (fun _ => (1 : ℝ)) := by
  have h := secular_smul (symH (-1) (-1 / 2)) (symS (7 / 25)) (h2Energy 0)
    (fun μ => h2Coeff μ 0) (8 / 5) h2SecularB
  have heq : (fun μ => (8 / 5 : ℝ) * h2Coeff μ 0) = fun _ => (1 : ℝ) := by
    funext μ
    simp [h2Coeff]
  rw [heq] at h
  exact h

/-- With the unnormalized orbital the Mulliken gross population of two electrons is $128/25$,
not $2$: without BP-NORM the accepted conservation identity fails although the orbital solves
the left theory's secular equation. -/
theorem unnormalized_total :
    (∑ μ, Mulliken.grossPopulationBasisOf (fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ))
        (fun (_ : Fin 1) => (2 : ℝ)) (symS (7 / 25)) μ) = 128 / 25 := by
  have conv : ∀ μ : Fin 2,
      Mulliken.grossPopulationBasisOf (fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ))
          (fun (_ : Fin 1) => (2 : ℝ)) (symS (7 / 25)) μ =
      Mulliken.psDiagonalOf (fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ))
          (fun (_ : Fin 1) => (2 : ℝ)) (symS (7 / 25)) μ := by
    intro μ
    exact (Mulliken.psDiagonalOf_eq_grossPopulationBasisOf (fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ))
      (fun (_ : Fin 1) => (2 : ℝ)) (symS (7 / 25)) (symS_symm _) (symS_diag _) μ).symm
  rw [show (∑ μ, Mulliken.grossPopulationBasisOf (fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ))
        (fun (_ : Fin 1) => (2 : ℝ)) (symS (7 / 25)) μ) =
      ∑ μ, Mulliken.psDiagonalOf (fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ)) (fun (_ : Fin 1) => (2 : ℝ))
        (symS (7 / 25)) μ from Finset.sum_congr rfl (fun μ _ => conv μ)]
  simp only [Mulliken.psDiagonalOf, Mulliken.densityMatrixOf, Fin.sum_univ_two, symS, reduceIte,
    fin2_one_ne_zero, fin2_zero_ne_one]
  norm_num

/-- Exchanging the bonding and antibonding labels exchanges the electron counts of these two
kinds and leaves the nonbonding count unchanged. -/
theorem electrons_swapKind {m : ℕ} (labels : Fin m → LCAO.Kind) (slots : Fin m → Bool → Bool)
    (k : LCAO.Kind) :
    LCAO.electrons (fun i => swapKind (labels i)) slots k = LCAO.electrons labels slots (swapKind k) := by
  unfold LCAO.electrons
  refine Finset.sum_congr rfl ?_
  intro i _
  cases hl : labels i <;> cases k <;> simp [hl, swapKind]

/-- **The Mulliken model forgets the labels**: the population model built from the relabelled
LCAO data is the same population model. -/
theorem toMulliken_swapLabels (L : LCAOModel n m Atom) : toMulliken (swapLabels L) = toMulliken L :=
  rfl

/-- Under the exchanged labels the bond order changes sign. -/
theorem bondOrder_swapLabels (L : LCAOModel n m Atom) :
    (bondOrderOf (swapLabels L).labels L.slots).val = -(bondOrderOf L.labels L.slots).val := by
  have e1 := electrons_swapKind L.labels L.slots .bonding
  have e2 := electrons_swapKind L.labels L.slots .antibonding
  have e3 := electrons_swapKind L.labels L.slots .nonbonding
  change (((LCAO.electrons (fun i => swapKind (L.labels i)) L.slots .bonding : ℕ) : ℝ) -
      ((LCAO.electrons (fun i => swapKind (L.labels i)) L.slots .antibonding : ℕ) : ℝ)) / 2 =
    -((((LCAO.electrons L.labels L.slots .bonding : ℕ) : ℝ) -
      ((LCAO.electrons L.labels L.slots .antibonding : ℕ) : ℝ)) / 2)
  rw [e1, e2]
  have hs : swapKind .bonding = .antibonding ∧ swapKind .antibonding = .bonding := by
    decide
  obtain ⟨h1, h2⟩ := hs
  rw [h1, h2]
  ring

/-- The conserved electron number read from the accepted charge identity
`Mulliken.PopulationModel.sum_netCharge_eq`. -/
theorem electronNumber_eq_charge (L : LCAOModel n m Atom) :
    (toMulliken L).electronNumber =
      (toMulliken L).totalNuclearCharge - (toMulliken L).totalNetCharge := by
  have h : (toMulliken L).totalNetCharge =
      (toMulliken L).totalNuclearCharge - (toMulliken L).electronNumber :=
    (toMulliken L).sum_netCharge_eq
  linarith

end ChemRelation
