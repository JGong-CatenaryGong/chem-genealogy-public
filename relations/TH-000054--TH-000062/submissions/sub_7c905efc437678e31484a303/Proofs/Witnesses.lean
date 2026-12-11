/-
  ChemRelation — Proofs/Witnesses.lean
  The concrete numbers of the three witnesses of `Definitions.lean`.

  【中文】`Definitions.lean` 中三个具体见证的数值。

  * `h2Model`: the H₂ minimal model — bond order $1$, electron number $2$, gross atomic
    populations $1$ and $1$, net charges $0$ and $0$, $(PS)_{01}=1$, overlap population
    $7/16$;
  * `he2Model`: the He₂ minimal model — bond order $0$, net charges $0$ and $0$, overlap
    population $-49/144$;
  * `asymModel`: the asymmetric model with the filling table of the H₂ model — bond order $1$,
    gross atomic populations $18/25$ and $32/25$, net charges $7/25$ and $-7/25$;
  * the relabelled H₂ model — bond order $-1$.
-/
import Proofs.Boundary

open scoped BigOperators

namespace ChemRelation

open Finset

/-- With the identity atom assignment, the atomic population is the gross population of the
single atomic orbital of the atom. -/
theorem atomPopulationOf_id (N : Fin 2 → ℝ) (i : Fin 2) :
    Mulliken.atomPopulationOf id N i = N i := by
  unfold Mulliken.atomPopulationOf
  have h : (Finset.univ.filter (fun μ => (id : Fin 2 → Fin 2) μ = i)) = {i} := by
    ext μ
    simp
  rw [h]
  simp

/-- Gross atomic populations of the asymmetric witness: $18/25$ and $32/25$ (the accepted
identity `Mulliken.psDiagonalOf_eq_grossPopulationBasisOf` reduces the card formula to the
density-matrix contraction). -/
theorem gross_asym (i : Fin 2) :
    Mulliken.grossPopulationBasisOf asymCoeff (occupations h2Slots) asymS i =
      (if i = 0 then 18 / 25 else 32 / 25) := by
  rw [← Mulliken.psDiagonalOf_eq_grossPopulationBasisOf asymCoeff (occupations h2Slots) asymS
    asymS_symm (fun μ => by simp [asymS])]
  fin_cases i
  · norm_num [Mulliken.psDiagonalOf, Mulliken.densityMatrixOf, Fin.sum_univ_two, asymS, asymCoeff,
      h2Slots, bothSlots, noSlots, occupations, occOf, LCAO.occupation, reduceIte,
      fin2_one_ne_zero, fin2_zero_ne_one]
  · norm_num [Mulliken.psDiagonalOf, Mulliken.densityMatrixOf, Fin.sum_univ_two, asymS, asymCoeff,
      h2Slots, bothSlots, noSlots, occupations, occOf, LCAO.occupation, reduceIte,
      fin2_one_ne_zero, fin2_zero_ne_one]


/-! ### The H₂ minimal model / H₂ 最小模型 -/

theorem h2_bondOrder : (bondOrderOf diatomicLabels h2Slots).val = 1 := by
  norm_num [bondOrderOf, LCAO.electrons, diatomicLabels, Fin.sum_univ_two, h2Slots, bothSlots, noSlots,
    LCAO.occupation, LCAO.bondOrder, ChemLean.Kernel.Quantity.ofReal]

theorem h2_bondOrder' :
    (bondOrderOf (toLCAO h2Model).labels (toLCAO h2Model).slots).val = 1 :=
  h2_bondOrder

theorem h2_electronNumber : (toMulliken (toLCAO h2Model)).electronNumber = 2 := by
  norm_num [Mulliken.PopulationModel.electronNumber, Fin.sum_univ_two, toMulliken, Mulliken.ofData,
    toLCAO, h2Model, h2Slots, bothSlots, noSlots, occupations, occOf, LCAO.occupation]

theorem h2_atomPopulation (i : Fin 2) : (toMulliken (toLCAO h2Model)).atomPopulation i = 1 := by
  have h := (diatomic_atoms h2Model i).1
  rw [h2_electronNumber] at h
  norm_num [h2Model] at h ⊢
  exact h

theorem h2_netCharge (i : Fin 2) : (toMulliken (toLCAO h2Model)).netCharge i = 0 := by
  have h := (diatomic_atoms h2Model i).2
  rw [h2_electronNumber] at h
  norm_num [h2Model] at h ⊢
  exact h

/-- In the H₂ model the bond order equals the off-diagonal Mulliken contraction: both are $1$. -/
theorem h2_psOffDiagonal : psOffDiagonalOf h2Model.coeff (occupations h2Model.slots) (symS h2Model.s) = 1 := by
  norm_num [psOffDiagonalOf, Mulliken.densityMatrixOf, Fin.sum_univ_two, symS, reduceIte,
    fin2_one_ne_zero, fin2_zero_ne_one, h2Model, h2Coeff, h2Slots, bothSlots, noSlots, occupations, occOf,
    LCAO.occupation]

theorem h2_overlapPopulation :
    overlapPopulationOf h2Model.coeff (occupations h2Model.slots) (symS h2Model.s) = 7 / 16 := by
  norm_num [overlapPopulationOf, Mulliken.densityMatrixOf, Fin.sum_univ_two, symS, reduceIte,
    fin2_one_ne_zero, fin2_zero_ne_one, h2Model, h2Coeff, h2Slots, bothSlots, noSlots, occupations, occOf,
    LCAO.occupation]

/-- The relabelled H₂ model: the antibonding orbital doubly occupied, the bonding orbital
empty; bond order $-1$, and the same Mulliken model. -/
theorem swapped_h2_bondOrder :
    (bondOrderOf (swapLabels (toLCAO h2Model)).labels h2Slots).val = -1 := by
  norm_num [bondOrderOf, LCAO.electrons, toLCAO, swapLabels, Fin.sum_univ_two, h2Slots, bothSlots,
    noSlots, LCAO.occupation, LCAO.bondOrder, ChemLean.Kernel.Quantity.ofReal, diatomicLabels,
    swapKind]

theorem swapped_h2_toMulliken :
    toMulliken (swapLabels (toLCAO h2Model)) = toMulliken (toLCAO h2Model) :=
  toMulliken_swapLabels _

/-! ### The He₂ minimal model / He₂ 最小模型 -/

theorem he2_bondOrder : (bondOrderOf diatomicLabels he2Model.slots).val = 0 := by
  norm_num [bondOrderOf, LCAO.electrons, diatomicLabels, Fin.sum_univ_two, he2Model, bothSlots,
    LCAO.occupation, LCAO.bondOrder, ChemLean.Kernel.Quantity.ofReal]

theorem he2_bondOrder' :
    (bondOrderOf (toLCAO he2Model).labels (toLCAO he2Model).slots).val = 0 :=
  he2_bondOrder

theorem he2_electronNumber : (toMulliken (toLCAO he2Model)).electronNumber = 4 := by
  norm_num [Mulliken.PopulationModel.electronNumber, Fin.sum_univ_two, toMulliken, Mulliken.ofData,
    toLCAO, he2Model, h2Model, bothSlots, occupations, occOf, LCAO.occupation]

theorem he2_atomPopulation (i : Fin 2) : (toMulliken (toLCAO he2Model)).atomPopulation i = 2 := by
  have h := (diatomic_atoms he2Model i).1
  rw [he2_electronNumber] at h
  norm_num [he2Model, h2Model] at h ⊢
  exact h

theorem he2_netCharge (i : Fin 2) : (toMulliken (toLCAO he2Model)).netCharge i = 0 := by
  have h := (diatomic_atoms he2Model i).2
  rw [he2_electronNumber] at h
  norm_num [he2Model, h2Model] at h ⊢
  exact h

/-- Zero bond order, but a negative Mulliken overlap population: $-49/144$. -/
theorem he2_overlapPopulation :
    overlapPopulationOf he2Model.coeff (occupations he2Model.slots) (symS he2Model.s) = -49 / 144 := by
  norm_num [overlapPopulationOf, Mulliken.densityMatrixOf, Fin.sum_univ_two, symS, reduceIte,
    fin2_one_ne_zero, fin2_zero_ne_one, he2Model, h2Model, h2Coeff, bothSlots, occupations, occOf,
    LCAO.occupation]

/-! ### The asymmetric witness / 非对称见证 -/

theorem asym_bondOrder : (bondOrderOf asymModel.labels asymModel.slots).val = 1 := by
  norm_num [bondOrderOf, LCAO.electrons, asymModel, diatomicLabels, Fin.sum_univ_two, h2Slots,
    bothSlots, noSlots, LCAO.occupation, LCAO.bondOrder, ChemLean.Kernel.Quantity.ofReal]

theorem asym_atomPopulation (i : Fin 2) :
    (toMulliken asymModel).atomPopulation i = (if i = 0 then 18 / 25 else 32 / 25) := by
  change Mulliken.atomPopulationOf id (Mulliken.grossPopulationBasisOf asymCoeff (occupations h2Slots) asymS) i = _
  rw [atomPopulationOf_id]
  exact gross_asym i

theorem asym_netCharge (i : Fin 2) :
    (toMulliken asymModel).netCharge i = (if i = 0 then 7 / 25 else -7 / 25) := by
  change Mulliken.netChargeOf (fun _ => (1 : ℝ))
    (Mulliken.atomPopulationOf id (Mulliken.grossPopulationBasisOf asymCoeff (occupations h2Slots) asymS)) i = _
  unfold Mulliken.netChargeOf
  rw [atomPopulationOf_id, gross_asym i]
  split_ifs <;> norm_num

end ChemRelation
