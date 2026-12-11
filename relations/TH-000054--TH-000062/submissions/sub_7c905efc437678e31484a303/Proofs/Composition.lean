/-
  ChemRelation — Proofs/Composition.lean
  The general composition: an LCAO model that satisfies the bridge premises BP-S and BP-NORM
  carries a Mulliken population model; the accepted conservation identities of the right hold,
  the conserved electron number is the total of the LCAO filling table, and the left theory's
  bond order and bonding criterion are expressions in that conserved number.

  【中文】一般情形的条件组合：满足桥前提 BP-S 与 BP-NORM 的 LCAO 模型携带一个 Mulliken 布居模型；
  右端已接受的守恒恒等式成立，守恒电子数等于 LCAO 填充表的总电子数，左端的键级与成键判据都可写成
  这个守恒电子数的表达式。
-/
import Definitions

open scoped BigOperators

namespace ChemRelation

open Finset

variable {n m : ℕ} {Atom : Type*} [Fintype Atom] [DecidableEq Atom]

-- The two indices of `Fin 2` are distinct; used to evaluate the two-AO witnesses.
theorem fin2_one_ne_zero : (1 : Fin 2) ≠ 0 := by decide

-- The two indices of `Fin 2` are distinct; used to evaluate the two-AO witnesses.
theorem fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by decide

/-- The three kinds partition the filling table: the electron counts of the bonding,
antibonding and nonbonding orbitals add up to the total number of electrons in the table. -/
theorem kind_partition_nat {m : ℕ} (labels : Fin m → LCAO.Kind) (slots : Fin m → Bool → Bool) :
    LCAO.electrons labels slots .bonding + LCAO.electrons labels slots .antibonding +
        LCAO.electrons labels slots .nonbonding = ∑ i, LCAO.occupation (slots i) := by
  unfold LCAO.electrons
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  cases labels i <;> simp

/-- Real form of `ChemRelation.kind_partition_nat`. -/
theorem kind_partition {m : ℕ} (labels : Fin m → LCAO.Kind) (slots : Fin m → Bool → Bool) :
    bondingElectrons labels slots + antibondingElectrons labels slots +
        nonbondingElectrons labels slots = ∑ i, (LCAO.occupation (slots i) : ℝ) := by
  simp only [bondingElectrons, antibondingElectrons, nonbondingElectrons]
  have h := kind_partition_nat labels slots
  norm_cast at h ⊢

/-- Left theory: the orbitals of the model are stationary points of the LCAO residual, by the
accepted `LCAO.stationary_iff_secular`. -/
theorem stationary_of_secular (L : LCAOModel n m Atom) :
    ∀ i, LCAO.Stationary (LCAO.residual L.H L.S (L.energy i) (fun μ => L.coeff μ i)) :=
  fun i => (LCAO.stationary_iff_secular L.H L.S (L.energy i) (fun μ => L.coeff μ i)).2 (L.secular i)

/-- Right theory: the four accepted conservation identities hold for the LCAO data, by the
accepted `Mulliken.PopulationModel.mullikenConservation`. -/
theorem toMulliken_conservation (L : LCAOModel n m Atom) :
    (∀ μ, (toMulliken L).grossPopulationBasis μ = (toMulliken L).psDiagonal μ) ∧
    (∑ μ, (toMulliken L).grossPopulationBasis μ = (toMulliken L).electronNumber) ∧
    (∑ A, (toMulliken L).atomPopulation A = (toMulliken L).electronNumber) ∧
    (∑ A, (toMulliken L).netCharge A =
      (toMulliken L).totalNuclearCharge - (toMulliken L).electronNumber) :=
  (toMulliken L).mullikenConservation

/-- The conserved Mulliken electron number is the total of the LCAO filling table. -/
theorem toMulliken_electronNumber (L : LCAOModel n m Atom) :
    (toMulliken L).electronNumber =
      bondingElectrons L.labels L.slots + antibondingElectrons L.labels L.slots +
        nonbondingElectrons L.labels L.slots :=
  (kind_partition L.labels L.slots).symm

/-- Right theory's totals in terms of the LCAO table: total gross population, total atomic
population and total net charge, using the accepted
`Mulliken.PopulationModel.mullikenConservation`. -/
theorem toMulliken_totals (L : LCAOModel n m Atom) :
    (toMulliken L).totalGrossPopulation = (toMulliken L).electronNumber ∧
    (toMulliken L).totalAtomPopulation = (toMulliken L).electronNumber ∧
    (toMulliken L).totalNetCharge = (toMulliken L).totalNuclearCharge - (toMulliken L).electronNumber := by
  exact ⟨(toMulliken_conservation L).2.1, (toMulliken_conservation L).2.2.1,
    (toMulliken_conservation L).2.2.2⟩

/-- The Mulliken occupations of the LCAO model obey the accepted Pauli bound `LCAO.pauli`. -/
theorem toMulliken_pauli (L : LCAOModel n m Atom) (i : Fin m) : (toMulliken L).occ i ≤ 2 :=
  Nat.cast_le.mpr (LCAO.pauli (L.slots i)).1

/-- The bond order in terms of the conserved electron number $N=n_b+n_a+n_{nb}$:
$BO=n_b+\\frac12n_{nb}-\\frac12N$. -/
theorem bondOrder_eq_total (L : LCAOModel n m Atom) :
    (bondOrderOf L.labels L.slots).val =
      bondingElectrons L.labels L.slots + nonbondingElectrons L.labels L.slots / 2 -
        (toMulliken L).electronNumber / 2 := by
  have h := toMulliken_electronNumber L
  have hv : (bondOrderOf L.labels L.slots).val =
      (((LCAO.electrons L.labels L.slots .bonding : ℕ) : ℝ) -
        ((LCAO.electrons L.labels L.slots .antibonding : ℕ) : ℝ)) / 2 := rfl
  simp only [bondingElectrons, antibondingElectrons, nonbondingElectrons] at h ⊢
  rw [hv]
  linarith

/-- The accepted bonding criterion `LCAO.positive_iff` read as a statement about the conserved
electron number: $BO>0\\iff N<2n_b+n_{nb}$. -/
theorem positive_iff_total (L : LCAOModel n m Atom) :
    0 < (bondOrderOf L.labels L.slots).val ↔
      (toMulliken L).electronNumber <
        2 * bondingElectrons L.labels L.slots + nonbondingElectrons L.labels L.slots := by
  have h := toMulliken_electronNumber L
  simp only [bondingElectrons, antibondingElectrons, nonbondingElectrons] at h ⊢
  unfold bondOrderOf
  rw [LCAO.positive_iff, ← Nat.cast_lt (α := ℝ)]
  constructor <;> intro hlt <;> linarith

end ChemRelation
