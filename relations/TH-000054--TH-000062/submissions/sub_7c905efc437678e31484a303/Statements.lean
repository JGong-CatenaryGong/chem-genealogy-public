/-
  ChemRelation — main relation statements between

  * TH-000054 "LCAO Molecular-Orbital Theory and Bond Order" (`LCAO`), with the accepted
    results `LCAO.stationary_iff_secular`, `LCAO.pauli` and `LCAO.positive_iff`, and
  * TH-000062 "Mulliken Population Analysis" (`Mulliken`), with the accepted results
    `Mulliken.PopulationModel.mullikenConservation`,
    `Mulliken.psDiagonalOf_eq_grossPopulationBasisOf` and
    `Mulliken.PopulationModel.sum_netCharge_eq`.

  ## What is and is not claimed / 主张与不主张

  The strict relation is a **conditional composition** (`conditionalComposition`),
  not an implication, a model equivalence or a result equivalence.

  The Mulliken card starts from "real LCAO coefficients, orbital occupation numbers
  $n_i$ and overlap $S_{\\mu\\nu}$": its inputs are the objects of the LCAO card, the
  coefficients of the secular solutions, the Pauli occupations and the overlap matrix.
  Under the explicit bridge premises BP-S and BP-NORM (`ChemRelation.bridgePremise`)
  an LCAO model carries a Mulliken model (`ChemRelation.toMulliken`).

  1. **`ChemRelation.Result`** (general composition). For every LCAO model that satisfies
     the bridge premises: the orbitals are stationary points of the LCAO residual (the
     accepted `LCAO.stationary_iff_secular`); the four accepted Mulliken conservation
     identities hold; the conserved electron number equals the total of the LCAO filling
     table, $N=n_b+n_a+n_{nb}$; the Mulliken occupations obey the accepted Pauli bound;
     and the bond order is $n_b+\\tfrac12n_{nb}-\\tfrac12N$, so that the accepted
     criterion `BO > 0` (`LCAO.positive_iff`) reads $N<2n_b+n_{nb}$, i.e. a statement
     about Mulliken's conserved totals only.
  2. **`ChemRelation.DiatomicResult`** (regime). In the symmetric two-AO diatomic with the
     two regime premises BP-ORDER and BP-LOWER, the secular equation forces the
     labelled-bonding orbital to be symmetric and the labelled-antibonding one
     antisymmetric, and the bond order equals exactly the off-diagonal Mulliken contraction
     $(PS)_{01}$; the gross populations are $N/2$ on each atom and carry no bond-order
     information; the Mulliken overlap population is a different function of the
     occupations.
  3. **`ChemRelation.compatibility_boundary`** (exclusion points). The secular equation is
     homogeneous and cannot supply BP-NORM; the Mulliken model forgets the labels, so
     opposite bond orders share one Mulliken model; identical net charges come with
     different bond orders; an identical bond order comes with different net charges; a
     zero bond order comes with a negative overlap population.
  4. **`ChemRelation.Examples`**: a concrete non-empty witness with explicit numbers.
  5. **`ChemRelation.ResultExplicit`**: the unpacking twin of `ChemRelation.Result`, with
     every premise an explicit hypothesis.

  No claim is made that either theory implies the other, that the two model classes
  coincide, or that the two main theorems state the same result.

  严格关系是**条件组合**（`conditionalComposition`），不是蕴含、模型内等价或结果等价。
  在显式桥前提下 `ChemRelation.Result` 证明：LCAO 轨道是残差的驻点（承接
  `LCAO.stationary_iff_secular`）、已接受的四条 Mulliken 守恒恒等式成立、守恒电子数等于 LCAO
  填充表总数、Mulliken 占据数满足 Pauli 上界，以及键级 $=n_b+\\tfrac12n_{nb}-\\tfrac12N$，
  从而 `BO>0` 等价于 $N<2n_b+n_{nb}$。在对称双轨道机制中 `ChemRelation.DiatomicResult`
  证明键级恰等于 Mulliken 收缩的非对角元 $(PS)_{01}$。`ChemRelation.compatibility_boundary`
  给出排除点。不主张两理论相互蕴含、模型类重合或两条主定理表述同一结果。

  ## Layout / 模块布局

  * `Proofs/LeftInterface.lean` — TH-000054 accepted artifact (submission
    `sub_cc40a018ed4c4a8b0e17fe64`), namespace `LCAO`;
  * `Proofs/RightInterface.lean` — TH-000062 accepted artifact (submission
    `sub_943cb1993e47e7eb39df6b2f`), namespace `Mulliken`;
  * `Definitions.lean` — symbol mapping (`occOf`, `toMulliken`), bridge premises
    (`bridgePremise`), the model structures `LCAOModel` and `SymDiatomic`, and witness data;
  * `Proofs/Composition.lean` — the general composition;
  * `Proofs/Regime.lean` — the symmetric two-AO regime;
  * `Proofs/Boundary.lean` — the exclusion points;
  * `Proofs/Witnesses.lean` — the concrete numbers of the witnesses;
  * `Proofs.lean` — aggregate proof module;
  * `Statements.lean` — this file;
  * `Theory.lean` — root module with the axiom audit.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs

open scoped BigOperators

namespace ChemRelation

open Finset

universe u

variable {n m : ℕ} {Atom : Type*} [Fintype Atom] [DecidableEq Atom]

/-- The conclusion of the main declaration `ChemRelation.Result`, as a proposition on an LCAO
model, so that it can be used as a conjunct of other statements. -/
def CompositionConclusion (L : LCAOModel n m Atom) : Prop :=
    (∀ i, LCAO.Stationary (LCAO.residual L.H L.S (L.energy i) (fun μ => L.coeff μ i))) ∧
    (∀ μ, (toMulliken L).grossPopulationBasis μ = (toMulliken L).psDiagonal μ) ∧
    (∑ μ, (toMulliken L).grossPopulationBasis μ = (toMulliken L).electronNumber) ∧
    (∑ A, (toMulliken L).atomPopulation A = (toMulliken L).electronNumber) ∧
    (∑ A, (toMulliken L).netCharge A =
      (toMulliken L).totalNuclearCharge - (toMulliken L).electronNumber) ∧
    ((toMulliken L).electronNumber =
      bondingElectrons L.labels L.slots + antibondingElectrons L.labels L.slots +
        nonbondingElectrons L.labels L.slots) ∧
    (∀ i, (toMulliken L).occ i ≤ 2) ∧
    ((bondOrderOf L.labels L.slots).val =
      bondingElectrons L.labels L.slots + nonbondingElectrons L.labels L.slots / 2 -
        (toMulliken L).electronNumber / 2) ∧
    (0 < (bondOrderOf L.labels L.slots).val ↔
      (toMulliken L).electronNumber <
        2 * bondingElectrons L.labels L.slots + nonbondingElectrons L.labels L.slots) ∧
    (0 < (bondOrderOf L.labels L.slots).val ↔
      (toMulliken L).totalNuclearCharge - (toMulliken L).totalNetCharge <
        2 * bondingElectrons L.labels L.slots + nonbondingElectrons L.labels L.slots) ∧
    ((toMulliken L).totalNuclearCharge - 2 * bondingElectrons L.labels L.slots -
        nonbondingElectrons L.labels L.slots < (toMulliken L).totalNetCharge ↔
      0 < (bondOrderOf L.labels L.slots).val)

/-- **主声明。条件组合：一般情形。** Let `L` be an LCAO model whose orbitals solve the left
theory's secular equation and whose data satisfy the bridge premises BP-S and BP-NORM.

1. every orbital is a stationary point of the LCAO residual (accepted
   `LCAO.stationary_iff_secular`);
2. the four accepted Mulliken conservation identities hold for `ChemRelation.toMulliken L`
   (accepted `Mulliken.PopulationModel.mullikenConservation`);
3. the conserved electron number is the total of the LCAO filling table,
   $N=n_b+n_a+n_{nb}$;
4. the Mulliken occupations obey the accepted Pauli bound (`LCAO.pauli`);
5. the bond order is $n_b+\\tfrac12n_{nb}-\\tfrac12N$;
6. the accepted bonding criterion (accepted `LCAO.positive_iff`) is a statement about
   Mulliken's conserved totals: $N<2n_b+n_{nb}$, or $\\sum_AZ_A-\\sum_AQ_A<2n_b+n_{nb}$,
   or $\\sum_AZ_A-2n_b-n_{nb}<\\sum_AQ_A$. -/
theorem Result (L : LCAOModel n m Atom) :
    (∀ i, LCAO.Stationary (LCAO.residual L.H L.S (L.energy i) (fun μ => L.coeff μ i))) ∧
    (∀ μ, (toMulliken L).grossPopulationBasis μ = (toMulliken L).psDiagonal μ) ∧
    (∑ μ, (toMulliken L).grossPopulationBasis μ = (toMulliken L).electronNumber) ∧
    (∑ A, (toMulliken L).atomPopulation A = (toMulliken L).electronNumber) ∧
    (∑ A, (toMulliken L).netCharge A =
      (toMulliken L).totalNuclearCharge - (toMulliken L).electronNumber) ∧
    ((toMulliken L).electronNumber =
      bondingElectrons L.labels L.slots + antibondingElectrons L.labels L.slots +
        nonbondingElectrons L.labels L.slots) ∧
    (∀ i, (toMulliken L).occ i ≤ 2) ∧
    ((bondOrderOf L.labels L.slots).val =
      bondingElectrons L.labels L.slots + nonbondingElectrons L.labels L.slots / 2 -
        (toMulliken L).electronNumber / 2) ∧
    (0 < (bondOrderOf L.labels L.slots).val ↔
      (toMulliken L).electronNumber <
        2 * bondingElectrons L.labels L.slots + nonbondingElectrons L.labels L.slots) ∧
    (0 < (bondOrderOf L.labels L.slots).val ↔
      (toMulliken L).totalNuclearCharge - (toMulliken L).totalNetCharge <
        2 * bondingElectrons L.labels L.slots + nonbondingElectrons L.labels L.slots) ∧
    ((toMulliken L).totalNuclearCharge - 2 * bondingElectrons L.labels L.slots -
        nonbondingElectrons L.labels L.slots < (toMulliken L).totalNetCharge ↔
      0 < (bondOrderOf L.labels L.slots).val) := by
  have hc := toMulliken_conservation L
  refine ⟨stationary_of_secular L, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, toMulliken_electronNumber L,
    toMulliken_pauli L, bondOrder_eq_total L, positive_iff_total L, ?_, ?_⟩
  · have h := positive_iff_total L
    rw [electronNumber_eq_charge L] at h
    exact h
  · have h := positive_iff_total L
    rw [electronNumber_eq_charge L] at h
    constructor
    · intro hlt
      exact h.mpr (by linarith)
    · intro hlt
      have hlt' := h.mp hlt
      linarith

/-- **解包定理。** The same conclusion stated on raw data, with every premise an explicit
hypothesis: the secular equations of the left theory and the bridge premises BP-S and BP-NORM. -/
theorem ResultExplicit (H S : Fin n → Fin n → ℝ) (energy : Fin m → ℝ) (coeff : Fin n → Fin m → ℝ)
    (labels : Fin m → LCAO.Kind) (slots : Fin m → Bool → Bool) (atomOf : Fin n → Atom)
    (Z : Atom → ℝ) (hsecular : ∀ i, LCAO.Secular H S (energy i) (fun μ => coeff μ i))
    (hbridge : bridgePremise S coeff) :
    (∀ i, LCAO.Stationary (LCAO.residual H S (energy i) (fun μ => coeff μ i))) ∧
    (∀ μ, Mulliken.grossPopulationBasisOf coeff (occupations slots) S μ =
      Mulliken.psDiagonalOf coeff (occupations slots) S μ) ∧
    ((∑ μ, Mulliken.grossPopulationBasisOf coeff (occupations slots) S μ) = ∑ i, occupations slots i) ∧
    ((∑ A, Mulliken.atomPopulationOf atomOf
        (Mulliken.grossPopulationBasisOf coeff (occupations slots) S) A) = ∑ i, occupations slots i) ∧
    ((∑ A, Mulliken.netChargeOf Z
        (Mulliken.atomPopulationOf atomOf (Mulliken.grossPopulationBasisOf coeff (occupations slots) S)) A) =
      (∑ A, Z A) - ∑ i, occupations slots i) ∧
    (∑ i, occupations slots i =
      bondingElectrons labels slots + antibondingElectrons labels slots +
        nonbondingElectrons labels slots) ∧
    (∀ i, occupations slots i ≤ 2) ∧
    ((bondOrderOf labels slots).val =
      bondingElectrons labels slots + nonbondingElectrons labels slots / 2 -
        (∑ i, occupations slots i) / 2) ∧
    (0 < (bondOrderOf labels slots).val ↔
      ∑ i, occupations slots i < 2 * bondingElectrons labels slots + nonbondingElectrons labels slots) ∧
    (0 < (bondOrderOf labels slots).val ↔
      (∑ A, Z A) -
          (∑ A, Mulliken.netChargeOf Z
            (Mulliken.atomPopulationOf atomOf (Mulliken.grossPopulationBasisOf coeff (occupations slots) S)) A) <
        2 * bondingElectrons labels slots + nonbondingElectrons labels slots) := by
  have h := Result ⟨H, S, energy, coeff, labels, slots, atomOf, Z, hsecular, hbridge⟩
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

/-- The conclusion of `ChemRelation.Result` as a proposition on the model. -/
theorem result_conclusion (L : LCAOModel n m Atom) : CompositionConclusion L :=
  Result L

/-- The conclusion of `ChemRelation.DiatomicResult`, as a proposition on a symmetric
diatomic, so that it can be used as a conjunct of other statements. -/
def DiatomicConclusion (D : SymDiatomic Atom) : Prop :=
    ((∀ μ, D.coeff μ 0 = D.coeff 0 0) ∧ D.coeff 1 1 = -D.coeff 0 1) ∧
    ((bondOrderOf diatomicLabels D.slots).val =
      psOffDiagonalOf D.coeff (occupations D.slots) (symS D.s)) ∧
    (∀ μ, Mulliken.grossPopulationBasisOf D.coeff (occupations D.slots) (symS D.s) μ =
      (toMulliken (toLCAO D)).electronNumber / 2) ∧
    (∀ i : Fin 2,
      (toMulliken (toLCAO D)).atomPopulation (D.atomOf i) = (toMulliken (toLCAO D)).electronNumber / 2 ∧
      (toMulliken (toLCAO D)).netCharge (D.atomOf i) =
        D.nuclearCharge (D.atomOf i) - (toMulliken (toLCAO D)).electronNumber / 2) ∧
    (overlapPopulationOf D.coeff (occupations D.slots) (symS D.s) =
      D.s * occOf (D.slots 0) / (1 + D.s) - D.s * occOf (D.slots 1) / (1 - D.s)) ∧
    CompositionConclusion (toLCAO D)

/-- **机制。对称双原子。** Let `D` be a symmetric two-AO diatomic satisfying the bridge
premises and the two regime premises BP-ORDER ($b<as$) and BP-LOWER ($E_0<E_1$).

1. the left theory's secular equation forces the spatial pattern: the labelled-bonding
   orbital is symmetric, $(t,t)$, and the labelled-antibonding orbital antisymmetric, $(u,-u)$;
2. the bond order equals the off-diagonal Mulliken contraction,
   $\\tfrac12(n_b-n_a)=(PS)_{01}$, for every filling table;
3. the gross population of each atomic orbital, and of each of the two atoms, is $N/2$, and
   the net charge of each atom is $Z_A-N/2$: no bond-order information;
4. the Mulliken overlap population is $s\\,n_b/(1+s)-s\\,n_a/(1-s)$, a different function of
   the occupations;
5. the general composition `ChemRelation.Result` applies. -/
theorem DiatomicResult (D : SymDiatomic Atom) :
    ((∀ μ, D.coeff μ 0 = D.coeff 0 0) ∧ D.coeff 1 1 = -D.coeff 0 1) ∧
    ((bondOrderOf diatomicLabels D.slots).val =
      psOffDiagonalOf D.coeff (occupations D.slots) (symS D.s)) ∧
    (∀ μ, Mulliken.grossPopulationBasisOf D.coeff (occupations D.slots) (symS D.s) μ =
      (toMulliken (toLCAO D)).electronNumber / 2) ∧
    (∀ i : Fin 2,
      (toMulliken (toLCAO D)).atomPopulation (D.atomOf i) = (toMulliken (toLCAO D)).electronNumber / 2 ∧
      (toMulliken (toLCAO D)).netCharge (D.atomOf i) =
        D.nuclearCharge (D.atomOf i) - (toMulliken (toLCAO D)).electronNumber / 2) ∧
    (overlapPopulationOf D.coeff (occupations D.slots) (symS D.s) =
      D.s * occOf (D.slots 0) / (1 + D.s) - D.s * occOf (D.slots 1) / (1 - D.s)) ∧
    CompositionConclusion (toLCAO D) :=
  ⟨diatomic_pattern D, diatomic_bondOrder D, diatomic_gross D, fun i => diatomic_atoms D i,
    diatomic_overlapPopulation D, result_conclusion (toLCAO D)⟩

/-- The conclusion of `ChemRelation.DiatomicResult` as a proposition on the regime model. -/
theorem diatomic_conclusion (D : SymDiatomic Atom) : DiatomicConclusion D :=
  DiatomicResult D

/-- **相容性边界 / 排除点。** Why the relation is a conditional composition and not an
equivalence.

1. the left theory's secular equation is homogeneous over any commutative ring: it never
   fixes the scale of a solution and therefore cannot supply the bridge premise BP-NORM;
2. the unnormalized symmetric orbital $(1,1)$ still solves the secular equation, but the
   Mulliken total gross population is $128/25$ for two electrons, not $2$;
3. the Mulliken model does not depend on the bonding/antibonding labels: exchanging them
   leaves `ChemRelation.toMulliken L` unchanged and changes the sign of the bond order;
4. concretely, bond orders $1$ and $-1$ share one Mulliken model;
5. the H₂ and He₂ minimal models have identical Mulliken net charges and bond orders $1$ and $0$;
6. the H₂ model and the asymmetric model have the same bond order $1$ and different net charges;
7. the He₂ model has bond order $0$ and Mulliken overlap population $-49/144$. -/
theorem compatibility_boundary :
    (∀ (K : Type u) [CommRing K] (k : ℕ) (H S : Fin k → Fin k → K) (E : K) (c : Fin k → K) (r : K),
        LCAO.Secular H S E c → LCAO.Secular H S E (fun μ => r * c μ)) ∧
    (LCAO.Secular (symH (-1) (-1 / 2)) (symS (7 / 25)) (h2Energy 0) (fun _ => (1 : ℝ)) ∧
      (∑ μ, Mulliken.grossPopulationBasisOf (fun (_ : Fin 2) (_ : Fin 1) => (1 : ℝ))
          (fun (_ : Fin 1) => (2 : ℝ)) (symS (7 / 25)) μ) = 128 / 25) ∧
    (∀ {n m : ℕ} {Atom : Type u} [Fintype Atom] [DecidableEq Atom] (L : LCAOModel n m Atom),
        toMulliken (swapLabels L) = toMulliken L ∧
      (bondOrderOf (swapLabels L).labels L.slots).val = -(bondOrderOf L.labels L.slots).val) ∧
    (0 < (bondOrderOf (toLCAO h2Model).labels (toLCAO h2Model).slots).val ∧
      (bondOrderOf (swapLabels (toLCAO h2Model)).labels h2Slots).val = -1 ∧
      toMulliken (swapLabels (toLCAO h2Model)) = toMulliken (toLCAO h2Model)) ∧
    ((toMulliken (toLCAO h2Model)).netCharge 0 = (toMulliken (toLCAO he2Model)).netCharge 0 ∧
      (toMulliken (toLCAO h2Model)).netCharge 1 = (toMulliken (toLCAO he2Model)).netCharge 1 ∧
      (bondOrderOf (toLCAO h2Model).labels (toLCAO h2Model).slots).val = 1 ∧
      (bondOrderOf (toLCAO he2Model).labels (toLCAO he2Model).slots).val = 0) ∧
    ((bondOrderOf asymModel.labels asymModel.slots).val =
        (bondOrderOf (toLCAO h2Model).labels (toLCAO h2Model).slots).val ∧
      (toMulliken asymModel).netCharge 0 ≠ (toMulliken (toLCAO h2Model)).netCharge 0 ∧
      (toMulliken asymModel).netCharge 1 ≠ (toMulliken (toLCAO h2Model)).netCharge 1) ∧
    ((bondOrderOf (toLCAO he2Model).labels (toLCAO he2Model).slots).val = 0 ∧
      overlapPopulationOf he2Model.coeff (occupations he2Model.slots) (symS he2Model.s) = -49 / 144) :=
  ⟨fun K _ k H S E c r h => secular_smul H S E c r h,
    ⟨unnormalized_secular, unnormalized_total⟩,
    fun L => ⟨toMulliken_swapLabels L, bondOrder_swapLabels L⟩,
    ⟨by rw [h2_bondOrder']; norm_num, swapped_h2_bondOrder, swapped_h2_toMulliken⟩,
    ⟨by rw [h2_netCharge, he2_netCharge], by rw [h2_netCharge, he2_netCharge], h2_bondOrder',
      he2_bondOrder'⟩,
    ⟨by rw [asym_bondOrder, h2_bondOrder'],
      by norm_num [asym_netCharge 0, h2_netCharge 0],
      by norm_num [asym_netCharge 1, h2_netCharge 1]⟩,
    ⟨he2_bondOrder', he2_overlapPopulation⟩⟩

/-- **非空具体见证 / concrete non-empty witness.** The H₂ minimal model satisfies every
premise of `ChemRelation.Result` and `ChemRelation.DiatomicResult`; bond order $1$,
electron number $2$, gross atomic populations $1$ and $1$, net charges $0$ and $0$,
$(PS)_{01}=1$ and overlap population $7/16$. -/
theorem Examples :
    (bondOrderOf (toLCAO h2Model).labels (toLCAO h2Model).slots).val = 1 ∧
    (toMulliken (toLCAO h2Model)).electronNumber = 2 ∧
    (toMulliken (toLCAO h2Model)).atomPopulation 0 = 1 ∧
    (toMulliken (toLCAO h2Model)).atomPopulation 1 = 1 ∧
    (toMulliken (toLCAO h2Model)).netCharge 0 = 0 ∧
    (toMulliken (toLCAO h2Model)).netCharge 1 = 0 ∧
    psOffDiagonalOf h2Model.coeff (occupations h2Model.slots) (symS h2Model.s) = 1 ∧
    overlapPopulationOf h2Model.coeff (occupations h2Model.slots) (symS h2Model.s) = 7 / 16 ∧
    CompositionConclusion (toLCAO h2Model) ∧ DiatomicConclusion h2Model :=
  ⟨h2_bondOrder', h2_electronNumber, h2_atomPopulation 0, h2_atomPopulation 1, h2_netCharge 0,
    h2_netCharge 1, h2_psOffDiagonal, h2_overlapPopulation, result_conclusion _,
    diatomic_conclusion h2Model⟩

end ChemRelation
