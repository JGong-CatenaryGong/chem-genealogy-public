import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Bridge layer: point-group symmetry on the full-CI space (TH-000063 ↔ TH-000215)

The left artifact, TH-000063, proves that a point-group-invariant operator has no matrix
elements between inequivalent irreducible representations, and that a symmetry-adapted basis
decouples the finite-basis secular problem.  The right artifact, TH-000215, proves that a
full-CI active-space unitary rotation with covariant Hamiltonian leaves the variational CASSCF
energy invariant, and that the symmetry sector is treated as an already chosen full-CI space.

This file defines the candidate bridge between the two interfaces: a finite point group acts
unitarily on the active orbitals (`ρ_orb : G →* ActiveUnitary m`); the right-hand full-CI
monoid homomorphism `M.rep` composes with it to give a unitary action on the full CI space;
and a linear equivalence `e` identifies the CI space with a direct product of symmetry blocks
carrying pairwise inequivalent irreducible representations of the same group.  The transported
CI Hamiltonian is then a left-hand invariant operator, while the right-hand covariance theorem
controls the induced active-orbital rotations.

All bridge assumptions are the fields of `ChemRelation.BridgeSetup`; they are explicit
hypotheses, not theorems of either accepted artifact.
-/

namespace ChemRelation

open SYMBLK ChemLean.CASSCF

/-! ## Induced action of the point group on the full-CI space -/

/-- The induced point-group action on the CI space: compose the active-orbital representation
`ρ_orb` with the full-CI representation `M.rep`. -/
def ciGroupAction {m d : ℕ} (M : FullCIModel m d) {G : Type*} [Group G]
    (ρ_orb : G →* ActiveUnitary m) : G →* ActiveUnitary d :=
  (M.rep.comp ρ_orb)

/-- The induced action as an isometric linear equivalence of the CI space. -/
noncomputable def ciGroupAct {m d : ℕ} (M : FullCIModel m d) {G : Type*} [Group G]
    (ρ_orb : G →* ActiveUnitary m) (g : G) : CIState d ≃ₗᵢ[ℂ] CIState d :=
  M.act (ρ_orb g)

@[simp] lemma ciGroupAct_def {m d : ℕ} (M : FullCIModel m d) {G : Type*} [Group G]
    (ρ_orb : G →* ActiveUnitary m) (g : G) :
    ciGroupAct M ρ_orb g = M.act (ρ_orb g) := rfl

lemma ciGroupAct_apply {m d : ℕ} (M : FullCIModel m d) {G : Type*} [Group G]
    (ρ_orb : G →* ActiveUnitary m) (g : G) (Ψ : CIState d) :
    ciGroupAct M ρ_orb g Ψ = M.act (ρ_orb g) Ψ := rfl

/-- The induced isometric action is the `ciAction` of the composite unitary
representation `ciGroupAction`. -/
lemma ciGroupAct_eq_ciAction {m d : ℕ} (M : FullCIModel m d) {G : Type*} [Group G]
    (ρ_orb : G →* ActiveUnitary m) (g : G) :
    ciGroupAct M ρ_orb g = ciAction d ((ciGroupAction M ρ_orb) g) := rfl

/-! ## The transported CI Hamiltonian -/

/-- Transport a CI Hamiltonian from `CIState d` to the symmetry-block product
`Π s, V s` via the bridge equivalence `e`. -/
noncomputable def transportedH {d : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    (e : CIState d ≃ₗ[ℂ] (Π s, V s)) (H : CIOperator d) :
    (Π s, V s) →ₗ[ℂ] (Π s, V s) :=
  e.toLinearMap.comp ((H : CIState d →ₗ[ℂ] CIState d).comp e.symm.toLinearMap)

lemma transportedH_apply {d : ℕ} {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    (e : CIState d ≃ₗ[ℂ] (Π s, V s)) (H : CIOperator d) (x : Π s, V s) :
    transportedH e H x = e (H (e.symm x)) := rfl

/-! ## The bridge setup -/

/-- The candidate bridge between the two artifacts.

* `hirr`, `hineq`: the symmetry blocks of `Π s, V s` carry pairwise inequivalent irreducible
  complex representations of the finite point group `G` (the left-hand A1/A2 structure,
  supplied at the CI level);
* `equivariant`: the bridge equivalence `e` intertwines the induced full-CI unitary action
  `g ↦ M.rep (ρ_orb g)` with the blockwise point-group action `SYMBLK.pointGroupAction`;
* `invariant`: the CI Hamiltonian `H` commutes with the induced point-group action;
* `selfAdjoint`: `H` is self-adjoint (the right-hand primary theorem's physical hypothesis).

The active-orbital unitary representation `ρ_orb` is an explicit bridge datum: neither card
asserts that the point group acts on the active orbitals by a unitary matrix.
-/
structure BridgeSetup {G : Type*} [Group G] [Fintype G]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    {m d : ℕ} (M : FullCIModel m d) (ρ_orb : G →* ActiveUnitary m)
    (ρ : ∀ s, Representation ℂ G (V s))
    (e : CIState d ≃ₗ[ℂ] (Π s, V s))
    (H : CIOperator d) : Prop where
  hirr : ∀ s, Representation.IsIrreducible (ρ s)
  hineq : ∀ s t, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t))
  equivariant : ∀ (g : G) (x : CIState d),
    e (M.act (ρ_orb g) x) = SYMBLK.pointGroupAction ρ g (e x)
  invariant : ∀ (g : G) (x : CIState d),
    H (M.act (ρ_orb g) x) = M.act (ρ_orb g) (H x)
  selfAdjoint : IsSelfAdjoint H

end ChemRelation
