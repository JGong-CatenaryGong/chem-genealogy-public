import Proofs

/-!
# Main relation declaration, compatibility boundary and concrete witness

The main declaration `ChemRelation.Result` states the bridge composition: in a full-CI
model equipped with a unitary active-orbital action of a finite point group and an
equivariant symmetry-block decomposition, the left selection rule eliminates cross-block
CI matrix elements and the right energy-invariance theorem makes the CASSCF Rayleigh energy
constant along the point-group orbit.

The concrete witness at the end instantiates every bridge hypothesis with
`G = Multiplicative (ZMod 2)`, two inequivalent irreducible character blocks
(trivial and sign), the two-orbital full-CI model `FullCIModel.idModel 2`, the induced
diagonal action `diag(1,-1)` and the identity CI Hamiltonian.
-/

namespace ChemRelation

open Matrix SYMBLK ChemLean.CASSCF

/-- **Main declaration (conditional composition).** For every bridge setup, (i) the left
selection rule holds at the full-CI level: an invariant CI Hamiltonian has no matrix
elements between inequivalent irreducible symmetry blocks, and (ii) the right energy
invariance holds along the point-group orbit: every point-group operation, realized as an
active-orbital unitary rotation through `ρ_orb`, leaves the variational CASSCF Rayleigh
energy unchanged. -/
theorem Result {G : Type*} [Group G] [Fintype G]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    {m d : ℕ} {M : FullCIModel m d} {ρ_orb : G →* ActiveUnitary m}
    {ρ : ∀ s, Representation ℂ G (V s)}
    {e : CIState d ≃ₗ[ℂ] (Π s, V s)} {H : CIOperator d}
    (h : BridgeSetup M ρ_orb ρ e H) :
    (∀ (s t : σ), t ≠ s → ∀ Ψ : CIState d,
      SYMBLK.SupportedIn s (e Ψ) → (e (H Ψ)) t = 0) ∧
    (∀ g : G, ∀ Ψ : CIState d,
      rayleighEnergy H (M.act (ρ_orb g) Ψ) = rayleighEnergy H Ψ) :=
  composition h

/-! ## Compatibility boundaries and non-claims -/

/-- **Boundary: truncation.** The right-hand invariance requires the full CI space; a
single-configuration truncated subspace is not preserved by active-orbital unitaries.  This
is the right-hand counterpart of the left-hand requirement that the basis change be
invertible (no truncation). -/
theorem boundary_truncatedCI :
    ∃ (U : ActiveUnitary 2) (Ψ : CIState 2),
      Ψ ∈ singleConfigSubspace ∧ ciAction 2 U Ψ ∉ singleConfigSubspace :=
  ChemLean.CASSCF.truncatedCI_breaks_invariance

/-- **Boundary: no orbital-energy readout.** The per-orbital diagonal readout of the active
1-RDM is not a unitary invariant, so the right-hand theory does not define a unique active
orbital energy.  Our bridge does not use or claim such a readout. -/
theorem boundary_diagonalReadout :
    (oneRDMConj swapUnitary exampleRDM) (0 : Fin 2) (0 : Fin 2) ≠
      exampleRDM (0 : Fin 2) (0 : Fin 2) :=
  ChemLean.CASSCF.activeOrbitalEnergy_readout_not_unique

/-- **Boundary: equivalent symmetry blocks.** Pairwise inequivalence of the symmetry blocks
is essential to the left selection rule.  With both blocks carrying the same trivial
representation, the all-ones matrix is invariant but not block diagonal.  This is the
left-hand boundary corresponding to the bridge hypothesis `BridgeSetup.hineq`. -/
theorem boundary_equivalentBlocks :
    ¬ SYMBLK.IsBlockDiagonal (id : Fin 2 → Fin 2) SYMBLK.Witness.onesH :=
  SYMBLK.Witness.onesH_not_blockDiagonal

/-! ## Concrete witness -/

namespace Witness

/-- The two-element finite point group `Multiplicative (ZMod 2)`. -/
abbrev G2 := Multiplicative (ZMod 2)

/-- The two elements of `ZMod 2` are `0` and `1`. -/
lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- In the two-element group, the product of two non-identity elements is the identity. -/
lemma G2_mul_eq_one (a b : G2) (ha : a ≠ 1) (hb : b ≠ 1) : a * b = 1 := by
  have ha' : a.toAdd ≠ 0 := by
    intro h; apply ha; exact Multiplicative.ext h
  have hb' : b.toAdd ≠ 0 := by
    intro h; apply hb; exact Multiplicative.ext h
  rcases zmod2_cases a.toAdd with h | h
  · exact (ha' h).elim
  · rcases zmod2_cases b.toAdd with h2 | h2
    · exact (hb' h2).elim
    · apply Multiplicative.ext
      rw [toAdd_mul, h, h2, toAdd_one]
      decide

/-- Every element of the two-element group is the identity or the generator `ofAdd 1`. -/
lemma G2_eq_one_or_gen (g : G2) : g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  have h : g.toAdd = 0 ∨ g.toAdd = 1 := zmod2_cases g.toAdd
  rcases h with h | h
  · left; exact Multiplicative.ext h
  · right; exact Multiplicative.ext h

/-- The sign character `G2 →* ℂˣ`, sending the generator to `-1`. -/
def signUnit : G2 →* ℂˣ where
  toFun g := if g = 1 then 1 else -1
  map_one' := by simp
  map_mul' := by
    intro a b
    by_cases ha : a = 1
    · subst ha; simp
    · by_cases hb : b = 1
      · subst hb; simp
      · have hab : a * b = 1 := G2_mul_eq_one a b ha hb
        simp [ha, hb, hab]

/-- The one-dimensional sign representation of `G2` on `ℂ`. -/
noncomputable def signRep : Representation ℂ G2 ℂ where
  toFun g := ((signUnit g : ℂ)) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
  map_one' := by
    ext; simp
  map_mul' := by
    intro a b
    ext
    simp [Units.val_mul, mul_comm]

/-- Any one-dimensional complex representation of a finite group is irreducible: the
underlying space is simple as a module over the group algebra. -/
lemma oneDim_irreducible (ρ : Representation ℂ G2 ℂ) :
    Representation.IsIrreducible ρ := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
  have hfin : Module.finrank ℂ ρ.asModule = 1 := by
    rw [(Representation.asModuleEquiv ρ).finrank_eq]
    exact CommSemiring.finrank_self ℂ
  exact is_simple_module_of_finrank_eq_one (K := ℂ) (A := MonoidAlgebra ℂ G2)
    (V := ρ.asModule) hfin

/-- The sign representation and the trivial representation are not equivalent: the
generator acts as `-1` in the sign representation and as `1` in the trivial one. -/
lemma not_equiv_sign_trivial :
    ¬ Nonempty (signRep.Equiv (Representation.trivial ℂ G2 ℂ)) := by
  rintro ⟨φ⟩
  have h := φ.isIntertwining' (Multiplicative.ofAdd (1 : ZMod 2))
  have hint : φ (signRep (Multiplicative.ofAdd (1 : ZMod 2)) (1 : ℂ)) =
      (Representation.trivial ℂ G2 ℂ) (Multiplicative.ofAdd (1 : ZMod 2)) (φ (1 : ℂ)) :=
    congrArg (fun f => f (1 : ℂ)) h
  simp [signRep, signUnit, Representation.trivial] at hint
  have hcontra : ((-1 : ℂ) = 1) := φ.injective hint
  norm_num at hcontra

/-- Symmetry of representation equivalence gives the reverse non-equivalence. -/
lemma not_equiv_trivial_sign :
    ¬ Nonempty ((Representation.trivial ℂ G2 ℂ).Equiv signRep) := by
  rintro ⟨φ⟩
  exact not_equiv_sign_trivial ⟨φ.symm⟩

/-- The diagonal matrix `diag(1, -1)`. -/
def diagSignM : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- `diag(1, -1)` as a unitary matrix. -/
def diagSign : ActiveUnitary 2 :=
  ⟨diagSignM, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagSignM, Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The diagonal sign matrix has order two. -/
lemma diagSign_mul_self : diagSign * diagSign = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagSign, diagSignM, Fin.sum_univ_two]

/-- The active-orbital unitary representation of the point group: the generator acts as
`diag(1,-1)` and the identity acts trivially. -/
def rhoOrb : G2 →* ActiveUnitary 2 where
  toFun g := if g = 1 then 1 else diagSign
  map_one' := by simp
  map_mul' := by
    intro a b
    by_cases ha : a = 1
    · subst ha; simp
    · by_cases hb : b = 1
      · subst hb; simp
      · have hab : a * b = 1 := G2_mul_eq_one a b ha hb
        simp [ha, hb, hab, diagSign_mul_self]

/-- Both symmetry blocks carry one-dimensional representations: block `0` is trivial and
block `1` is the sign representation. -/
noncomputable def blockRep : Fin 2 → Representation ℂ G2 ℂ :=
  ![(Representation.trivial ℂ G2 ℂ), signRep]

/-- The bridge equivalence between the two-configuration CI space and the block product
`Fin 2 → ℂ`. -/
noncomputable def e2 : CIState 2 ≃ₗ[ℂ] (Π s : Fin 2, (fun _ : Fin 2 => ℂ) s) :=
  WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)

@[simp] lemma e2_apply (x : CIState 2) : e2 x = WithLp.ofLp x := rfl

/-- The CI unitary action in the two-configuration model acts by matrix-vector
multiplication after the `WithLp` coordinate equivalence. -/
lemma e2_ciAction (U : ActiveUnitary 2) (x : CIState 2) :
    e2 (ciAction 2 U x) = (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ e2 x := by
  rw [ciAction_apply, e2_apply, Matrix.ofLp_toEuclideanCLM]
  rfl

/-- The two-orbital full-CI model with the identity active-orbital representation. -/
noncomputable def M2 : FullCIModel 2 2 := FullCIModel.idModel 2

/-- The identity CI Hamiltonian; it is self-adjoint and invariant under every unitary. -/
noncomputable def H2 : CIOperator 2 := 1

/-- The bridge equivalence `e2` intertwines the induced full-CI action with the blockwise
point-group action. -/
lemma witness_equivariant (g : G2) (x : CIState 2) :
    e2 (M2.act (rhoOrb g) x) = SYMBLK.pointGroupAction blockRep g (e2 x) := by
  rw [show M2.act (rhoOrb g) x = ciAction 2 (rhoOrb g) x from rfl]
  rw [e2_ciAction]
  rcases G2_eq_one_or_gen g with rfl | rfl
  · simp [rhoOrb, blockRep, signRep, signUnit, SYMBLK.pointGroupAction, Matrix.one_mulVec]
  · funext s
    fin_cases s <;>
      simp [rhoOrb, diagSign, diagSignM, blockRep, signRep, signUnit,
        SYMBLK.pointGroupAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Nonempty bridge witness.** All fields of `ChemRelation.BridgeSetup` are instantiated
by the two-block point-group example. -/
theorem witnessSetup : BridgeSetup M2 rhoOrb blockRep e2 H2 where
  hirr := by
    intro s
    exact oneDim_irreducible (blockRep s)
  hineq := by
    intro s t hst
    fin_cases s <;> fin_cases t
    · exact (hst rfl).elim
    · change ¬ Nonempty ((Representation.trivial ℂ G2 ℂ).Equiv signRep)
      exact not_equiv_trivial_sign
    · change ¬ Nonempty (signRep.Equiv (Representation.trivial ℂ G2 ℂ))
      exact not_equiv_sign_trivial
    · exact (hst rfl).elim
  equivariant := witness_equivariant
  invariant := by
    intro g x
    simp [H2]
  selfAdjoint := by
    simp [H2, IsSelfAdjoint]

/-- **Concrete instance of the main result.** The general composition theorem applies to
the two-block witness and yields both the selection rule at a nonzero block-supported state
and the energy invariance under the nontrivial group action. -/
theorem witness_composition :
    (∀ (s t : Fin 2), t ≠ s → ∀ Ψ : CIState 2,
      SYMBLK.SupportedIn s (e2 Ψ) → (e2 (H2 Ψ)) t = 0) ∧
    (∀ g : G2, ∀ Ψ : CIState 2,
      rayleighEnergy H2 (M2.act (rhoOrb g) Ψ) = rayleighEnergy H2 Ψ) :=
  Result witnessSetup

/-- The first configuration `e₂₀` is supported on block `0` in the block decomposition. -/
lemma supported_examplePsi :
    SYMBLK.SupportedIn (0 : Fin 2) (e2 examplePsi) := by
  intro u hu
  fin_cases u
  · exact (hu rfl).elim
  · simp [examplePsi, e2_apply]

/-- The selection rule evaluated at the nonzero state `examplePsi`: the block-1 component
of `H2 examplePsi` vanishes (in fact `H2 = 1`, so the CI state itself has zero block-1
component). -/
lemma witness_selection : (e2 (H2 examplePsi)) (1 : Fin 2) = 0 := by
  have h := witness_composition.1 (0 : Fin 2) (1 : Fin 2) (by decide) examplePsi
    supported_examplePsi
  simpa [H2] using h

/-- The energy invariance evaluated at `examplePsi` and the nontrivial generator. -/
lemma witness_energy :
    rayleighEnergy H2 (M2.act (rhoOrb (Multiplicative.ofAdd (1 : ZMod 2))) examplePsi) =
      rayleighEnergy H2 examplePsi :=
  witness_composition.2 (Multiplicative.ofAdd (1 : ZMod 2)) examplePsi

/-- The group action is nontrivial: it sends the second configuration `e₁` to `-e₁ ≠ e₁`.
Together with `witness_energy` this shows that energy invariance is not a trivial identity
on states. -/
lemma witness_action_nontrivial :
    M2.act (rhoOrb (Multiplicative.ofAdd (1 : ZMod 2)))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) ≠
      EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  intro h
  have hca := congrArg (fun y : CIState 2 => e2 y 1) h
  rw [show M2.act (rhoOrb (Multiplicative.ofAdd (1 : ZMod 2)))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
      ciAction 2 (rhoOrb (Multiplicative.ofAdd (1 : ZMod 2)))
        (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) from rfl, e2_ciAction] at hca
  simp [rhoOrb, diagSign, diagSignM, e2_apply, Matrix.mulVec, dotProduct] at hca
  norm_num at hca

end Witness

end ChemRelation
