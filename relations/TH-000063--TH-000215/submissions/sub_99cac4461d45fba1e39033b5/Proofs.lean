import Definitions

/-!
# Proofs of the bridge composition

The proofs below use the accepted left theorem
`SYMBLK.selection_rule_no_cross_matrix_elements` (an invariant operator has vanishing
matrix elements between inequivalent irreducible representations) and the accepted right
theorem `ChemLean.CASSCF.casscf_energy_invariance` (active-orbital unitary energy
invariance in the full-CI model).  The bridge assumptions are exactly the fields of
`ChemRelation.BridgeSetup`.
-/

namespace ChemRelation

open SYMBLK ChemLean.CASSCF

/-- **Invariance of the transported CI Hamiltonian.** Under the bridge assumptions the
CI Hamiltonian, transported to the symmetry-block product by `e`, is invariant under the
blockwise point-group action. -/
lemma transportedH_isPointGroupInvariant {G : Type*} [Group G] [Fintype G]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    {m d : ℕ} {M : FullCIModel m d} {ρ_orb : G →* ActiveUnitary m}
    {ρ : ∀ s, Representation ℂ G (V s)}
    {e : CIState d ≃ₗ[ℂ] (Π s, V s)} {H : CIOperator d}
    (h : BridgeSetup M ρ_orb ρ e H) :
    SYMBLK.IsPointGroupInvariant ρ (transportedH e H) := by
  intro g
  apply LinearMap.ext
  intro x
  have hx : e.symm (SYMBLK.pointGroupAction ρ g x)
      = M.act (ρ_orb g) (e.symm x) := by
    apply e.injective
    rw [e.apply_symm_apply, h.equivariant g (e.symm x), e.apply_symm_apply]
  calc
    transportedH e H (SYMBLK.pointGroupAction ρ g x)
        = e (H (e.symm (SYMBLK.pointGroupAction ρ g x))) := rfl
    _ = e (H (M.act (ρ_orb g) (e.symm x))) := by rw [hx]
    _ = e (M.act (ρ_orb g) (H (e.symm x))) := by rw [h.invariant g (e.symm x)]
    _ = SYMBLK.pointGroupAction ρ g (e (H (e.symm x))) :=
          h.equivariant g (H (e.symm x))
    _ = SYMBLK.pointGroupAction ρ g (transportedH e H x) := rfl

/-- **Left-to-CI selection rule.** If the CI space is identified with a product of symmetry
blocks carrying pairwise inequivalent irreducible point-group representations, and the CI
Hamiltonian is point-group invariant, then the CI Hamiltonian has no matrix elements from
one symmetry block to another.  This is the accepted left theorem
`SYMBLK.selection_rule_no_cross_matrix_elements` applied to the transported CI Hamiltonian. -/
theorem ci_selection_rule {G : Type*} [Group G] [Fintype G]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    {m d : ℕ} {M : FullCIModel m d} {ρ_orb : G →* ActiveUnitary m}
    {ρ : ∀ s, Representation ℂ G (V s)}
    {e : CIState d ≃ₗ[ℂ] (Π s, V s)} {H : CIOperator d}
    (h : BridgeSetup M ρ_orb ρ e H) {s t : σ} (hst : t ≠ s) (Ψ : CIState d)
    (hΨ : SYMBLK.SupportedIn s (e Ψ)) :
    (e (H Ψ)) t = 0 := by
  have hA : SYMBLK.IsPointGroupInvariant ρ (transportedH e H) :=
    transportedH_isPointGroupInvariant h
  have hsel : transportedH e H (e Ψ) t = 0 :=
    SYMBLK.selection_rule_no_cross_matrix_elements (k := ℂ) (G := G) (σ := σ)
      (V := V) ρ hA h.hirr h.hineq hst (e Ψ) hΨ
  have hEq : transportedH e H (e Ψ) = e (H Ψ) := by
    rw [transportedH_apply, e.symm_apply_apply]
  rw [← hEq]
  exact hsel

/-- **Sector preservation.** A CI state supported in one symmetry block is mapped by the
invariant CI Hamiltonian to a state supported in the same block. -/
theorem ci_sector_preserved {G : Type*} [Group G] [Fintype G]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    {m d : ℕ} {M : FullCIModel m d} {ρ_orb : G →* ActiveUnitary m}
    {ρ : ∀ s, Representation ℂ G (V s)}
    {e : CIState d ≃ₗ[ℂ] (Π s, V s)} {H : CIOperator d}
    (h : BridgeSetup M ρ_orb ρ e H) {s : σ} (Ψ : CIState d)
    (hΨ : SYMBLK.SupportedIn s (e Ψ)) :
    SYMBLK.SupportedIn s (e (H Ψ)) := by
  intro t ht
  exact ci_selection_rule h ht Ψ hΨ

/-- **Right-to-point-group energy invariance.** If the CI Hamiltonian is point-group
invariant (commutes with the induced action), then each point-group operation, which is an
active-orbital unitary rotation through `ρ_orb`, leaves the variational CASSCF Rayleigh
energy unchanged.  This is the accepted right theorem
`ChemLean.CASSCF.casscf_energy_invariance` with the covariant Hamiltonian identified with
`H` by invariance. -/
theorem ci_energy_invariance {G : Type*} [Group G] [Fintype G]
    {σ : Type*} [Fintype σ] [DecidableEq σ]
    {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    {m d : ℕ} {M : FullCIModel m d} {ρ_orb : G →* ActiveUnitary m}
    {ρ : ∀ s, Representation ℂ G (V s)}
    {e : CIState d ≃ₗ[ℂ] (Π s, V s)} {H : CIOperator d}
    (h : BridgeSetup M ρ_orb ρ e H) (g : G) (Ψ : CIState d) :
    rayleighEnergy H (M.act (ρ_orb g) Ψ) = rayleighEnergy H Ψ := by
  have hcov : M.covariant (ρ_orb g) H = H := by
    apply ContinuousLinearMap.ext
    intro x
    rw [FullCIModel.covariant_def]
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    have hinv := h.invariant g ((M.act (ρ_orb g)).symm x)
    rw [LinearIsometryEquiv.apply_symm_apply] at hinv
    exact hinv.symm
  have := ChemLean.CASSCF.casscf_energy_invariance M (ρ_orb g) H h.selfAdjoint Ψ
  rwa [hcov] at this

/-- **Bridge composition.** Combining the left selection rule with the right energy
invariance yields, for every bridge setup, both the absence of cross-block CI matrix
elements and the invariance of the CASSCF energy along the point-group orbit. -/
theorem composition {G : Type*} [Group G] [Fintype G]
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
  ⟨fun _s _t hst Ψ hΨ => ci_selection_rule h hst Ψ hΨ,
    fun g Ψ => ci_energy_invariance h g Ψ⟩

end ChemRelation
