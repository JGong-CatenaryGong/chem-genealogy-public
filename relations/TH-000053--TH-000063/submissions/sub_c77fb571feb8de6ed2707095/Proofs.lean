/-
  ChemRelation — Proofs.

  Technical lemmas for the relation probe between TH-000053 (`HFSCF`, left endpoint)
  and TH-000063 (`SYMBLK`, right endpoint).

  The accepted declarations of both endpoints are used verbatim through the
  interface copies `Proofs.LeftInterface` and `Proofs.RightInterface`:

  * left: `HFSCF.HFModel` (`h`, `J`, `K`, `occ`, `orbital`), `HFSCF.HFModel.meanField`,
    `HFSCF.HFModel.fock`, `HFSCF.HFModel.fockOn`, `HFSCF.HFModel.IsFockSolution`,
    `HFSCF.HFModel.SCFStep`, `HFSCF.HFModel.IsHFOptimal`, `HFSCF.VariationalFockBridge`;
  * right: `SYMBLK.pointGroupAction`, `SYMBLK.IsPointGroupInvariant`,
    `SYMBLK.SupportedIn`, `SYMBLK.selection_rule_no_cross_matrix_elements`,
    `SYMBLK.matrixOfOperator`, `SYMBLK.adaptedBasisVec`, `SYMBLK.IsGenEigenpair`,
    `SYMBLK.IsBlockDiagonal`.

  Content:

  1. `blockComponent_eigen` — block components of an eigenvector of an invariant
     operator are eigenvectors (operator-level form of the selection rule);
  2. `fock_invariant_iff` — **the Fock operator is point-group invariant if and only
     if the occupied set is symmetry-complete**, under the two bridge premises;
  3. `scf_step_block_eigen`, `scf_step_symmetrize` — symmetry-adapted SCF steps;
  4. the Roothaan–Hall dictionary `matrix_eigen_iff` — the matrix eigenproblem of
     the Fock matrix is the operator Fock equation;
  5. the concrete witness: irreducibility and inequivalence of the block
     representations, the bridge premises, the Fock equations with orbital
     energies `2` and `3`, the Fock matrix `diag(2, 3)`, and the symmetry-broken
     boundary model.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace ChemRelation

open Matrix

/-! ## 1. Block components of eigenvectors of an invariant operator -/

section Generic
variable {G : Type*} [Group G] [Fintype G] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℝ (V s)]

/-- **Operator-level selection rule.** Every block component of an eigenvector of a
point-group invariant operator is again an eigenvector, with the same eigenvalue. -/
theorem blockComponent_eigen (ρ : ∀ s, Representation ℝ G (V s))
    {A : (∀ s, V s) →ₗ[ℝ] (∀ s, V s)} (hA : SYMBLK.IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t)))
    {x : ∀ s, V s} {ε : ℝ} (hx : A x = ε • x) (s : σ) :
    A (LinearMap.single ℝ V s (x s)) = ε • LinearMap.single ℝ V s (x s) := by
  have hsingle : ∀ (u t : σ), u ≠ t → A (LinearMap.single ℝ V u (x u)) t = 0 :=
    fun u t hut =>
      SYMBLK.selection_rule_no_cross_matrix_elements ρ hA hirr hineq hut.symm _
        (supported_single u (x u))
  have hdiag : ∀ t : σ, A (LinearMap.single ℝ V t (x t)) t = ε • x t := by
    intro t
    have h : A x = ∑ u, A (LinearMap.single ℝ V u (x u)) := calc
      A x = A (∑ u, LinearMap.single ℝ V u (x u)) := by rw [pi_eq_sum_single x]
      _ = ∑ u, A (LinearMap.single ℝ V u (x u)) := map_sum _ _ _
    have h2 := congrFun h t
    simp only [Finset.sum_apply] at h2
    rw [Finset.sum_eq_single t (fun u _ hu => hsingle u t hu)
      (fun hn => absurd (Finset.mem_univ t) hn)] at h2
    rw [hx] at h2
    simp only [Pi.smul_apply] at h2
    exact h2.symm
  funext t
  by_cases ht : t = s
  · rw [ht, hdiag s]
    simp only [Pi.smul_apply, single_same]
  · rw [hsingle s t (Ne.symm ht)]
    simp [LinearMap.single_apply, ht]

/-- An invariant operator maps a block-supported vector into the same block. -/
theorem invariant_preserves_block (ρ : ∀ s, Representation ℝ G (V s))
    {A : (∀ s, V s) →ₗ[ℝ] (∀ s, V s)} (hA : SYMBLK.IsPointGroupInvariant ρ A)
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t)))
    (s : σ) (v : V s) : SYMBLK.SupportedIn s (A (LinearMap.single ℝ V s v)) :=
  fun t ht =>
    SYMBLK.selection_rule_no_cross_matrix_elements ρ hA hirr hineq ht _ (supported_single s v)

/-- A nonzero vector has a nonzero block component. -/
lemma exists_ne_zero {x : ∀ s, V s} (hx : x ≠ 0) : ∃ s : σ, x s ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hx (funext hcon)

end Generic

/-! ## 2. The Fock operator and point-group invariance -/

section Fock
variable {G : Type*} [Group G] [Fintype G] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {κ : σ → Type} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]
variable {ι : Type*}
variable (M : HFSCF.HFModel (SpinOrb κ) ι) (ρ : ∀ s, Representation ℝ G (κ s → ℝ))

/-- Pointwise form of the left endpoint's Fock operator, derived from the left
endpoint's action formula `HFSCF.HFModel.fock_apply`
($\hat f x = \hat h x + \sum_{j\in occ}(\hat J_j x − \hat K_j x)$) and
`HFSCF.HFModel.meanField_apply`. -/
lemma fock_apply' (orb : ι → SpinOrb κ) (ψ : SpinOrb κ) :
    HFSCF.HFModel.fock M orb ψ
      = HFSCF.HFModel.h M ψ
        + ∑ j ∈ HFSCF.HFModel.occ M, HFSCF.HFModel.meanField M (orb j) ψ := by
  rw [HFSCF.HFModel.fock_apply]
  exact congrArg _ (Finset.sum_congr rfl
    (fun j _ => (HFSCF.HFModel.meanField_apply M (orb j) ψ).symm))

/-- Pointwise form of the equivariance premise. -/
lemma equivariant_apply (B : SCFSymmetryBridge M ρ) (φ : SpinOrb κ) (g : G) (ψ : SpinOrb κ) :
    HFSCF.HFModel.meanField M (SYMBLK.pointGroupAction ρ g φ) ψ
      = SYMBLK.pointGroupAction ρ g
          (HFSCF.HFModel.meanField M φ (SYMBLK.pointGroupAction ρ g⁻¹ ψ)) :=
  LinearMap.congr_fun (B.meanField_equivariant φ g) ψ

/-- **Equivalence of the symmetry-completeness premise.** Under the bridge premises
(invariance of the one-electron part, equivariance of the mean field), the Fock
operator `HFSCF.HFModel.fock M orb` built from an orbital assignment `orb` is
point-group invariant (`SYMBLK.IsPointGroupInvariant`) *if and only if* the
occupied set is symmetry-complete. The premise `SymmetryComplete` is therefore
exactly the price of the right endpoint's invariance hypothesis. -/
theorem fock_invariant_iff (B : SCFSymmetryBridge M ρ) (orb : ι → SpinOrb κ) :
    SYMBLK.IsPointGroupInvariant ρ (HFSCF.HFModel.fock M orb) ↔ SymmetryComplete M ρ orb := by
  have hh : ∀ (g : G) (ψ : SpinOrb κ),
      SYMBLK.pointGroupAction ρ g (HFSCF.HFModel.h M (SYMBLK.pointGroupAction ρ g⁻¹ ψ))
        = HFSCF.HFModel.h M ψ := by
    intro g ψ
    have h := LinearMap.congr_fun (B.h_invariant g) (SYMBLK.pointGroupAction ρ g⁻¹ ψ)
    simp only [LinearMap.comp_apply, pga_mul_inv_apply] at h
    exact h.symm
  constructor
  · -- necessity: an invariant Fock operator has a symmetry-complete occupied set
    intro hinv g
    apply LinearMap.ext
    intro ψ
    rw [lsum_apply, lsum_apply]
    have hB : ∀ j : ι, HFSCF.HFModel.meanField M (SYMBLK.pointGroupAction ρ g (orb j)) ψ
        = SYMBLK.pointGroupAction ρ g
            (HFSCF.HFModel.meanField M (orb j) (SYMBLK.pointGroupAction ρ g⁻¹ ψ)) :=
      fun j => equivariant_apply M ρ B (orb j) g ψ
    rw [Finset.sum_congr rfl (fun j _ => hB j)]
    have hinv' : HFSCF.HFModel.fock M orb (SYMBLK.pointGroupAction ρ g⁻¹ ψ)
        = SYMBLK.pointGroupAction ρ g⁻¹ (HFSCF.HFModel.fock M orb ψ) :=
      LinearMap.congr_fun (hinv g⁻¹) ψ
    have key := congrArg (fun v => SYMBLK.pointGroupAction ρ g v) hinv'
    simp only [fock_apply', map_add, map_sum, hh g, pga_mul_inv_apply] at key
    exact add_left_cancel key
  · -- sufficiency: a symmetry-complete occupied set gives an invariant Fock operator
    intro hs g
    have key : ∀ ψ : SpinOrb κ,
        SYMBLK.pointGroupAction ρ g
            (HFSCF.HFModel.fock M orb (SYMBLK.pointGroupAction ρ g⁻¹ ψ))
          = HFSCF.HFModel.fock M orb ψ := by
      intro ψ
      simp only [fock_apply', map_add, map_sum, hh g]
      have hs' := LinearMap.congr_fun (hs g) ψ
      rw [lsum_apply, lsum_apply] at hs'
      rw [← Finset.sum_congr rfl (fun j _ => equivariant_apply M ρ B (orb j) g ψ), hs']
    apply LinearMap.ext
    intro ψ
    have key2 := key (SYMBLK.pointGroupAction ρ g ψ)
    rw [pga_inv_mul_apply] at key2
    exact key2.symm

end Fock

/-! ## 3. Symmetry-adapted SCF steps -/

section SCF
variable {G : Type*} [Group G] [Fintype G] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {κ : σ → Type} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]
variable {ι : Type*}

/-- Every new orbital of an SCF step whose Fock operator is invariant contains a
block-supported Fock eigen-orbital with the same orbital energy. -/
theorem scf_step_block_eigen (M : HFSCF.HFModel (SpinOrb κ) ι) (ρ : ∀ s, Representation ℝ G (κ s → ℝ))
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t)))
    {orb orb' : ι → SpinOrb κ}
    (hinv : SYMBLK.IsPointGroupInvariant ρ (HFSCF.HFModel.fock M orb))
    (hstep : HFSCF.HFModel.SCFStep M orb orb') :
    ∀ i ∈ HFSCF.HFModel.occ M, ∃ s : σ, orb' i s ≠ 0 ∧
      ∃ ε : ℝ, HFSCF.HFModel.fock M orb (LinearMap.single ℝ (fun s => κ s → ℝ) s (orb' i s))
        = ε • LinearMap.single ℝ (fun s => κ s → ℝ) s (orb' i s) := by
  intro i hi
  obtain ⟨hne, ε, hε⟩ := hstep i hi
  obtain ⟨s, hs⟩ := exists_ne_zero (V := fun s => κ s → ℝ) hne
  exact ⟨s, hs, ε, blockComponent_eigen ρ hinv hirr hineq hε s⟩

/-- Every SCF step whose Fock operator is invariant can be replaced by a
symmetry-adapted one: the new orbitals can be chosen block-supported, each a Fock
eigen-orbital with the same orbital energy. -/
theorem scf_step_symmetrize (M : HFSCF.HFModel (SpinOrb κ) ι) (ρ : ∀ s, Representation ℝ G (κ s → ℝ))
    (hirr : ∀ s, Representation.IsIrreducible (ρ s))
    (hineq : ∀ s t : σ, s ≠ t → ¬ Nonempty ((ρ s).Equiv (ρ t)))
    {orb orb' : ι → SpinOrb κ}
    (hinv : SYMBLK.IsPointGroupInvariant ρ (HFSCF.HFModel.fock M orb))
    (hstep : HFSCF.HFModel.SCFStep M orb orb') :
    ∃ orb'' : ι → SpinOrb κ, HFSCF.HFModel.SCFStep M orb orb'' ∧
      ∀ i ∈ HFSCF.HFModel.occ M, ∃ s : σ, SYMBLK.SupportedIn s (orb'' i) := by
  classical
  have hex : ∀ i : ι, i ∈ HFSCF.HFModel.occ M → ∃ s : σ, orb' i s ≠ 0 :=
    fun i hi => exists_ne_zero (V := fun s => κ s → ℝ) (hstep i hi).1
  choose s₀ hs₀ using hex
  choose! ε hε using fun (i : ι) (hi : i ∈ HFSCF.HFModel.occ M) => (hstep i hi).2
  have hdef : ∀ (i : ι) (hi : i ∈ HFSCF.HFModel.occ M),
      (fun i => if h : i ∈ HFSCF.HFModel.occ M then
        LinearMap.single ℝ (fun s => κ s → ℝ) (s₀ i h) (orb' i (s₀ i h)) else 0) i
        = LinearMap.single ℝ (fun s => κ s → ℝ) (s₀ i hi) (orb' i (s₀ i hi)) :=
    fun i hi => dite_eq_left hi
  refine ⟨fun i => if h : i ∈ HFSCF.HFModel.occ M then
    LinearMap.single ℝ (fun s => κ s → ℝ) (s₀ i h) (orb' i (s₀ i h)) else 0, ?_, ?_⟩
  · intro i hi
    rw [hdef i hi]
    exact ⟨single_ne_zero (hs₀ i hi), ε i,
      blockComponent_eigen ρ hinv hirr hineq (hε i hi) (s₀ i hi)⟩
  · intro i hi
    rw [hdef i hi]
    exact ⟨s₀ i hi, supported_single _ _⟩

end SCF

/-! ## 4. Matrix level: the Roothaan–Hall form of the Fock equations -/

section MatrixLevel
variable {G : Type*} [Group G] [Fintype G] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {κ : σ → Type} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]
variable {ι : Type*}

lemma expansion_coeffs (x : SpinOrb κ) : expansion (coeffs x) = x := rfl

lemma adaptedBasisVec_self (q : Label κ) : SYMBLK.adaptedBasisVec q q.1 q.2 = (1 : ℝ) := by
  simp [SYMBLK.adaptedBasisVec, LinearMap.single_apply]

lemma adaptedBasisVec_ne (s : σ) (j : κ s) (q : Label κ) (hq : q ≠ ⟨s, j⟩) :
    SYMBLK.adaptedBasisVec q s j = 0 := by
  rcases q with ⟨s', j'⟩
  by_cases hs : s = s'
  · subst hs
    have hj : j' ≠ j := fun h => hq (by rw [h])
    simp [SYMBLK.adaptedBasisVec, LinearMap.single_apply, Pi.single_eq_of_ne hj.symm]
  · simp [SYMBLK.adaptedBasisVec, LinearMap.single_apply, Pi.single_eq_of_ne hs]

/-- The symmetry-adapted basis expansion: `expansion c = ∑ q, c q • χ_q`. -/
lemma expansion_eq_sum (c : Label κ → ℝ) :
    ∑ q, c q • SYMBLK.adaptedBasisVec q = expansion c := by
  funext s j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (⟨s, j⟩ : Label κ)
    (fun q _ hq => by rw [adaptedBasisVec_ne s j q hq, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), adaptedBasisVec_self, mul_one]
  rfl

lemma mulVec_matrixOfOperator' (A : SpinOrb κ →ₗ[ℝ] SpinOrb κ) (F : Matrix (Label κ) (Label κ) ℝ)
    (hF : ∀ p q : Label κ, F p q = A (SYMBLK.adaptedBasisVec q) p.1 p.2) (c : Label κ → ℝ) :
    F *ᵥ c = fun p => A (expansion c) p.1 p.2 := by
  funext p
  rw [Matrix.mulVec_apply, dotProduct]
  simp only [Matrix.row_apply]
  rw [← expansion_eq_sum c, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  have h := congrArg (fun v : ℝ => v * c q) (hF p q)
  rw [h]
  ring

/-- The symmetry-adapted matrix of an operator acts on coefficient vectors as the
operator acts on the expanded spin-orbital. -/
lemma mulVec_matrixOfOperator (A : SpinOrb κ →ₗ[ℝ] SpinOrb κ) (c : Label κ → ℝ) :
    (SYMBLK.matrixOfOperator A : Matrix (Label κ) (Label κ) ℝ) *ᵥ c =
      fun p => A (expansion c) p.1 p.2 :=
  mulVec_matrixOfOperator' A (SYMBLK.matrixOfOperator A)
    (fun p q => SYMBLK.matrixOfOperator_apply A p q) c

/-- **Roothaan–Hall dictionary.** For an orthonormal symmetry-adapted basis
(`S = 1`) the matrix eigenproblem `F c = μ c` of the symmetry-adapted matrix of an
operator is exactly the operator eigen-equation `f χ = μ χ` for the expanded
spin-orbital. -/
theorem matrix_eigen_iff (A : SpinOrb κ →ₗ[ℝ] SpinOrb κ) (c : Label κ → ℝ) (μ : ℝ) :
    SYMBLK.IsGenEigenpair (SYMBLK.matrixOfOperator A) 1 c μ ↔
      A (expansion c) = μ • expansion c ∧ c ≠ 0 := by
  unfold SYMBLK.IsGenEigenpair
  rw [Matrix.one_mulVec, mulVec_matrixOfOperator]
  constructor
  · rintro ⟨h, hc⟩
    refine ⟨?_, hc⟩
    have h2 : A (expansion c) = expansion (μ • c) := by
      rw [← h]
      rfl
    rw [h2]
    rfl
  · rintro ⟨h, hc⟩
    refine ⟨?_, hc⟩
    rw [h]
    rfl

lemma coeffs_ne_zero {x : SpinOrb κ} (hx : x ≠ 0) : coeffs x ≠ 0 := by
  intro h
  apply hx
  funext s j
  exact congrFun h ⟨s, j⟩

/-- A Fock eigen-orbital gives a Roothaan–Hall eigenpair of the Fock matrix with the
same orbital energy. -/
lemma roothaanHall_of_fock (M : HFSCF.HFModel (SpinOrb κ) ι) {i : ι} {ε : ℝ}
    (hne : HFSCF.HFModel.orbital M i ≠ 0)
    (hε : HFSCF.HFModel.fock M (HFSCF.HFModel.orbital M) (HFSCF.HFModel.orbital M i)
      = ε • HFSCF.HFModel.orbital M i) :
    SYMBLK.IsGenEigenpair (fockMatrix M) 1 (coeffs (HFSCF.HFModel.orbital M i)) ε := by
  refine (matrix_eigen_iff _ _ _).mpr ⟨?_, coeffs_ne_zero hne⟩
  rw [expansion_coeffs]
  exact hε

/-- The unit overlap matrix is block diagonal for any symmetry label. -/
theorem one_blockDiagonal :
    SYMBLK.IsBlockDiagonal (irrepLabel κ) (1 : Matrix (Label κ) (Label κ) ℝ) := by
  intro i j hij
  rw [Matrix.one_apply]
  have hne : i ≠ j := fun h => hij (congrArg Sigma.fst h)
  simp [hne]

end MatrixLevel

/-! ## 5. The concrete witness -/

section Witness

/-! ### The block representations -/

theorem rho_irreducible (s : Blk) : Representation.IsIrreducible (rho s) := by
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  have hfr : Module.finrank ℝ ((rho s).asModule) = 1 := by
    show Module.finrank ℝ (Fin 1 → ℝ) = 1
    simp
  exact (isSimpleModule_iff ..).mpr (is_simple_module_of_finrank_eq_one hfr)

/-- The trivial and the sign representation are inequivalent. -/
theorem rho_inequiv {s t : Blk} (hst : s ≠ t) :
    ¬ Nonempty ((rho s).Equiv (rho t)) := by
  rintro ⟨e⟩
  have hex : ∀ g : G2, chi s g = chi t g := by
    intro g
    let x : Loc s → ℝ := fun _ => 1
    have hx : x ≠ 0 := by
      intro h
      have h0 := congrFun h 0
      change (1 : ℝ) = 0 at h0
      norm_num at h0
    have hne : e x ≠ 0 := by
      intro h
      apply hx
      have h2 := e.toLinearEquiv.map_eq_zero_iff.mp h
      simpa using h2
    have h := LinearMap.congr_fun (e.isIntertwining' g) x
    simp only [LinearMap.comp_apply] at h
    rw [rho_apply, rho_apply] at h
    rw [map_smul] at h
    have h' : chi s g • (e x) = chi t g • (e x) := by simpa using h
    have hzero : (chi s g - chi t g) • (e x) = 0 := by
      rw [sub_smul, h', sub_self]
    rcases smul_eq_zero.mp hzero with hc | hv
    · linarith
    · exact absurd hv hne
  fin_cases s <;> fin_cases t
  · simp at hst
  · have := hex G2.r; norm_num [chi] at this
  · have := hex G2.r; norm_num [chi] at this
  · simp at hst

@[simp] lemma pga_rho_apply (g : G2) (x : Orb) (s : Blk) (j : Loc s) :
    SYMBLK.pointGroupAction rho g x s j = chi s g * x s j := by
  simp [rho_apply]

@[simp] lemma pga_e (x : Orb) : SYMBLK.pointGroupAction rho G2.e x = x := by
  funext s j
  simp only [pga_rho_apply]
  fin_cases s <;> simp [chi]

lemma pga_r_e (i : Blk) : SYMBLK.pointGroupAction rho G2.r (e i) = chi i G2.r • e i := by
  funext s j
  simp only [pga_rho_apply, Pi.smul_apply, smul_eq_mul, e]
  by_cases hs : s = i
  · subst hs
    simp
  · simp [hs]

lemma pga_r_e0 : SYMBLK.pointGroupAction rho G2.r (e 0) = e 0 := by
  rw [pga_r_e 0]
  simp [chi]

lemma pga_r_e1 : SYMBLK.pointGroupAction rho G2.r (e 1) = -e 1 := by
  rw [pga_r_e 1]
  simp [chi]

lemma e_ne_zero (i : Blk) : e i ≠ 0 := by
  intro h
  have h2 := congrArg (fun x : Orb => x i 0) h
  simp [e] at h2

/-! ### The operator-level bridge premises hold for the witness operators -/

theorem wH_invariant : SYMBLK.IsPointGroupInvariant rho wH := by
  intro g
  apply LinearMap.ext
  intro x
  funext s j
  simp only [LinearMap.comp_apply, pga_rho_apply, wH_apply]
  cases g <;> fin_cases s <;> simp [chi]

@[simp] lemma wModel_occ (occ : Finset Blk) (orb : Blk → Orb) :
    HFSCF.HFModel.occ (wModel occ orb) = occ := rfl

@[simp] lemma wModel_orbital (occ : Finset Blk) (orb : Blk → Orb) :
    HFSCF.HFModel.orbital (wModel occ orb) = orb := rfl

@[simp] lemma wModel_meanField (occ : Finset Blk) (orb : Blk → Orb) (φ : Orb) :
    HFSCF.HFModel.meanField (wModel occ orb) φ = wJ φ - wK φ := rfl

@[simp] lemma witnessModel_eq : witnessModel = wModel Finset.univ e := rfl

@[simp] lemma brokenModel_eq : brokenModel = wModel {0} (fun _ => e 0 + e 1) := rfl

lemma wJ_neg (φ : Orb) : wJ (-φ) = wJ φ := by
  simp only [wJ]
  congr 1
  simp only [Pi.neg_apply]
  ring

lemma wK_neg (φ : Orb) : wK (-φ) = wK φ := by
  apply LinearMap.ext
  intro ψ
  funext s j
  simp only [wK_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The Coulomb-minus-exchange contribution of the witness operators is equivariant. -/
theorem wModel_equivariant (occ : Finset Blk) (orb : Blk → Orb) (φ : Orb) (g : G2) :
    HFSCF.HFModel.meanField (wModel occ orb) (SYMBLK.pointGroupAction rho g φ)
      = (SYMBLK.pointGroupAction rho g).comp
          ((HFSCF.HFModel.meanField (wModel occ orb) φ).comp (SYMBLK.pointGroupAction rho g⁻¹)) := by
  apply LinearMap.ext
  intro ψ
  show HFSCF.HFModel.meanField (wModel occ orb) (SYMBLK.pointGroupAction rho g φ) ψ
      = SYMBLK.pointGroupAction rho g
          (HFSCF.HFModel.meanField (wModel occ orb) φ (SYMBLK.pointGroupAction rho g⁻¹ ψ))
  funext s j
  simp only [wModel_meanField, LinearMap.sub_apply, pga_rho_apply, wJ_apply, wK_apply,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  cases g
  · fin_cases s <;> simp [chi]
  · fin_cases s <;> simp [chi] ; ring

/-- The bridge premises are satisfiable: both hold for the witness operators. -/
theorem witnessBridge : SCFSymmetryBridge witnessModel rho :=
  ⟨wH_invariant, fun φ g => wModel_equivariant _ _ φ g⟩

/-- The occupied set `{e 0, e 1}` of the witness is symmetry-complete. -/
theorem witnessModel_symmetryComplete :
    SymmetryComplete witnessModel rho (HFSCF.HFModel.orbital witnessModel) := by
  intro g
  cases g
  · rw [Finset.sum_congr rfl (fun j _ => by rw [pga_e])]
  · simp only [witnessModel_eq, wModel_occ, wModel_orbital]
    simp only [Fin.sum_univ_two, wModel_meanField]
    rw [pga_r_e0, pga_r_e1, wJ_neg, wK_neg]

/-! ### The Fock equations of the witness -/

lemma wModel_fock_apply (occ : Finset Blk) (orb : Blk → Orb) (ψ : Orb) :
    HFSCF.HFModel.fock (wModel occ orb) orb ψ
      = wH ψ + ∑ j ∈ occ, (wJ (orb j) ψ - wK (orb j) ψ) := by
  rw [fock_apply' (wModel occ orb) orb ψ]
  rfl

lemma witness_fock_apply (ψ : Orb) (s : Blk) (j : Loc s) :
    HFSCF.HFModel.fock witnessModel (HFSCF.HFModel.orbital witnessModel) ψ s j
      = (if s = 0 then (1 : ℝ) else 2) * ψ s j + 2 * ψ s j
        - ψ 0 0 * e 0 s j - ψ 1 0 * e 1 s j := by
  simp only [witnessModel_eq, wModel_orbital]
  rw [wModel_fock_apply]
  simp only [Fin.sum_univ_two, wH_apply, wJ_apply, wK_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e_self,
    e_of_ne 0 1 _ (by decide), e_of_ne 1 0 _ (by decide)]
  ring

theorem witness_fock_e0 :
    HFSCF.HFModel.fock witnessModel (HFSCF.HFModel.orbital witnessModel) (e 0) = (2 : ℝ) • e 0 := by
  funext s j
  rw [witness_fock_apply]
  rcases blk_cases s with rfl | rfl <;> norm_num [e, Pi.smul_apply, smul_eq_mul]

theorem witness_fock_e1 :
    HFSCF.HFModel.fock witnessModel (HFSCF.HFModel.orbital witnessModel) (e 1) = (3 : ℝ) • e 1 := by
  funext s j
  rw [witness_fock_apply]
  rcases blk_cases s with rfl | rfl <;> norm_num [e, Pi.smul_apply, smul_eq_mul]

/-- The witness satisfies the Fock equations with orbital energies `2` and `3`. -/
theorem witnessModel_isFockSolution : HFSCF.HFModel.IsFockSolution witnessModel := by
  intro i hi
  rw [witnessModel_eq, wModel_orbital]
  rcases blk_cases i with rfl | rfl
  · exact ⟨e_ne_zero 0, 2, witness_fock_e0⟩
  · exact ⟨e_ne_zero 1, 3, witness_fock_e1⟩

theorem witnessModel_isHFOptimal : HFSCF.HFModel.IsHFOptimal witnessModel := by
  intro orb'
  have h0 : HFSCF.HFModel.detEnergy witnessModel (HFSCF.HFModel.orbital witnessModel) = 0 := by
    simp [witnessModel_eq, wModel_detEnergy, wDetEnergy, e]
  rw [h0]
  exact add_nonneg (sq_nonneg (orb' 0 1 0)) (sq_nonneg (orb' 1 0 0))

/-- The left endpoint's bridge premise holds for the witness. -/
theorem witnessVariationalBridge : HFSCF.VariationalFockBridge witnessModel :=
  ⟨fun _ => witnessModel_isFockSolution⟩

/-! ### The Fock matrix of the witness -/

lemma adaptedBasisVec_e (i : Blk) : SYMBLK.adaptedBasisVec (⟨i, 0⟩ : Label Loc) = e i := by
  funext s j
  rw [Fin.fin_one_eq_zero j]
  simp only [SYMBLK.adaptedBasisVec, LinearMap.single_apply]
  by_cases hs : s = i
  · subst hs
    simp
  · simp [hs]

lemma label_eq (p : Label Loc) : ∃ s : Blk, p = ⟨s, 0⟩ := by
  rcases p with ⟨s, j⟩
  rw [Fin.fin_one_eq_zero j]
  exact ⟨s, rfl⟩

lemma label_sum (f : Label Loc → ℝ) : ∑ q, f q = f ⟨0, 0⟩ + f ⟨1, 0⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two]
  simp

/-- The symmetry-adapted matrix of the witness Fock operator is `diag(2, 3)`. -/
theorem witness_fockMatrix (p q : Label Loc) :
    fockMatrix witnessModel p q
      = (if p.1 = q.1 then (if q.1 = 0 then (2 : ℝ) else 3) else 0) := by
  rcases label_eq p with ⟨s, rfl⟩
  rcases label_eq q with ⟨i, rfl⟩
  rw [fockMatrix, SYMBLK.matrixOfOperator_apply, adaptedBasisVec_e]
  rcases blk_cases i with rfl | rfl
  · rw [witness_fock_e0]
    by_cases hs : s = 0 <;> simp [hs, e]
  · rw [witness_fock_e1]
    by_cases hs : s = 1 <;> simp [hs, e]

lemma witness_fockMatrix_00 : fockMatrix witnessModel ⟨0, 0⟩ ⟨0, 0⟩ = (2 : ℝ) := by
  rw [witness_fockMatrix]
  simp

lemma witness_fockMatrix_11 : fockMatrix witnessModel ⟨1, 0⟩ ⟨1, 0⟩ = (3 : ℝ) := by
  rw [witness_fockMatrix]
  simp

/-- The witness Fock matrix is not a scalar multiple of the identity: the two
symmetry blocks carry different orbital energies. -/
lemma witness_fockMatrix_nonscalar :
    fockMatrix witnessModel ⟨0, 0⟩ ⟨0, 0⟩ ≠ fockMatrix witnessModel ⟨1, 0⟩ ⟨1, 0⟩ := by
  rw [witness_fockMatrix_00, witness_fockMatrix_11]
  norm_num

/-! ### The symmetry-broken boundary model -/

lemma broken_fock_apply (ψ : Orb) (s : Blk) (j : Loc s) :
    HFSCF.HFModel.fock brokenModel (HFSCF.HFModel.orbital brokenModel) ψ s j
      = (if s = 0 then (1 : ℝ) else 2) * ψ s j + 2 * ψ s j
        - (ψ 0 0 + ψ 1 0) * (e 0 s j + e 1 s j) := by
  simp only [brokenModel_eq, wModel_orbital]
  rw [wModel_fock_apply]
  simp only [Finset.sum_singleton, wH_apply, wJ_apply, wK_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, e_self,
    e_of_ne 0 1 _ (by decide), e_of_ne 1 0 _ (by decide)]
  ring

lemma broken_fock_e0 :
    HFSCF.HFModel.fock brokenModel (HFSCF.HFModel.orbital brokenModel) (e 0) = 2 • e 0 - e 1 := by
  funext s j
  rw [broken_fock_apply]
  rcases blk_cases s with rfl | rfl <;> norm_num [e, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

/-- The Fock operator of the symmetry-broken model is not point-group invariant. -/
theorem broken_not_invariant :
    ¬ SYMBLK.IsPointGroupInvariant rho
        (HFSCF.HFModel.fock brokenModel (HFSCF.HFModel.orbital brokenModel)) := by
  intro h
  have h1 := LinearMap.congr_fun (h G2.r) (e 0)
  simp only [LinearMap.comp_apply] at h1
  rw [pga_r_e0, broken_fock_e0] at h1
  have h2 := congrArg (fun x : Orb => x 1 0) h1
  simp only [map_sub, pga_r_e1, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply,
    e_self, e_of_ne 0 1 _ (by decide)] at h2
  norm_num at h2

/-- The symmetry-broken model satisfies the two operator-level bridge premises
(it has the same `wH`, `wJ`, `wK`): only symmetry completeness fails. -/
theorem brokenBridge : SCFSymmetryBridge brokenModel rho :=
  ⟨wH_invariant, fun φ g => wModel_equivariant _ _ φ g⟩

/-- Hence its occupied set is not symmetry-complete. -/
theorem broken_not_symmetryComplete :
    ¬ SymmetryComplete brokenModel rho (HFSCF.HFModel.orbital brokenModel) := fun h =>
  broken_not_invariant ((fock_invariant_iff brokenModel rho brokenBridge _).mpr h)

/-- The Fock matrix of the symmetry-broken model couples the two symmetry blocks:
it is not block diagonal, so the right endpoint's decoupling does not apply. -/
theorem broken_not_blockDiagonal :
    ¬ SYMBLK.IsBlockDiagonal (irrepLabel Loc)
        (SYMBLK.matrixOfOperator
          (HFSCF.HFModel.fock brokenModel (HFSCF.HFModel.orbital brokenModel))) := by
  intro h
  have hne : irrepLabel Loc (⟨1, 0⟩ : Label Loc) ≠ irrepLabel Loc ⟨0, 0⟩ := by
    simp [irrepLabel]
  have h01 := h ⟨1, 0⟩ ⟨0, 0⟩ hne
  rw [SYMBLK.matrixOfOperator_apply, adaptedBasisVec_e, broken_fock_e0] at h01
  simp [e] at h01

/-! ### A concrete invertible change of the symmetry-adapted basis -/

theorem T0_mul_T0' : T0 * T0' = 1 := by
  ext p q
  rw [Matrix.mul_apply, label_sum]
  rcases label_eq p with ⟨s, rfl⟩
  rcases label_eq q with ⟨i, rfl⟩
  rcases blk_cases s with rfl | rfl <;> rcases blk_cases i with rfl | rfl <;>
    simp [T0, T0']

theorem T0'_mul_T0 : T0' * T0 = 1 := by
  ext p q
  rw [Matrix.mul_apply, label_sum]
  rcases label_eq p with ⟨s, rfl⟩
  rcases label_eq q with ⟨i, rfl⟩
  rcases blk_cases s with rfl | rfl <;> rcases blk_cases i with rfl | rfl <;>
    simp [T0, T0']

/-- In the basis changed by `T0`, the orbital energy `3` of the witness is attained by
the coefficient vector `(-1, 1)`: the symmetry-adapted basis change preserves the
orbital energies (`SYMBLK.basis_change_spectrum_invariant`). -/
theorem witness_basis_change :
    SYMBLK.IsGenEigenpair (T0ᵀ * fockMatrix witnessModel * T0)
      (T0ᵀ * (1 : Matrix (Label Loc) (Label Loc) ℝ) * T0)
      (fun q => if q = ⟨0, 0⟩ then (-1 : ℝ) else 1) 3 := by
  refine (SYMBLK.basis_change_spectrum_invariant T0_mul_T0' T0'_mul_T0 _ _).mpr ?_
  have hTc : T0 *ᵥ (fun q => if q = ⟨0, 0⟩ then (-1 : ℝ) else 1) = coeffs (e 1) := by
    funext q
    rcases label_eq q with ⟨s, rfl⟩
    rw [Matrix.mulVec_apply, dotProduct]
    simp only [Matrix.row_apply, label_sum]
    rcases blk_cases s with rfl | rfl <;> simp [T0, coeffs, e]
  rw [hTc]
  refine (matrix_eigen_iff _ _ _).mpr ⟨?_, coeffs_ne_zero (e_ne_zero 1)⟩
  rw [expansion_coeffs]
  exact witness_fock_e1

end Witness

end ChemRelation
