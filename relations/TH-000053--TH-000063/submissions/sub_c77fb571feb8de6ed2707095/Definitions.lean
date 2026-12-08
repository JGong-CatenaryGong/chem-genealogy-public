/-
  ChemRelation — Definitions.

  Relation probe between

  * TH-000053 v3 "Hartree–Fock Self-Consistent-Field Theory"
    (`HFSCF`, Hartree–Fock自洽场理论), and
  * TH-000063 v3 "Symmetry-Adapted Basis Block Diagonalization"
    (`SYMBLK`, 对称性匹配基的分块对角化).

  Relation kind: `conditionalComposition` (symmetry-adapted SCF).

  This module fixes the shared setting and the explicit bridge objects:

  * `SpinOrb κ` — the spin-orbital space of the left endpoint, realised as the
    direct sum of finite-dimensional symmetry blocks `κ s → ℝ` on which the
    right endpoint's point-group action `SYMBLK.pointGroupAction` is defined;
  * `SymmetryComplete` — the occupied orbitals of an SCF step build a mean field
    that is invariant under the point group (symmetry-complete occupation);
  * `SCFSymmetryBridge` — the two operator-level bridge premises: invariance of
    the one-electron part and equivariance of the Coulomb-minus-exchange
    contribution under the point-group action;
  * `Label`, `irrepLabel`, `fockMatrix`, `expansion`, `coeffs` — the matrix
    level: the Fock operator in the symmetry-adapted basis;
  * the concrete witness: the two-element point group `G2`, its two
    one-dimensional irreducible representations `rho`, the toy Hartree–Fock
    operators `wH`, `wJ`, `wK`, the symmetry-complete model `witnessModel`
    and the symmetry-broken model `brokenModel`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace ChemRelation

/-! ## Shared setting -/

section Setup
variable {G : Type*} [Group G] [Fintype G] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {κ : σ → Type} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]
variable {ι : Type*}

/-- The spin-orbital space of the left endpoint, written as a direct sum of
finite-dimensional symmetry blocks: block `s` carries the local basis `κ s`. -/
abbrev SpinOrb (κ : σ → Type) := ∀ s, κ s → ℝ

/-- Label of a symmetry-adapted basis function: block index and local index. -/
abbrev Label (κ : σ → Type) := Σ s, κ s

/-- The irreducible-representation label of a symmetry-adapted basis function. -/
def irrepLabel (κ : σ → Type) : Label κ → σ := fun q => q.1

/-- The symmetry-adapted matrix of the Fock operator built from the model's own
occupied spin-orbitals (`SYMBLK.matrixOfOperator` of `HFSCF.HFModel.fock`). -/
noncomputable def fockMatrix (M : HFSCF.HFModel (SpinOrb κ) ι) : Matrix (Label κ) (Label κ) ℝ :=
  SYMBLK.matrixOfOperator (HFSCF.HFModel.fock M (HFSCF.HFModel.orbital M))

/-- The spin-orbital with expansion coefficients `c` in the symmetry-adapted basis. -/
def expansion (c : Label κ → ℝ) : SpinOrb κ := fun s j => c ⟨s, j⟩

/-- The coefficient vector of a spin-orbital in the symmetry-adapted basis. -/
def coeffs (x : SpinOrb κ) : Label κ → ℝ := fun q => x q.1 q.2

/-- **Symmetry-complete occupation.** The mean field that the left endpoint builds
from the occupied orbitals `orb` (`HFSCF.HFModel.meanField`, summed over
`HFSCF.HFModel.occ`) is unchanged when every occupied orbital is transformed by a
point-group operation. -/
def SymmetryComplete (M : HFSCF.HFModel (SpinOrb κ) ι) (ρ : ∀ s, Representation ℝ G (κ s → ℝ))
    (orb : ι → SpinOrb κ) : Prop :=
  ∀ g : G, ∑ j ∈ HFSCF.HFModel.occ M,
      HFSCF.HFModel.meanField M (SYMBLK.pointGroupAction ρ g (orb j))
    = ∑ j ∈ HFSCF.HFModel.occ M, HFSCF.HFModel.meanField M (orb j)

/-- **Bridge premises of the relation.** Two operator-level facts that neither
theory card states as a theorem; they are kept as explicit hypotheses here.

* `h_invariant`: the one-electron part `HFSCF.HFModel.h` of the Fock operator is
  invariant under the point-group action (`SYMBLK.IsPointGroupInvariant`).
* `meanField_equivariant`: the Coulomb-minus-exchange contribution
  `HFSCF.HFModel.meanField M φ = Ĵ_φ − K̂_φ` transforms equivariantly with the
  orbital it is built from. -/
structure SCFSymmetryBridge (M : HFSCF.HFModel (SpinOrb κ) ι)
    (ρ : ∀ s, Representation ℝ G (κ s → ℝ)) : Prop where
  h_invariant : SYMBLK.IsPointGroupInvariant ρ (HFSCF.HFModel.h M)
  meanField_equivariant : ∀ (φ : SpinOrb κ) (g : G),
      HFSCF.HFModel.meanField M (SYMBLK.pointGroupAction ρ g φ)
        = (SYMBLK.pointGroupAction ρ g).comp
            ((HFSCF.HFModel.meanField M φ).comp (SYMBLK.pointGroupAction ρ g⁻¹))

end Setup

/-! ## Point-group action: elementary algebra -/

section Action
variable {G : Type*} [Group G] [Fintype G] {σ : Type*} [Fintype σ] [DecidableEq σ]
variable {V : σ → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℝ (V s)]

/-- The point-group action is a group action: `U_g ∘ U_h = U_{gh}`. -/
lemma pga_comp (ρ : ∀ s, Representation ℝ G (V s)) (g h : G) :
    (SYMBLK.pointGroupAction ρ g).comp (SYMBLK.pointGroupAction ρ h) =
      SYMBLK.pointGroupAction ρ (g * h) := by
  apply LinearMap.ext
  intro x
  funext s
  show ρ s g (ρ s h (x s)) = ρ s (g * h) (x s)
  rw [MonoidHom.map_mul]
  rfl

@[simp] lemma pga_one (ρ : ∀ s, Representation ℝ G (V s)) :
    SYMBLK.pointGroupAction ρ (1 : G) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext s
  simp [SYMBLK.pointGroupAction_apply]

lemma pga_inv (ρ : ∀ s, Representation ℝ G (V s)) (g : G) :
    (SYMBLK.pointGroupAction ρ g).comp (SYMBLK.pointGroupAction ρ g⁻¹) = LinearMap.id := by
  rw [pga_comp, mul_inv_cancel, pga_one]

lemma pga_inv' (ρ : ∀ s, Representation ℝ G (V s)) (g : G) :
    (SYMBLK.pointGroupAction ρ g⁻¹).comp (SYMBLK.pointGroupAction ρ g) = LinearMap.id := by
  rw [pga_comp, inv_mul_cancel, pga_one]

@[simp] lemma pga_apply (ρ : ∀ s, Representation ℝ G (V s)) (g : G) (x : ∀ s, V s) (s : σ) :
    SYMBLK.pointGroupAction ρ g x s = ρ s g (x s) := rfl

@[simp] lemma pga_mul_inv_apply (ρ : ∀ s, Representation ℝ G (V s)) (g : G) (x : ∀ s, V s) :
    SYMBLK.pointGroupAction ρ g (SYMBLK.pointGroupAction ρ g⁻¹ x) = x := by
  have h := LinearMap.congr_fun (pga_inv ρ g) x
  simp only [LinearMap.id_apply] at h
  exact h

@[simp] lemma pga_inv_mul_apply (ρ : ∀ s, Representation ℝ G (V s)) (g : G) (x : ∀ s, V s) :
    SYMBLK.pointGroupAction ρ g⁻¹ (SYMBLK.pointGroupAction ρ g x) = x := by
  have h := LinearMap.congr_fun (pga_inv' ρ g) x
  simp only [LinearMap.id_apply] at h
  exact h

/-- Decomposition of a spin-orbital into its block components. -/
lemma pi_eq_sum_single (x : ∀ s, V s) : ∑ s, LinearMap.single ℝ V s (x s) = x := by
  funext t
  simp [LinearMap.single_apply]

lemma single_same (s : σ) (v : V s) : LinearMap.single ℝ V s v s = v := by
  simp [LinearMap.single_apply]

lemma single_ne {s : σ} (v : V s) {t : σ} (h : t ≠ s) : LinearMap.single ℝ V s v t = 0 := by
  simp [LinearMap.single_apply, h]

lemma supported_single (s : σ) (v : V s) :
    SYMBLK.SupportedIn s (LinearMap.single ℝ V s v) := fun u hu => single_ne v hu

lemma single_ne_zero {s : σ} {v : V s} (hv : v ≠ 0) : LinearMap.single ℝ V s v ≠ 0 := by
  intro h
  have h2 := congrFun h s
  rw [single_same] at h2
  exact hv h2

end Action

/-! ## Sums of linear maps -/

section Sums
variable {χ : Type*} [AddCommGroup χ] [Module ℝ χ] {ι : Type*}

lemma lsum_apply (s : Finset ι) (F : ι → (χ →ₗ[ℝ] χ)) (x : χ) :
    (∑ j ∈ s, F j) x = ∑ j ∈ s, F j x := by
  rw [LinearMap.coe_sum]
  exact Finset.sum_apply x s (fun j => ⇑(F j))

end Sums

/-! ## Concrete witness: a two-block toy Hartree–Fock model -/

section Witness

/-- The two-element point group: the identity `e` and a single reflection `r`. -/
inductive G2
  | e
  | r
  deriving DecidableEq, Repr

namespace G2

instance : Fintype G2 where
  elems := {G2.e, G2.r}
  complete := by intro x; cases x <;> simp

instance : One G2 := ⟨G2.e⟩
instance : Inv G2 := ⟨fun x => x⟩
instance : Mul G2 where
  mul x y :=
    match x, y with
    | G2.e, y => y
    | x, G2.e => x
    | G2.r, G2.r => G2.e

instance : Group G2 where
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl
  inv_mul_cancel := by intro x; cases x <;> rfl

/-- Every element of `G2` is its own inverse. -/
@[simp] lemma inv_eq_self (g : G2) : g⁻¹ = g := by cases g <;> rfl

end G2

/-- The two symmetry blocks. -/
abbrev Blk := Fin 2

/-- Each symmetry block is one-dimensional. -/
abbrev Loc (s : Blk) := Fin 1

/-- The spin-orbital space of the witness. -/
abbrev Orb := SpinOrb Loc

/-- Block characters: block `0` carries the trivial representation, block `1`
carries the sign representation of the reflection. -/
def chi (s : Blk) (g : G2) : ℝ :=
  match s with
  | 0 => 1
  | 1 => match g with | G2.e => 1 | G2.r => -1

/-- The two one-dimensional irreducible representations of `G2`. -/
noncomputable def rho (s : Blk) : Representation ℝ G2 (Loc s → ℝ) where
  toFun g := (chi s g) • (1 : (Loc s → ℝ) →ₗ[ℝ] (Loc s → ℝ))
  map_one' := by
    ext x i
    fin_cases s <;> simp [chi]
  map_mul' := by
    intro g h
    ext x i
    cases g <;> cases h <;> fin_cases s <;> simp [chi]

@[simp] lemma rho_apply (s : Blk) (g : G2) (x : Loc s → ℝ) : rho s g x = chi s g • x := rfl

/-- The `i`-th symmetry-adapted basis spin-orbital (the local basis vector of block `i`). -/
def e (i : Blk) : Orb := fun s _ => if s = i then (1 : ℝ) else 0

@[simp] lemma e_self (i : Blk) (j : Loc i) : e i i j = (1 : ℝ) := by simp [e]

@[simp] lemma e_of_ne (i s : Blk) (j : Loc s) (h : s ≠ i) : e i s j = (0 : ℝ) := by simp [e, h]

/-- The only two blocks. -/
lemma blk_cases (i : Blk) : i = 0 ∨ i = 1 := by
  fin_cases i <;> simp

/-- One-electron part: `ĥ(x)₀ = x₀`, `ĥ(x)₁ = 2 x₁` (not a scalar operator). -/
def wHFun (x : Orb) : Orb := fun s j => (if s = 0 then (1 : ℝ) else 2) * x s j

/-- The one-electron part `ĥ` of the witness. -/
def wH : Orb →ₗ[ℝ] Orb where
  toFun := wHFun
  map_add' x y := by
    funext s j
    show wHFun (x + y) s j = wHFun x s j + wHFun y s j
    simp only [wHFun, Pi.add_apply]
    by_cases hs : s = 0
    · simp [hs]
    · simp [hs]; ring
  map_smul' a x := by
    funext s j
    show wHFun (a • x) s j = (a • wHFun x) s j
    simp only [wHFun, Pi.smul_apply, smul_eq_mul]
    by_cases hs : s = 0
    · simp [hs]
    · simp [hs]; ring

/-- Toy Coulomb operator: `Ĵ_φ = (φ₀² + φ₁²) · id`, quadratic in the orbital. -/
def wJ (φ : Orb) : Orb →ₗ[ℝ] Orb :=
  (φ 0 0 * φ 0 0 + φ 1 0 * φ 1 0) • LinearMap.id

/-- Toy exchange operator: `K̂_φ ψ = (φ₀ψ₀ + φ₁ψ₁) · φ`, quadratic in the orbital. -/
def wKFun (φ ψ : Orb) : Orb := (φ 0 0 * ψ 0 0 + φ 1 0 * ψ 1 0) • φ

/-- The exchange operator `K̂_φ` of the witness. -/
def wK (φ : Orb) : Orb →ₗ[ℝ] Orb where
  toFun := wKFun φ
  map_add' ψ θ := by
    funext s j
    show wKFun φ (ψ + θ) s j = wKFun φ ψ s j + wKFun φ θ s j
    simp only [wKFun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
    ring
  map_smul' a ψ := by
    funext s j
    show wKFun φ (a • ψ) s j = (a • wKFun φ ψ) s j
    simp only [wKFun, Pi.smul_apply, smul_eq_mul]
    ring

@[simp] lemma wH_apply (x : Orb) (s : Blk) (j : Loc s) :
    wH x s j = (if s = 0 then (1 : ℝ) else 2) * x s j := rfl

@[simp] lemma wJ_apply (φ ψ : Orb) :
    wJ φ ψ = (φ 0 0 * φ 0 0 + φ 1 0 * φ 1 0) • ψ := rfl

@[simp] lemma wK_apply (φ ψ : Orb) :
    wK φ ψ = (φ 0 0 * ψ 0 0 + φ 1 0 * ψ 1 0) • φ := rfl

/-- Placeholder determinant energy functional: nonnegative, vanishing on the
symmetry-adapted basis orbitals `e 0`, `e 1`. It only serves to make the left
endpoint's variational optimality premise and variational record satisfiable; it
is not a physical Hartree–Fock energy. -/
def wDetEnergy (orb : Blk → Orb) : ℝ := (orb 0 1 0) ^ 2 + (orb 1 0 0) ^ 2

/-- A Hartree–Fock model of the witness: the operators `wH`, `wJ`, `wK` with a
prescribed occupied set and occupied orbitals. -/
def wModel (occ : Finset Blk) (orbital : Blk → Orb) : HFSCF.HFModel Orb Blk where
  h := wH
  J := wJ
  K := wK
  occ := occ
  orbital := orbital
  detEnergy := wDetEnergy

@[simp] lemma wModel_detEnergy (occ : Finset Blk) (orb : Blk → Orb) :
    HFSCF.HFModel.detEnergy (wModel occ orb) = wDetEnergy := rfl

/-- The symmetry-complete (closed-block) model: both basis orbitals are occupied. -/
def witnessModel : HFSCF.HFModel Orb Blk := wModel Finset.univ e

/-- The symmetry-broken model: the single occupied orbital `e 0 + e 1` is not
symmetry-adapted, so the occupied set is not symmetry-complete. -/
def brokenModel : HFSCF.HFModel Orb Blk := wModel {0} (fun _ => e 0 + e 1)

/-- An invertible change of the symmetry-adapted basis used as a concrete
instance of `SYMBLK.basis_change_spectrum_invariant`. -/
def T0 : Matrix (Label Loc) (Label Loc) ℝ :=
  Matrix.of fun p q => if p = q then 1 else if p = ⟨0, 0⟩ ∧ q = ⟨1, 0⟩ then 1 else 0

/-- The inverse of `T0`. -/
def T0' : Matrix (Label Loc) (Label Loc) ℝ :=
  Matrix.of fun p q => if p = q then 1 else if p = ⟨0, 0⟩ ∧ q = ⟨1, 0⟩ then -1 else 0

end Witness

end ChemRelation
