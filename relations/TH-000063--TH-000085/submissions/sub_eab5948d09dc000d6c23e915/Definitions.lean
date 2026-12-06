/-
  ChemRelation — Definitions.

  Theory relation probe between

  * TH-000063 v3 "Symmetry-Adapted Basis Block Diagonalization"
    (`SYMBLK`, 对称性匹配基的分块对角化), and
  * TH-000085 v3 "Molecular-Mechanics Force Field" (`MM`, 分子力学力场).

  This module fixes the explicit bridge objects:

  * the Klein four point group `G4 = (Z/2) × (Z/2)` acting on the
    bond-aligned relative displacement frame `(x, y, z)`: `x` is the bond
    axis and transforms trivially, `y` and `z` transform by the two
    independent sign characters;
  * the three one-dimensional irreducible representations `rho 0`,
    `rho 1`, `rho 2` of `G4` on the three symmetry blocks;
  * the harmonic bond force-constant operator `bondK k` = `k` on the
    bond-axis block and `0` on the two transverse blocks;
  * the cross-block operator `crossOp`, the boundary witness that is
    neither point-group invariant nor block diagonal;
  * `HarmonicBondBridge`, the explicit bridge premise identifying the
    right-hand harmonic bond term `½ k (r − r₀)²` with the profile
    `½ k u²` along the bond stretch and with the left-hand force-constant
    operator `bondK k`; the bridge instance `bridge0` for the right-hand
    two-atom MM witness `MM.Examples.ff2` is constructed, its radial
    profile is the proved lemma `bondTerm_profile` (no extra hypothesis).

  All declarations are in the `ChemRelation` namespace and are proved
  without forbidden proof escapes or custom foundational declarations.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

namespace ChemRelation

open Matrix
open scoped BigOperators

inductive G4
  | e
  | a
  | b
  | ab
  deriving DecidableEq, Repr

namespace G4

instance : Fintype G4 where
  elems := {G4.e, G4.a, G4.b, G4.ab}
  complete := by intro x; cases x <;> simp

instance : One G4 := ⟨G4.e⟩
instance : Inv G4 := ⟨fun x => x⟩
instance : Mul G4 where
  mul x y :=
    match x, y with
    | G4.e, y => y
    | x, G4.e => x
    | G4.a, G4.a => G4.e
    | G4.b, G4.b => G4.e
    | G4.ab, G4.ab => G4.e
    | G4.a, G4.b => G4.ab
    | G4.b, G4.a => G4.ab
    | G4.a, G4.ab => G4.b
    | G4.ab, G4.a => G4.b
    | G4.b, G4.ab => G4.a
    | G4.ab, G4.b => G4.a

instance : Group G4 where
  mul_assoc := by intro x y z; cases x <;> cases y <;> cases z <;> rfl
  one_mul := by intro x; cases x <;> rfl
  mul_one := by intro x; cases x <;> rfl
  inv_mul_cancel := by intro x; cases x <;> rfl

end G4

abbrev Block := Fin 3
abbrev Local (s : Block) := Fin 1
abbrev Disp := Π s : Block, Local s → ℝ

def chi (s : Block) (g : G4) : ℝ :=
  match s with
  | 0 => 1
  | 1 => match g with | G4.e => 1 | G4.a => -1 | G4.b => 1 | G4.ab => -1
  | 2 => match g with | G4.e => 1 | G4.a => 1 | G4.b => -1 | G4.ab => -1

noncomputable def rho (s : Block) : Representation ℝ G4 (Local s → ℝ) where
  toFun g := (chi s g) • (1 : (Local s → ℝ) →ₗ[ℝ] (Local s → ℝ))
  map_one' := by
    ext x i
    fin_cases s <;> simp [chi]
  map_mul' := by
    intro g h
    ext x i
    cases g <;> cases h <;> fin_cases s <;> simp [chi]

lemma rho_apply (s : Block) (g : G4) (x : Local s → ℝ) :
    rho s g x = chi s g • x := rfl

noncomputable def bondK (k : ℝ) : Disp →ₗ[ℝ] Disp where
  toFun x := fun s => if s = 0 then (fun _ => k * x 0 0) else 0
  map_add' x y := by
    funext s i
    by_cases hs : s = 0
    · subst hs
      simp [mul_add]
    · simp [hs]
  map_smul' a x := by
    funext s i
    by_cases hs : s = 0
    · subst hs
      simp only [ite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      ring
    · simp [hs]

/-- The matrix of the harmonic bond force-constant operator in the
    symmetry-adapted basis. -/
noncomputable abbrev bondMatrix (k : ℝ) :
    Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ :=
  SYMBLK.matrixOfOperator (bondK k)

noncomputable def crossOp : Disp →ₗ[ℝ] Disp where
  toFun x := fun s => if s = 1 then (fun _ => x 0 0) else 0
  map_add' x y := by
    funext s i
    by_cases hs : s = 1
    · subst hs
      simp
    · simp [hs]
  map_smul' a x := by
    funext s i
    by_cases hs : s = 1
    · subst hs
      simp only [ite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    · simp [hs]

noncomputable abbrev crossMatrix :
    Matrix (Σ s : Block, Local s) (Σ s : Block, Local s) ℝ :=
  SYMBLK.matrixOfOperator crossOp

/-- **Bridge arithmetic**: along a bond stretch with `dist = r₀ + u`, the
    right-hand harmonic bond term is exactly `½ k u²` with `k` the force
    field's bond constant.  Hence the radial second derivative at `r₀` is
    `k`, the coefficient of `bondK k`. -/
lemma bondTerm_profile {ι : Type*} (ff : MM.ForceField ι) (x : MM.Pos ι)
    (b : ι × ι) (u : ℝ)
    (h : dist (x b.1) (x b.2) = ff.bondR0 b + u) :
    MM.bondTerm ff x b = (1 / 2 : ℝ) * ff.bondK b * u ^ 2 := by
  simp [MM.bondTerm, h]


/-- **Bridge premise (harmonic bond force-constant operator).**  The
    right-hand force field's harmonic bond term, written along the bond
    stretch `dist = r₀ + u`, is exactly `½ k u²`; the left-hand
    force-constant operator is `bondK k` on the bond-aligned relative
    displacement frame.  The field `k_eq` identifies `k` with the
    force field's `bondK`, so the bridge does not introduce a free
    parameter. -/
structure HarmonicBondBridge {ι : Type*} (ff : MM.ForceField ι) (b : ι × ι) where
  k : ℝ
  k_eq : k = ff.bondK b
  k_pos : 0 < k
  radial_profile : ∀ (x : MM.Pos ι) (u : ℝ),
    dist (x b.1) (x b.2) = ff.bondR0 b + u →
    MM.bondTerm ff x b = (1 / 2 : ℝ) * k * u ^ 2

namespace HarmonicBondBridge

/-- The bridge is constructible from any positive bond force constant; the
    radial profile is the proved lemma `bondTerm_profile`, not an extra
    hypothesis. -/
def ofForceField {ι : Type*} (ff : MM.ForceField ι) (b : ι × ι)
    (hk : 0 < ff.bondK b) : HarmonicBondBridge ff b where
  k := ff.bondK b
  k_eq := rfl
  k_pos := hk
  radial_profile := fun x u h => bondTerm_profile ff x b u h

end HarmonicBondBridge

/-- The bond force constant of the right-hand two-atom MM witness,
    `k = MM.Examples.ff2.bondK (0,1)`. -/
noncomputable abbrev k0 : ℝ := MM.Examples.ff2.bondK (0, 1)

lemma k0_eq_one : k0 = 1 := by
  simp [k0, MM.Examples.ff2]

lemma k0_pos : 0 < k0 := by
  rw [k0_eq_one]; norm_num

/-- Concrete bridge instance for the right-hand two-atom witness. -/
noncomputable def bridge0 : HarmonicBondBridge MM.Examples.ff2 (0, 1) :=
  HarmonicBondBridge.ofForceField MM.Examples.ff2 (0, 1) (by
    simpa [k0] using k0_pos)


end ChemRelation
