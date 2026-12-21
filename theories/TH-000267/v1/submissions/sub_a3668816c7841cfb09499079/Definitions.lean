import ChemLean.Kernel.Units
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Data.Fintype.Basic

/-!
# Octahedral crystal-field splitting and the barycenter rule: definitions
(TH-000267, CFT-OH)

This artifact formalizes the one-electron, ideal-octahedral, point-charge
crystal-field model of the theory card.  The five real d orbitals are indexed
by `DOrbital`; `OrbitalSpace = DOrbital → ℝ` is the five-dimensional real
coefficient space.  The subspaces `T2g` and `Eg` are the ranges of the explicit
inclusion maps `t2gIncl : (Fin 3 → ℝ) →ₗ OrbitalSpace` and
`egIncl : (Fin 2 → ℝ) →ₗ OrbitalSpace`; they are the spans of
`{d_xy, d_xz, d_yz}` and `{d_{z²}, d_{x²−y²}}` respectively.

The fixed model operator `octahedralPotential ε_t ε_e` acts as the scalar
`ε_t` on `T2g` and the scalar `ε_e` on `Eg`.  The card's symmetry assertion
"octahedral symmetry gives two invariant eigenspaces" is thus represented by
this explicit operator together with the lemmas in `Statements.lean`.  The
barycenter rule is the equality `3 ε_t + 2 ε_e = 5 ε_b`, and the sphericalized
field has common energy `ε_b` on all five d orbitals.

Energies are real numbers in joules (J); the unit convention is recorded by
`energyConvention`.  No radial wavefunction, ligand distance, or explicit
point-charge matrix element is modeled; see `report.json` for the corresponding
premise gaps.

中文摘要：本文件给出八面体晶体场单电子模型的五维实 d 轨道空间、`T_{2g}` 与
`E_g` 子空间、八面体势算符、球对称化场势，以及劈裂参数与重心规则的定义。
能级均以 J 为单位，单位约定由 `energyConvention` 记录。
-/

namespace CFT

open ChemLean.Kernel

/-- The five real one-electron d orbitals of a metal ion:
`d_xy`, `d_xz`, `d_yz`, `d_{z²}`, and `d_{x²−y²}`.  The first three span
`T_{2g}` and the last two span `E_g`. -/
inductive DOrbital where
  | dxy
  | dxz
  | dyz
  | dz2
  | dx2y2
  deriving DecidableEq, Repr

/-- An explicit `Fintype` instance for the five d orbitals, listing each
constructor once. -/
instance instFintypeDOrbital : Fintype DOrbital where
  elems := {DOrbital.dxy, DOrbital.dxz, DOrbital.dyz, DOrbital.dz2, DOrbital.dx2y2}
  complete := by intro o; cases o <;> simp

/-- The five-dimensional real coefficient space of the five real d orbitals:
a one-electron d-orbital state is a real-valued function on `DOrbital`. -/
abbrev OrbitalSpace : Type := DOrbital → ℝ

/-- The standard basis vector of `OrbitalSpace` at a single d orbital. -/
def orbitalBasis (o : DOrbital) : OrbitalSpace := Pi.single o (1 : ℝ)

/-- Inclusion of the `T_{2g}` coefficient space `Fin 3 → ℝ` into the
five-dimensional d-orbital space.  The three coordinates are the coefficients
of `d_xy`, `d_xz`, and `d_yz`; the `E_g` coordinates vanish.  Its range is the
span of `{d_xy, d_xz, d_yz}`, proved in `CFT.T2g_eq_span`. -/
def t2gIncl : (Fin 3 → ℝ) →ₗ[ℝ] OrbitalSpace where
  toFun v := fun o => match o with
    | DOrbital.dxy => v 0
    | DOrbital.dxz => v 1
    | DOrbital.dyz => v 2
    | DOrbital.dz2 => 0
    | DOrbital.dx2y2 => 0
  map_add' := by
    intro v w
    ext o
    cases o <;> simp
  map_smul' := by
    intro a v
    ext o
    cases o <;> simp

/-- Inclusion of the `E_g` coefficient space `Fin 2 → ℝ` into the
five-dimensional d-orbital space.  The two coordinates are the coefficients
of `d_{z²}` and `d_{x²−y²}`; the `T_{2g}` coordinates vanish.  Its range is the
span of `{d_{z²}, d_{x²−y²}}`, proved in `CFT.Eg_eq_span`. -/
def egIncl : (Fin 2 → ℝ) →ₗ[ℝ] OrbitalSpace where
  toFun v := fun o => match o with
    | DOrbital.dxy => 0
    | DOrbital.dxz => 0
    | DOrbital.dyz => 0
    | DOrbital.dz2 => v 0
    | DOrbital.dx2y2 => v 1
  map_add' := by
    intro v w
    ext o
    cases o <;> simp
  map_smul' := by
    intro a v
    ext o
    cases o <;> simp

/-- The `T_{2g}` subspace: the range of `t2gIncl`, hence the span of
`{d_xy, d_xz, d_yz}`.  The characterization as the d-orbital coefficient
vectors whose `d_{z²}` and `d_{x²−y²}` coordinates vanish is proved as
`CFT.mem_T2g_iff`, and the dimension is `CFT.finrank_T2g`. -/
def T2g : Submodule ℝ OrbitalSpace := LinearMap.range t2gIncl

/-- The `E_g` subspace: the range of `egIncl`, hence the span of
`{d_{z²}, d_{x²−y²}}`.  The characterization as the d-orbital coefficient
vectors whose `d_xy`, `d_xz`, and `d_yz` coordinates vanish is proved as
`CFT.mem_Eg_iff`, and the dimension is `CFT.finrank_Eg`. -/
def Eg : Submodule ℝ OrbitalSpace := LinearMap.range egIncl

/-- The octahedral ligand-field potential operator on the five real d orbitals.
It acts as the scalar `ε_t` on `T_{2g}` and as the scalar `ε_e` on `E_g`.
This is the model operator encoding the card's two invariant eigenspaces
`V_o|_{T_{2g}} = ε_t I_3` and `V_o|_{E_g} = ε_e I_2`.  The eigenvalue
properties are proved in `Statements.lean`. -/
noncomputable def octahedralPotential (ε_t ε_e : ℝ) :
    OrbitalSpace →ₗ[ℝ] OrbitalSpace :=
  LinearMap.pi (fun o => match o with
    | DOrbital.dxy | DOrbital.dxz | DOrbital.dyz => ε_t • LinearMap.proj o
    | DOrbital.dz2 | DOrbital.dx2y2 => ε_e • LinearMap.proj o)

/-- The sphericalized-field potential: the same total ligand charge averaged
over the sphere gives the common energy `ε_b` on all five d orbitals, i.e.
the scalar operator `ε_b • id`. -/
noncomputable def sphericalFieldPotential (ε_b : ℝ) :
    OrbitalSpace →ₗ[ℝ] OrbitalSpace :=
  ε_b • LinearMap.id

/-- The octahedral splitting parameter `Δ_o = ε_e − ε_t`, in joules. -/
noncomputable def splittingParameter (ε_t ε_e : ℝ) : ℝ := ε_e - ε_t

/-- The degeneracy-weighted barycenter value of the split d levels,
`(3 ε_t + 2 ε_e) / 5`, in joules. -/
noncomputable def barycenterEnergy (ε_t ε_e : ℝ) : ℝ :=
  (3 * ε_t + 2 * ε_e) / 5

/-- The barycenter rule `3 ε_t + 2 ε_e = 5 ε_b`: the degeneracy-weighted
average of the `T_{2g}` level (multiplicity 3) and the `E_g` level
(multiplicity 2) equals the common sphericalized-field energy `ε_b`. -/
def barycenterRule (ε_t ε_e ε_b : ℝ) : Prop :=
  3 * ε_t + 2 * ε_e = 5 * ε_b

/-- Energy-unit convention for the one-electron octahedral model, using the
shared kernel `ChemLean.Kernel.QuantityConvention`.  All energies and the
splitting parameter are in joules; the orbital labels are unitless and no
thermodynamic standard state is used. -/
def energyConvention : QuantityConvention where
  symbol := "ε_t, ε_e, ε_b, Δ_o; d_xy, d_xz, d_yz, d_{z²}, d_{x²−y²}"
  unit := "J (joules) for all energies and the splitting parameter; orbital labels are unitless"
  reference := "one-electron ideal-octahedral point-charge crystal-field model; ε_b is the common energy of the sphericalized field of the same total ligand charge; no thermodynamic standard state"

end CFT
