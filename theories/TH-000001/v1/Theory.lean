import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
  M0 statement skeleton for the Born-Oppenheimer approximation, version
  `bo-separation-v1`.

  Scope (M0 decision D4): the clamped-nuclei electronic problem, a
  single-surface product-wavefunction approximation, and the resulting total
  potential-energy surface, with explicit nonadiabatic-neglect premises. The
  total surface is `U_n(R) = epsilon_n(R) + V_nn(R)`, where `epsilon_n` is the
  clamped-nuclei electronic eigenvalue and `V_nn` is the nuclear-nuclear
  repulsion. Electronic gaps cancel `V_nn`, so a gap may be computed from the
  electronic eigenvalues alone. The exact multi-surface Born-Huang expansion,
  the diagonal Born-Oppenheimer correction, and a claim of exact
  electronic-nuclear factorization are outside this version.

  The numeric carrier is `Real`. No chemical claim is made by the definitions
  below; the card in `audit/theory-cards/BO.json` is authoritative for scope
  and conventions.
-/
noncomputable section

namespace CompChemGenealogy.Theories.BO

/-- A clamped-nuclei electronic-structure model with declared carrier types.
`electronicEnergy n R` is the clamped-nuclei electronic eigenvalue
`epsilon_n(R)`, `nuclearRepulsion R` is `V_nn(R)`, and the reported BO surface
is their sum. -/
structure ClampedNucleiModel where
  /-- Carrier type for nuclear coordinates (one or more dimensions). -/
  Nuclear : Type
  /-- Carrier type for electronic-state labels. -/
  Electronic : Type
  /-- Clamped-nuclei electronic energy `epsilon_n(R)`. -/
  electronicEnergy : Electronic → Nuclear → ℝ
  /-- Nuclear-nuclear repulsion `V_nn(R)`. -/
  nuclearRepulsion : Nuclear → ℝ
  /-- Nonadiabatic coupling matrix element `d_nm(R)` in a fixed gauge. -/
  coupling : Electronic → Electronic → Nuclear → ℝ
  /-- Scalar reduced-mass factor `hbar^2/(2M)` in eV Angstrom^2. A scalar is a
  declared simplification; a real multi-dimensional problem uses a mass tensor. -/
  hbarSqOver2M : ℝ

/-- The total Born-Oppenheimer surface `U_n(R) = epsilon_n(R) + V_nn(R)`. -/
def adiabaticSurface (M : ClampedNucleiModel) (n : M.Electronic) (R : M.Nuclear) : ℝ :=
  M.electronicEnergy n R + M.nuclearRepulsion R

/-- The total-surface gap `U_m(R) - U_n(R)`. -/
def adiabaticGap (M : ClampedNucleiModel) (n m : M.Electronic) (R : M.Nuclear) : ℝ :=
  adiabaticSurface M m R - adiabaticSurface M n R

/-- Replace the nuclear-nuclear repulsion while keeping the electronic problem
and the nonadiabatic couplings fixed. This isolates the total-surface `V_nn`
contribution from the electronic eigenvalue data. -/
def withNuclearRepulsion (M : ClampedNucleiModel) (repulsion : M.Nuclear → ℝ) :
    ClampedNucleiModel where
  Nuclear := M.Nuclear
  Electronic := M.Electronic
  electronicEnergy := M.electronicEnergy
  nuclearRepulsion := repulsion
  coupling := M.coupling
  hbarSqOver2M := M.hbarSqOver2M

/-- Removing `V_nn` from a total BO surface recovers the clamped-nuclei
electronic eigenvalue. -/
theorem adiabaticSurface_sub_nuclearRepulsion
    (M : ClampedNucleiModel) (n : M.Electronic) (R : M.Nuclear) :
    adiabaticSurface M n R - M.nuclearRepulsion R = M.electronicEnergy n R := by
  unfold adiabaticSurface
  ring

/-- The total surface of a model with a replaced `V_nn` is the electronic
eigenvalue plus the replacement. -/
theorem adiabaticSurface_withNuclearRepulsion
    (M : ClampedNucleiModel) (repulsion : M.Nuclear → ℝ)
    (n : M.Electronic) (R : M.Nuclear) :
    adiabaticSurface (withNuclearRepulsion M repulsion) n R =
      M.electronicEnergy n R + repulsion R :=
  rfl

/-- The nuclear-nuclear repulsion cancels from every total-surface gap, so the
gap equals the difference of clamped-nuclei electronic eigenvalues. -/
theorem adiabaticGap_eq_electronicGap
    (M : ClampedNucleiModel) (n m : M.Electronic) (R : M.Nuclear) :
    adiabaticGap M n m R = M.electronicEnergy m R - M.electronicEnergy n R := by
  unfold adiabaticGap adiabaticSurface
  ring

/-- Any replacement of `V_nn`, with the electronic problem fixed, leaves every
total-surface gap unchanged. -/
theorem adiabaticGap_withNuclearRepulsion
    (M : ClampedNucleiModel) (repulsion : M.Nuclear → ℝ)
    (n m : M.Electronic) (R : M.Nuclear) :
    adiabaticGap (withNuclearRepulsion M repulsion) n m R =
      adiabaticGap M n m R := by
  unfold adiabaticGap
  rw [adiabaticSurface_withNuclearRepulsion, adiabaticSurface_withNuclearRepulsion]
  unfold adiabaticSurface
  ring

/-- Dimensionless nonadiabaticity measure
`(hbar^2/(2M)) |d_nm(R)|^2 / U-gap`. The definition is total, but the domain
below carries a positive gap floor, so no value at a zero gap is ever used as a
premise. -/
def nonadiabaticity (M : ClampedNucleiModel) (n m : M.Electronic) (R : M.Nuclear) : ℝ :=
  M.hbarSqOver2M * (M.coupling n m R) ^ 2 / adiabaticGap M n m R

/-- The declared one-surface domain: a positive gap floor `epsilon`, a gap
bounded below by `epsilon`, and a small dimensionless nonadiabaticity. The
`epsilon_pos` and `gap_floor` fields are the explicit guard against using the
division at a zero gap. -/
structure SingleSurfaceDomain
    (M : ClampedNucleiModel) (n m : M.Electronic) (epsilon tol : ℝ) : Prop where
  /-- The gap floor is strictly positive. -/
  epsilon_pos : 0 < epsilon
  /-- Every populated geometry has total gap at least `epsilon`. -/
  gap_floor : ∀ R : M.Nuclear, epsilon ≤ adiabaticGap M n m R
  /-- The dimensionless nonadiabaticity is below the declared tolerance. -/
  coupling_small : ∀ R : M.Nuclear, nonadiabaticity M n m R < tol

/-- On the declared domain the total gap is strictly positive. -/
theorem SingleSurfaceDomain.gap_pos
    {M : ClampedNucleiModel} {n m : M.Electronic} {epsilon tol : ℝ}
    (h : SingleSurfaceDomain M n m epsilon tol) (R : M.Nuclear) :
    0 < adiabaticGap M n m R :=
  lt_of_lt_of_le h.epsilon_pos (h.gap_floor R)

/-- On the declared domain the total gap is nonzero, so the nonadiabaticity
denominator is guarded by a premise rather than by division-by-zero semantics. -/
theorem SingleSurfaceDomain.gap_ne_zero
    {M : ClampedNucleiModel} {n m : M.Electronic} {epsilon tol : ℝ}
    (h : SingleSurfaceDomain M n m epsilon tol) (R : M.Nuclear) :
    adiabaticGap M n m R ≠ 0 :=
  ne_of_gt (h.gap_pos R)

/-- The total gap is strictly positive on the declared domain. -/
def IsNondegenerate (M : ClampedNucleiModel) (n m : M.Electronic) : Prop :=
  ∀ R : M.Nuclear, 0 < adiabaticGap M n m R

/-- Projection lemma: every geometry in a single-surface domain has the
declared gap lower bound. -/
theorem SingleSurfaceDomain.gap_floor_at
    {M : ClampedNucleiModel} {n m : M.Electronic} {epsilon tol : ℝ}
    (h : SingleSurfaceDomain M n m epsilon tol) (R : M.Nuclear) :
    epsilon ≤ adiabaticGap M n m R :=
  h.gap_floor R

/-- Projection lemma: every geometry in a single-surface domain has the
declared small nonadiabaticity. -/
theorem SingleSurfaceDomain.coupling_small_at
    {M : ClampedNucleiModel} {n m : M.Electronic} {epsilon tol : ℝ}
    (h : SingleSurfaceDomain M n m epsilon tol) (R : M.Nuclear) :
    nonadiabaticity M n m R < tol :=
  h.coupling_small R

/-- Projection lemma: a single-surface domain is nondegenerate. -/
theorem singleSurfaceDomain_nondegenerate
    {M : ClampedNucleiModel} {n m : M.Electronic} {epsilon tol : ℝ}
    (h : SingleSurfaceDomain M n m epsilon tol) :
    IsNondegenerate M n m :=
  fun R => h.gap_pos R

/-- Weakening a domain is safe: a smaller positive gap floor and a larger
nonadiabaticity tolerance still define a valid single-surface domain. -/
theorem SingleSurfaceDomain.mono
    {M : ClampedNucleiModel} {n m : M.Electronic} {epsilon tol epsilon' tol' : ℝ}
    (h : SingleSurfaceDomain M n m epsilon tol)
    (hepsilon' : 0 < epsilon') (hepsilon_le : epsilon' ≤ epsilon)
    (htol_le : tol ≤ tol') :
    SingleSurfaceDomain M n m epsilon' tol' where
  epsilon_pos := hepsilon'
  gap_floor := fun R => le_trans hepsilon_le (h.gap_floor R)
  coupling_small := fun R => lt_of_lt_of_le (h.coupling_small R) htol_le

/-- A single-surface product ansatz: one selected electronic state together
with one nuclear amplitude on that state. -/
structure ProductAnsatz (M : ClampedNucleiModel) where
  /-- The selected electronic state index. -/
  state : M.Electronic
  /-- The nuclear amplitude `chi_n(R)` on the selected surface. -/
  nuclearAmplitude : M.Nuclear → ℝ

/-- A two-state toy model with a unit electronic gap, zero coupling, and a
nonzero nuclear repulsion that cancels from the gap. -/
def toyModel : ClampedNucleiModel where
  Nuclear := Unit
  Electronic := Bool
  electronicEnergy := fun n _ => match n with
    | false => 0
    | true => 1
  nuclearRepulsion := fun _ => 0.5
  coupling := fun _ _ _ => 0
  hbarSqOver2M := 1

/-- The toy model's total-surface gap is the electronic gap, independent of the
nuclear repulsion. -/
example : adiabaticGap toyModel false true () = 1 := by
  simp [adiabaticGap, adiabaticSurface, toyModel]

/-- A product ansatz on the toy model. -/
def toyProduct : ProductAnsatz toyModel where
  state := false
  nuclearAmplitude := fun _ => 1

/-- Non-vacuity of the declared domain on the toy model: gap floor `1/2` and
tolerance `1`, with zero coupling and zero nonadiabaticity. -/
theorem toyModel_singleSurfaceDomain :
    SingleSurfaceDomain toyModel false true (1 / 2) 1 where
  epsilon_pos := by norm_num
  gap_floor := by
    intro R
    simp [adiabaticGap, adiabaticSurface, toyModel]
    norm_num
  coupling_small := by
    intro R
    simp [nonadiabaticity, toyModel, adiabaticGap, adiabaticSurface]

/-- The toy model's declared domain has a strictly positive gap. -/
theorem toyModel_gap_pos : 0 < adiabaticGap toyModel false true () :=
  toyModel_singleSurfaceDomain.gap_pos ()

/-- The same toy model with a different `V_nn` has the same gap. -/
theorem toyModel_withNuclearRepulsion_gap :
    adiabaticGap (withNuclearRepulsion toyModel (fun _ => 2.5)) false true () =
      adiabaticGap toyModel false true () :=
  adiabaticGap_withNuclearRepulsion toyModel (fun _ => 2.5) false true ()

example : toyProduct.state = false := rfl

end CompChemGenealogy.Theories.BO
