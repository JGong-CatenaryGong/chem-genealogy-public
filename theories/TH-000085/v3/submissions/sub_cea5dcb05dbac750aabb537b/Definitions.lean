/-
  Theory TH-000085 — Molecular-Mechanics Force Field (MM, 分子力学力场)
  Definitions module.

  Theory Card (statement_en): Molecular mechanics treats a molecule as a
  classical system of atoms interacting through an empirical force field
  with total potential (steric) energy
    V = Σ_bonds ½k_r(r−r₀)² + Σ_angles ½k_θ(θ−θ₀)²
      + Σ_torsions (V_n/2)[1+cos(nφ−γ)]
      + Σ_{i<j}^{nonbonded} [A_ij/r_ij^12 − B_ij/r_ij^6 + q_i q_j/(4πε₀ r_ij)],
  comprising harmonic bond-stretching and angle-bending terms, a cosine
  torsional term, and van der Waals plus electrostatic terms only for atom
  pairs allowed by the force field's nonbonded exclusion rules.  Minimizing
  V with respect to the nuclear coordinates gives an equilibrium geometry
  and the steric energy; no electronic degrees of freedom are treated
  explicitly.

  This module fixes the objects of the classical force-field model:

  * `ForceField` carries the empirical parameters exactly as the card
    enumerates them — harmonic bond constants `k_r`, `r₀`; harmonic angle
    constants `k_θ`, `θ₀`; torsional constants `V_n`, periodicity `n`,
    phase `γ`; Lennard-Jones-type constants `A_ij`, `B_ij`; partial charges
    `q_i`; and `ε₀`.  The nonbonded exclusion rule is encoded by the
    explicit set `nonbonded` of atom pairs: the van der Waals and
    electrostatic sums run only over that set, so pairs excluded by the
    force field contribute nothing.
  * `cosAngle`/`bondAngle` and `cosTorsion`/`torsionAngle` are the
    geometric quantities (bond angle at the central atom; dihedral angle
    between the two plane normals), with the arccos convention placing
    both in `[0, π]`.
  * `bondTerm`, `angleTerm`, `torsionTerm`, `nonbondedPairEnergy` and
    their sums are the four term classes of the card's formula; the
    nonbonded pair energy splits into the Lennard-Jones part
    `A/r^12 − B/r^6` and the Coulomb part `q_i q_j/(4πε₀ r)`.
  * `stericEnergy` is the total potential (steric) energy `V`.
  * `updateCoord` displaces one atom along one Cartesian coordinate;
    `IsEquilibriumGeometry` says that every such coordinate derivative of
    `V` vanishes at the configuration — the stationary-point (zero
    gradient) condition.  Electronic degrees of freedom appear nowhere:
    `V` is a function of the nuclear coordinates alone (formalized in
    `MM.stericEnergy_congr`).

  Conventions: positions are vectors of `EuclideanSpace ℝ (Fin 3)`; the
  bond distance `r` is the Euclidean distance; angles are in radians
  through the `arccos` convention (so the torsion angle φ ∈ [0, π]; the
  card only uses `cos(nφ−γ)`, and this convention choice is recorded in
  the report).  Lean's junk convention `a/0 = 0` makes every term a total
  function of the configuration; the interesting statements are about
  nondegenerate geometries.  All quantities are real numbers in a coherent
  unit system (see manifest.json / report.json); Lean performs no unit
  conversion.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0) and kernel-1.0.0.
  Imports are minimal mathlib modules; the shared kernel provides no
  force-field interface, so no kernel module is imported and every local
  definition is registered as provisional.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct

open WithLp Matrix

namespace MM

/-- Position vector in real 3-space. -/
abbrev Vec := EuclideanSpace ℝ (Fin 3)

/-- Nuclear configuration: a position vector for every atom of the finite
    molecule.  The steric energy depends only on these nuclear coordinates
    (no electronic degrees of freedom are represented). -/
abbrev Pos (ι : Type*) := ι → Vec

/-- The vector with coordinates `(a, b, c)` (witness helper). -/
def vec3 (a b c : ℝ) : Vec := toLp 2 ![a, b, c]

lemma ofLp_vec3 (a b c : ℝ) : ofLp (vec3 a b c) = ![a, b, c] := rfl

@[simp] lemma vec3_apply (a b c : ℝ) (k : Fin 3) : vec3 a b c k = ![a, b, c] k := rfl

lemma sub_vec3 (a b c d e f : ℝ) :
    vec3 a b c - vec3 d e f = vec3 (a - d) (b - e) (c - f) := by
  apply WithLp.ofLp_injective 2
  simp [ofLp_vec3, Matrix.head_cons]

@[simp] lemma norm_vec3 (a b c : ℝ) :
    ‖vec3 a b c‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  congr 1
  simp only [vec3_apply, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]

lemma inner_vec3 (a b c d e f : ℝ) :
    inner ℝ (vec3 a b c) (vec3 d e f) = a * d + b * e + c * f := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring


/-- Cross product of position vectors, bridging mathlib's `Matrix.crossProduct`
    on the underlying `Fin 3 → ℝ` functions. -/
def cross3 (u w : Vec) : Vec := toLp 2 (ofLp u ⨯₃ ofLp w)

lemma cross3_apply (u w : Vec) (k : Fin 3) :
    cross3 u w k = ![u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0] k := rfl

lemma cross_vec3 (a b c d e f : ℝ) :
    cross3 (vec3 a b c) (vec3 d e f)
      = vec3 (b * f - c * e) (c * d - a * f) (a * e - b * d) := by
  apply WithLp.ofLp_injective 2
  simp only [cross3, cross_apply, ofLp_vec3]
  funext k
  fin_cases k <;> simp [Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Replace the `c`-th coordinate of `v` by `t`. -/
def updateVec (v : Vec) (c : Fin 3) (t : ℝ) : Vec := toLp 2 (Function.update (ofLp v) c t)

lemma updateVec_apply (v : Vec) (c : Fin 3) (t : ℝ) (k : Fin 3) :
    updateVec v c t k = if k = c then t else v k := by
  simp [updateVec, Function.update_apply]

/-- Move atom `i` of configuration `x` so that its `c`-th coordinate becomes
    `t`; all other atoms stay put. -/
def updateCoord {ι : Type*} [DecidableEq ι] (x : Pos ι) (i : ι) (c : Fin 3) (t : ℝ) :
    Pos ι :=
  Function.update x i (updateVec (x i) c t)

lemma updateCoord_apply_self {ι : Type*} [DecidableEq ι] (x : Pos ι) (i : ι) (c : Fin 3)
    (t : ℝ) :
    updateCoord x i c t i = updateVec (x i) c t := by
  simp [updateCoord]

lemma updateCoord_apply_of_ne {ι : Type*} [DecidableEq ι] (x : Pos ι) (i j : ι)
    (c : Fin 3) (t : ℝ) (h : j ≠ i) :
    updateCoord x i c t j = x j := by
  simp [updateCoord, Function.update_of_ne h]

lemma updateVec_at_own (v : Vec) (c : Fin 3) : updateVec v c (v c) = v := by
  apply WithLp.ofLp_injective
  funext k
  by_cases hk : k = c
  · subst hk; simp [updateVec_apply]
  · simp [updateVec_apply, hk]

/-- Updating a coordinate to its current value is the identity on
    configurations. -/
lemma updateCoord_at_t0 {ι : Type*} [DecidableEq ι] (x : Pos ι) (i : ι) (c : Fin 3) :
    updateCoord x i c ((x i) c) = x := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [updateCoord_apply_self, updateVec_at_own]
  · exact updateCoord_apply_of_ne x i j _ _ hj

variable {ι : Type*} [Fintype ι]

/-! ## The empirical force field -/

/-- A classical empirical force field on a finite atom set, carrying the
    parameters of the card's formula.  `nonbonded` is the set of atom pairs
    for which van der Waals and electrostatic terms are included — the
    (co)finest encoding of the force field's nonbonded exclusion rule;
    excluded pairs contribute nothing to the energy.

    Sign conventions made explicit as fields (recorded in the report as
    model assumptions, since the card fixes no signs): harmonic force
    constants `bondK`, `angleK` and torsional amplitudes `Vn` are
    nonnegative/positive (the harmonic/cosine interpretation), the
    Lennard-Jones constants satisfy `0 < ljA` (repulsive branch) and
    `0 ≤ ljB` (attractive branch), and `0 < epsilon0`. -/
structure ForceField (ι : Type*) where
  /-- bonded atom pairs -/
  bonds : Finset (ι × ι)
  /-- bond-angle triples `(i, j, k)` with central atom `j` -/
  angles : Finset (ι × ι × ι)
  /-- torsion quadruples `(i, j, k, l)` about the central bond `(j, k)` -/
  torsions : Finset (ι × ι × ι × ι)
  /-- atom pairs carrying nonbonded terms (the non-excluded pairs) -/
  nonbonded : Finset (ι × ι)
  bondK : ι × ι → ℝ
  bondR0 : ι × ι → ℝ
  angleK : ι × ι × ι → ℝ
  angleT0 : ι × ι × ι → ℝ
  Vn : ι × ι × ι × ι → ℝ
  period : ι × ι × ι × ι → ℕ
  phase : ι × ι × ι × ι → ℝ
  ljA : ι × ι → ℝ
  ljB : ι × ι → ℝ
  q : ι → ℝ
  epsilon0 : ℝ
  bondK_pos : ∀ b, 0 < bondK b
  angleK_pos : ∀ a, 0 < angleK a
  Vn_nonneg : ∀ t, 0 ≤ Vn t
  ljA_pos : ∀ p, 0 < ljA p
  ljB_nonneg : ∀ p, 0 ≤ ljB p
  epsilon0_pos : 0 < epsilon0

/-! ## Geometry of a configuration -/

/-- Cosine of the bond angle of the triple `(i, j, k)` at the central atom
    `j`, i.e. of the vectors `x_i − x_j` and `x_k − x_j`. -/
noncomputable def cosAngle (x : Pos ι) (a : ι × ι × ι) : ℝ :=
  inner ℝ (x a.1 - x a.2.1) (x a.2.2 - x a.2.1) /
    (‖x a.1 - x a.2.1‖ * ‖x a.2.2 - x a.2.1‖)

/-- The bond angle in radians (`arccos` convention, in `[0, π]`). -/
noncomputable def bondAngle (x : Pos ι) (a : ι × ι × ι) : ℝ :=
  Real.arccos (cosAngle x a)

/-- Cosine of the torsion (dihedral) angle of the quadruple `(i, j, k, l)`:
    the angle between the plane normals `b₁ × b₂` and `b₂ × b₃` with
    `b₁ = x_j − x_i`, `b₂ = x_k − x_j`, `b₃ = x_l − x_k`. -/
noncomputable def cosTorsion (x : Pos ι) (t : ι × ι × ι × ι) : ℝ :=
  inner ℝ (cross3 (x t.2.1 - x t.1) (x t.2.2.1 - x t.2.1))
      (cross3 (x t.2.2.1 - x t.2.1) (x t.2.2.2 - x t.2.2.1)) /
    (‖cross3 (x t.2.1 - x t.1) (x t.2.2.1 - x t.2.1)‖ *
      ‖cross3 (x t.2.2.1 - x t.2.1) (x t.2.2.2 - x t.2.2.1)‖)

/-- The torsion angle in radians (`arccos` convention, in `[0, π]`). -/
noncomputable def torsionAngle (x : Pos ι) (t : ι × ι × ι × ι) : ℝ :=
  Real.arccos (cosTorsion x t)

/-! ## The four term classes of the steric energy -/

/-- Harmonic bond-stretching term: `½ k_r (r − r₀)²` for the bond `(i, j)`
    with `r = ‖x_i − x_j‖`. -/
noncomputable def bondTerm (ff : ForceField ι) (x : Pos ι) (b : ι × ι) : ℝ :=
  1 / 2 * ff.bondK b * (dist (x b.1) (x b.2) - ff.bondR0 b) ^ 2

/-- Sum of the harmonic bond-stretching terms. -/
noncomputable def bondEnergy (ff : ForceField ι) (x : Pos ι) : ℝ :=
  ∑ b ∈ ff.bonds, bondTerm ff x b

/-- Harmonic angle-bending term: `½ k_θ (θ − θ₀)²` for the angle triple. -/
noncomputable def angleTerm (ff : ForceField ι) (x : Pos ι) (a : ι × ι × ι) : ℝ :=
  1 / 2 * ff.angleK a * (bondAngle x a - ff.angleT0 a) ^ 2

/-- Sum of the harmonic angle-bending terms. -/
noncomputable def angleEnergy (ff : ForceField ι) (x : Pos ι) : ℝ :=
  ∑ a ∈ ff.angles, angleTerm ff x a

/-- Cosine torsional term: `(V_n/2)[1 + cos(nφ − γ)]` for the torsion
    quadruple, with periodicity `n` and phase `γ`. -/
noncomputable def torsionTerm (ff : ForceField ι) (x : Pos ι) (t : ι × ι × ι × ι) : ℝ :=
  ff.Vn t / 2 * (1 + Real.cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t))

/-- Sum of the cosine torsional terms. -/
noncomputable def torsionEnergy (ff : ForceField ι) (x : Pos ι) : ℝ :=
  ∑ t ∈ ff.torsions, torsionTerm ff x t

/-- van der Waals (Lennard-Jones) part of the nonbonded pair energy:
    `A_ij/r^12 − B_ij/r^6`. -/
noncomputable def ljPairEnergy (ff : ForceField ι) (x : Pos ι) (p : ι × ι) : ℝ :=
  ff.ljA p / dist (x p.1) (x p.2) ^ 12 - ff.ljB p / dist (x p.1) (x p.2) ^ 6

/-- Electrostatic (Coulomb) part of the nonbonded pair energy:
    `q_i q_j/(4πε₀ r_ij)`. -/
noncomputable def coulombPairEnergy (ff : ForceField ι) (x : Pos ι) (p : ι × ι) : ℝ :=
  ff.q p.1 * ff.q p.2 / (4 * Real.pi * ff.epsilon0 * dist (x p.1) (x p.2))

/-- Nonbonded pair energy (van der Waals + electrostatic), counted only
    for pairs in `ff.nonbonded` by the enclosing sum. -/
noncomputable def nonbondedPairEnergy (ff : ForceField ι) (x : Pos ι) (p : ι × ι) : ℝ :=
  ljPairEnergy ff x p + coulombPairEnergy ff x p

/-- Sum of the nonbonded pair energies over the allowed pairs only. -/
noncomputable def nonbondedEnergy (ff : ForceField ι) (x : Pos ι) : ℝ :=
  ∑ p ∈ ff.nonbonded, nonbondedPairEnergy ff x p

/-- Total potential (steric) energy `V` of the configuration: the sum of
    the four term classes. -/
noncomputable def stericEnergy (ff : ForceField ι) (x : Pos ι) : ℝ :=
  bondEnergy ff x + angleEnergy ff x + torsionEnergy ff x + nonbondedEnergy ff x

/-! ## Equilibrium geometries -/

/-- `x` is an equilibrium geometry of the force field when every atomic
    coordinate derivative of the steric energy vanishes: the configuration
    is a stationary point of `V` in all `3|ι|` nuclear coordinates
    (zero-gradient condition). -/
def IsEquilibriumGeometry {ι : Type*} [DecidableEq ι] (ff : ForceField ι) (x : Pos ι) :
    Prop :=
  ∀ (i : ι) (c : Fin 3),
    HasDerivAt (fun t => stericEnergy ff (updateCoord x i c t)) 0 ((x i) c)

end MM
