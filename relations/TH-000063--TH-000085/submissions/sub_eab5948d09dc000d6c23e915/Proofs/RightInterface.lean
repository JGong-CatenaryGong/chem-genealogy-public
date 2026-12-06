/-
  Source-annotated interface copy — Theory TH-000085 v3
  (Molecular-Mechanics Force Field / 分子力学力场).
  theory_no: TH-000085
  version: 3
  submission_id: sub_cea5dcb05dbac750aabb537b
  repo_path: theories/TH-000085/v3/submissions/sub_cea5dcb05dbac750aabb537b

  This file is a verbatim concatenation of the accepted artifact's
  `Definitions.lean`, `Proofs/Terms.lean`, `Proofs/Calculus.lean`,
  `Proofs.lean` and `Statements.lean` (declaration names, signatures,
  definition bodies and proof texts preserved).  Only the module-level
  `import` lines were lifted to the top of this file and the
  artifact-local imports (`Definitions`, `Proofs`, `Proofs.Terms`,
  `Proofs.Calculus`) were dropped because the source modules form one
  interface module here.  Each source module's body is wrapped in its own
  `section`, so file-scoped `variable` declarations expire exactly where
  they did in the original module.  No declaration is altered.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv


section RightInterfacePart0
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
end RightInterfacePart0

section RightInterfacePart1
/-
  Theory TH-000085 — Molecular-Mechanics Force Field (MM, 分子力学力场)
  Term algebra module: per-term inequalities and exact attainment for the
  four force-field term classes, the congruence of the steric energy in
  the nuclear coordinates, and the lower bounds used by the global
  minimization theorem.

  Key content:
  * `bondTerm_nonneg`, `angleTerm_nonneg`, `torsionTerm_nonneg` — the
    harmonic and cosine terms are nonnegative for every configuration;
  * `ljPairEnergy_ge` — the Lennard-Jones pair term is bounded below by
    the well depth `−B²/(4A)` (complete-the-square / AM-GM);
  * `coulombPairEnergy_nonneg` — the Coulomb part is nonnegative for
    like-signed charges;
  * `torsionTerm_le` — the torsion term lies in `[0, V_n]`;
  * `bondTerm_eq_zero`, `angleTerm_eq_zero`, `torsionTerm_eq_zero` —
    exact attainment of the per-term minimum at the reference bond
    length, reference angle, and the phase minimum `cos(nφ−γ) = −1`;
  * `stericEnergy_congr` — the steric energy depends only on the nuclear
    coordinates (no electronic degrees of freedom are represented);
  * `nonbondedEnergy_ge` and `nonbondedEnergy_empty` — the nonbonded sum
    over allowed pairs is bounded below by the sum of the per-pair well
    depths, and vanishes when every pair is excluded.

  No physical premise beyond the card's definitions is used here; the
  parameter sign conventions enter only through the `ForceField` fields.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace MM

variable {ι : Type*} (ff : ForceField ι) (x : Pos ι)

/-! ## Nonnegativity of the bonded and torsional terms -/

/-- 谐振键伸缩项非负（中文）：`½ k_r (r − r₀)² ≥ 0`，由 `k_r > 0` 与平方非负。

The harmonic bond-stretching term is nonnegative: `½ k_r (r − r₀)² ≥ 0`,
by `k_r > 0` (a `ForceField` field) and nonnegativity of squares. -/
theorem bondTerm_nonneg (b : ι × ι) : 0 ≤ bondTerm ff x b := by
  refine mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (ff.bondK_pos b))) ?_
  exact sq_nonneg _

/-- 谐振键角弯曲项非负（中文）：`½ k_θ (θ − θ₀)² ≥ 0`，由 `k_θ > 0` 与平方非负。

The harmonic angle-bending term is nonnegative: `½ k_θ (θ − θ₀)² ≥ 0`,
by `k_θ > 0` and nonnegativity of squares. -/
theorem angleTerm_nonneg (a : ι × ι × ι) : 0 ≤ angleTerm ff x a := by
  refine mul_nonneg (mul_nonneg (by norm_num) (le_of_lt (ff.angleK_pos a))) ?_
  exact sq_nonneg _

/-- 余弦扭转项非负（中文）：`1 + cos ≥ 0`，故 `(V_n/2)[1 + cos(nφ − γ)] ≥ 0`。

The cosine torsional term is nonnegative: `1 + cos ≥ 0`, so
`(V_n/2)[1 + cos(nφ − γ)] ≥ 0` for `V_n ≥ 0`. -/
theorem torsionTerm_nonneg (t : ι × ι × ι × ι) : 0 ≤ torsionTerm ff x t := by
  refine mul_nonneg (div_nonneg (ff.Vn_nonneg t) (by norm_num)) ?_
  have := Real.neg_one_le_cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t)
  linarith

/-- 扭转项上界（中文）：`(V_n/2)[1 + cos(nφ − γ)] ≤ V_n`，由 `cos ≤ 1`。

Upper bound on the torsion term: `(V_n/2)[1 + cos(nφ − γ)] ≤ V_n`,
by `cos ≤ 1`. -/
theorem torsionTerm_le (t : ι × ι × ι × ι) : torsionTerm ff x t ≤ ff.Vn t := by
  have h2 : 1 + Real.cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t) ≤ 2 := by
    have := Real.cos_le_one ((ff.period t : ℝ) * torsionAngle x t - ff.phase t)
    linarith
  calc torsionTerm ff x t
      = ff.Vn t / 2 * (1 + Real.cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t)) :=
        rfl
    _ ≤ ff.Vn t / 2 * 2 :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (ff.Vn_nonneg t) (by norm_num))
    _ = ff.Vn t := by ring

/-! ## The Lennard-Jones well depth -/

/-- LJ 对势下界（中文）：`A/r^12 − B/r^6 ≥ −B²/(4A)`。代数恒等式
`A u² − B u = A (u − B/(2A))² − B²/(4A)`（`u = r⁻⁶`，`A > 0` 来自力场字段）
给出完全平方非负性；`r = 0` 时按 Lean 的 `0/0 = 0` 约定 LJ 部分为 `0`，
不等式仍成立。

Lower bound for the Lennard-Jones pair term: `A/r^12 − B/r^6 ≥ −B²/(4A)`.
The algebraic identity `A u² − B u = A (u − B/(2A))² − B²/(4A)` with
`u = r⁻⁶` (and `A > 0` from the force field field) gives a complete
square; at `r = 0` the Lean convention `0/0 = 0` makes the LJ part `0`
and the inequality still holds. -/
theorem ljPairEnergy_ge (p : ι × ι) :
    -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) ≤ ljPairEnergy ff x p := by
  have hA : 0 < ff.ljA p := ff.ljA_pos p
  by_cases h0 : dist (x p.1) (x p.2) = 0
  · have hz : ljPairEnergy ff x p = 0 := by simp [ljPairEnergy, h0]
    have h3 : 0 ≤ (ff.ljB p) ^ 2 / (4 * ff.ljA p) :=
      div_nonneg (sq_nonneg (ff.ljB p)) (by positivity)
    rw [hz]
    exact neg_nonpos.mpr h3
  · have hd : 0 < dist (x p.1) (x p.2) := dist_pos.mpr (dist_ne_zero.mp h0)
    have hd6 : 0 < dist (x p.1) (x p.2) ^ 6 := pow_pos hd 6
    have hsplit : ljPairEnergy ff x p
        = ff.ljA p * (dist (x p.1) (x p.2) ^ 6)⁻¹ * (dist (x p.1) (x p.2) ^ 6)⁻¹
          - ff.ljB p * (dist (x p.1) (x p.2) ^ 6)⁻¹ := by
      rw [ljPairEnergy]
      have h12 : dist (x p.1) (x p.2) ^ 12
          = dist (x p.1) (x p.2) ^ 6 * dist (x p.1) (x p.2) ^ 6 := by ring
      rw [h12]
      field_simp
    have key : ff.ljA p * (dist (x p.1) (x p.2) ^ 6)⁻¹ * (dist (x p.1) (x p.2) ^ 6)⁻¹
        - ff.ljB p * (dist (x p.1) (x p.2) ^ 6)⁻¹
        = ff.ljA p * ((dist (x p.1) (x p.2) ^ 6)⁻¹ - ff.ljB p / (2 * ff.ljA p)) ^ 2
          - (ff.ljB p) ^ 2 / (4 * ff.ljA p) := by
      field_simp
      ring
    have hsquare : 0 ≤ ff.ljA p * ((dist (x p.1) (x p.2) ^ 6)⁻¹
        - ff.ljB p / (2 * ff.ljA p)) ^ 2 :=
      mul_nonneg hA.le (sq_nonneg _)
    rw [hsplit, key]
    exact le_add_of_nonneg_left hsquare

/-- LJ 对势在井底取值（中文）：若 `r^6 = 2A/B`，则 `A/r^12 − B/r^6 = −B²/(4A)`。

The Lennard-Jones pair term attains its well depth: if `r^6 = 2A/B`, then
`A/r^12 − B/r^6 = −B²/(4A)`. -/
theorem ljPairEnergy_eq_of_dist_pow_six_eq (p : ι × ι) (hb : 0 < ff.ljB p)
    (h : dist (x p.1) (x p.2) ^ 6 = 2 * ff.ljA p / ff.ljB p) :
    ljPairEnergy ff x p = -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) := by
  have hA : 0 < ff.ljA p := ff.ljA_pos p
  have hd6ne : dist (x p.1) (x p.2) ^ 6 ≠ 0 := by
    rw [h]
    exact div_ne_zero (by positivity) (by positivity)
  have hd : dist (x p.1) (x p.2) ≠ 0 := fun hz => hd6ne (by simp [hz])
  have h12 : dist (x p.1) (x p.2) ^ 12
      = dist (x p.1) (x p.2) ^ 6 * dist (x p.1) (x p.2) ^ 6 := by ring
  rw [ljPairEnergy, h12, h]
  field_simp
  ring

/-! ## The Coulomb part -/

/-- 库仑项非负（中文）：同号（或零）电荷 `0 ≤ q_i q_j` 时，
`q_i q_j/(4πε₀ r) ≥ 0`；`r = 0` 时依约定为 `0`。

The Coulomb part is nonnegative for like-signed charges `0 ≤ q_i q_j`:
`q_i q_j/(4πε₀ r) ≥ 0`; at `r = 0` the convention makes it `0`. -/
theorem coulombPairEnergy_nonneg (p : ι × ι) (h : 0 ≤ ff.q p.1 * ff.q p.2) :
    0 ≤ coulombPairEnergy ff x p := by
  by_cases h0 : dist (x p.1) (x p.2) = 0
  · simp [coulombPairEnergy, h0]
  · have hpi : 0 < Real.pi := Real.pi_pos
    have he : 0 < ff.epsilon0 := ff.epsilon0_pos
    have hd : 0 < dist (x p.1) (x p.2) := dist_pos.mpr (dist_ne_zero.mp h0)
    refine div_nonneg h ?_
    have h41 : (0:ℝ) < 4 * Real.pi := by positivity
    have h42 : (0:ℝ) < 4 * Real.pi * ff.epsilon0 := mul_pos h41 he
    exact le_of_lt (mul_pos h42 hd)

/-- 非键对势下界（中文）：同号电荷下 `A/r^12 − B/r^6 + q_iq_j/(4πε₀r) ≥ −B²/(4A)`。

Lower bound for the nonbonded pair energy with like-signed charges:
`A/r^12 − B/r^6 + q_iq_j/(4πε₀r) ≥ −B²/(4A)`. -/
theorem nonbondedPairEnergy_ge (p : ι × ι) (h : 0 ≤ ff.q p.1 * ff.q p.2) :
    -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) ≤ nonbondedPairEnergy ff x p := by
  have h1 : -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) ≤ ljPairEnergy ff x p := ljPairEnergy_ge ff x p
  have h2 : 0 ≤ coulombPairEnergy ff x p := coulombPairEnergy_nonneg ff x p h
  exact h1.trans (le_add_of_nonneg_right h2)

/-! ## Exact attainment of the per-term minima -/

/-- 键伸缩项在参考键长处取零（中文）：`r = r₀` 时键项为 `0`。

The bond term vanishes exactly at the reference bond length: if
`r = r₀` then the bond term is `0`. -/
theorem bondTerm_eq_zero (b : ι × ι)
    (h : dist (x b.1) (x b.2) = ff.bondR0 b) : bondTerm ff x b = 0 := by
  simp [bondTerm, h]

/-- 键角项在参考键角处取零（中文）：`θ = θ₀` 时角项为 `0`。

The angle term vanishes exactly at the reference angle: if `θ = θ₀`
then the angle term is `0`. -/
theorem angleTerm_eq_zero (a : ι × ι × ι)
    (h : bondAngle x a = ff.angleT0 a) : angleTerm ff x a = 0 := by
  simp [angleTerm, h]

/-- 扭转项在相位极小处取零（中文）：`cos(nφ − γ) = −1` 时扭转项为 `0`。

The torsion term vanishes exactly at the phase minimum: if
`cos(nφ − γ) = −1` then the torsion term is `0`. -/
theorem torsionTerm_eq_zero (t : ι × ι × ι × ι)
    (h : Real.cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t) = -1) :
    torsionTerm ff x t = 0 := by
  simp [torsionTerm, h]

/-! ## Sums of the term classes -/

/-- 键能量和非负（中文）。The bond energy sum is nonnegative. -/
theorem bondEnergy_nonneg : 0 ≤ bondEnergy ff x :=
  Finset.sum_nonneg (fun b _ => bondTerm_nonneg ff x b)

/-- 角能量和非负（中文）。The angle energy sum is nonnegative. -/
theorem angleEnergy_nonneg : 0 ≤ angleEnergy ff x :=
  Finset.sum_nonneg (fun a _ => angleTerm_nonneg ff x a)

/-- 扭转能量和非负（中文）。The torsion energy sum is nonnegative. -/
theorem torsionEnergy_nonneg : 0 ≤ torsionEnergy ff x :=
  Finset.sum_nonneg (fun t _ => torsionTerm_nonneg ff x t)

/-- 非键能量和被井深之和下界（中文）：同号电荷时
`−∑_p B²/(4A) ≤ 非键能量和`。

The nonbonded energy sum is bounded below by the sum of the well depths,
for like-signed charges: `−∑_p B²/(4A) ≤ nonbondedEnergy ff x`. -/
theorem nonbondedEnergy_ge (h : ∀ p ∈ ff.nonbonded, 0 ≤ ff.q p.1 * ff.q p.2) :
    -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p)) ≤ nonbondedEnergy ff x := by
  have : ∀ p ∈ ff.nonbonded,
      -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) ≤ nonbondedPairEnergy ff x p :=
    fun p hp => nonbondedPairEnergy_ge ff x p (h p hp)
  calc -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p))
      = ∑ p ∈ ff.nonbonded, -((ff.ljB p) ^ 2 / (4 * ff.ljA p)) :=
        (Finset.sum_neg_distrib (fun p => (ff.ljB p) ^ 2 / (4 * ff.ljA p))).symm
    _ ≤ nonbondedEnergy ff x := Finset.sum_le_sum this

/-- 全部排除时非键能量为零（中文）：`nonbonded = ∅` 则非键和为 `0`——被
排除的原子对不贡献能量，即卡片所称「仅对非键排除规则所允许原子对计算」。

The nonbonded energy vanishes when every pair is excluded
(`nonbonded = ∅`): excluded pairs contribute nothing, i.e. the card's
nonbonded terms are counted only for pairs allowed by the exclusion
rules. -/
theorem nonbondedEnergy_empty (h : ff.nonbonded = ∅) : nonbondedEnergy ff x = 0 := by
  simp [nonbondedEnergy, h]

/-! ## Dependence on the nuclear coordinates only -/

/-- 位阻能仅依赖核坐标（中文）：若两构型每个原子位置相同，则位阻能相同。
这是卡片「不显式处理电子自由度」的形式化对应：`V` 只是核坐标的函数。

The steric energy depends on the nuclear coordinates only: identical
atomic positions give identical steric energies.  This is the formal
counterpart of the card's claim that no electronic degrees of freedom
are treated explicitly — `V` is a function of the nuclear coordinates
alone. -/
theorem stericEnergy_congr {y : Pos ι} (h : ∀ i, x i = y i) :
    stericEnergy ff x = stericEnergy ff y := by
  have he : x = y := funext h
  subst he
  rfl

end MM
end RightInterfacePart1

section RightInterfacePart2
/-
  Theory TH-000085 — Molecular-Mechanics Force Field (MM, 分子力学力场)
  Calculus module: Fermat's interior-extremum theorem in the form needed
  by the card's claim "minimizing V gives an equilibrium geometry", and
  the equilibrium theorem for the steric energy.

  Key content:
  * `hasDerivAt_eq_zero_of_isLocalMin` — Fermat's lemma for `ℝ → ℝ`:
    at a local minimum every existing derivative vanishes.  The proof is
    a one-sided limit argument (`HasDerivAt.tendsto_slope_zero_right/left`
    plus sign persistence of limits), not a definitional unfolding.
  * `continuous_updateVec`, `continuous_updateCoord` — the coordinate
    displacement maps are continuous, so a local minimum of `V` pulls back
    to a local minimum of every coordinate slice
    (`isLocalMin_comp_updateCoord`).
  * `isEquilibrium_of_isLocalMin` — if `x` is a local minimizer of the
    steric energy and every coordinate slice is differentiable at `x`,
    then `x` is an equilibrium geometry (all `3|ι|` coordinate
    derivatives vanish).  The differentiability hypotheses are explicit
    theorem assumptions; their satisfiability is demonstrated by the
    concrete witness in `Statements.lean`.  The card's claim is
    formalized exactly under these hypotheses and in no stronger form.
  * `dist_vec_eq_sqrt` and `differentiableAt_dist_updateVec` — the
    differentiability of the atomic-distance slice at noncoincident
    configurations, used to discharge the differentiability hypotheses
    for the concrete witness.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

open Filter WithLp

namespace MM

/-- 费马内点定理（一维，中文）：若 `f` 在 `x` 处可导且 `x` 是局部极小点，
则导数为零。证明用单侧斜率极限的符号保持性：右极限非负、左极限非正。

Fermat's interior extremum theorem in one variable: if `f` is
differentiable at `x` and `x` is a local minimum, the derivative is zero.
The proof is the one-sided limit argument — the right slope limit is
nonnegative and the left slope limit is nonpositive — not a definitional
unfolding. -/
theorem hasDerivAt_eq_zero_of_isLocalMin {f : ℝ → ℝ} {x f' : ℝ}
    (h : HasDerivAt f f' x) (hm : IsLocalMin f x) : f' = 0 := by
  have hc : Continuous (fun t : ℝ => x + t) := continuous_const.add continuous_id
  have hcont : Tendsto (fun t : ℝ => x + t) (nhds 0) (nhds x) := by
    have h : Tendsto (fun t : ℝ => x + t) (nhds 0) (nhds (x + 0)) :=
      (hc.continuousAt (x := 0)).tendsto
    rwa [add_zero] at h
  have hev : ∀ᶠ y in nhds x, f x ≤ f y := hm
  have hmin : ∀ᶠ t in (nhds (0:ℝ)), f x ≤ f (x + t) :=
    hcont.eventually hev
  have hge : 0 ≤ f' := by
    refine ge_of_tendsto h.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin, hmin.filter_mono (nhdsWithin_le_nhds)]
      with t ht hmin_t
    simp only [smul_eq_mul]
    exact mul_nonneg (le_of_lt (inv_pos.2 ht)) (sub_nonneg.2 hmin_t)
  have hle : f' ≤ 0 := by
    refine le_of_tendsto h.tendsto_slope_zero_left ?_
    filter_upwards [self_mem_nhdsWithin, hmin.filter_mono (nhdsWithin_le_nhds)]
      with t ht hmin_t
    simp only [smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (inv_lt_zero.mpr ht))
      (sub_nonneg.2 hmin_t)
  exact le_antisymm hle hge

/-- 坐标替换连续性（中文）：固定向量 `v`、坐标 `c`，`t ↦ updateVec v c t`
连续（分量为恒同或常值）。

Continuity of the coordinate replacement: for fixed `v` and `c`, the map
`t ↦ updateVec v c t` is continuous (each component is the identity or a
constant). -/
theorem continuous_updateVec (v : Vec) (c : Fin 3) :
    Continuous (fun t : ℝ => updateVec v c t) := by
  refine ((PiLp.continuous_toLp _ _).comp ?_)
  have hcomp : Continuous (Function.update (ofLp v) c) := by
    have hfun : Function.update (ofLp v) c
        = fun (t : ℝ) (k : Fin 3) => if k = c then t else v k := by
      funext t k
      simp [Function.update_apply]
    rw [hfun]
    exact continuous_pi fun k => by
      by_cases hk : k = c
      · have heq : (fun t : ℝ => (if k = c then t else v k)) = (fun t : ℝ => t) := by
          simp [hk]
        rw [heq]
        exact continuous_id
      · have heq : (fun t : ℝ => (if k = c then t else v k)) = (fun _ : ℝ => v k) := by
          simp [hk]
        rw [heq]
        exact continuous_const
  exact hcomp

/-- 坐标位移连续性（中文）：固定构型 `x`、原子 `i`、坐标 `c`，
`t ↦ updateCoord x i c t` 连续。

Continuity of the coordinate displacement: for fixed configuration `x`,
atom `i` and coordinate `c`, the map `t ↦ updateCoord x i c t` is
continuous. -/
theorem continuous_updateCoord {ι : Type*} [DecidableEq ι] (x : Pos ι) (i : ι) (c : Fin 3) :
    Continuous (fun t : ℝ => updateCoord x i c t) := by
  have hmain : Continuous (updateCoord x i c) := by
    have hfun : (updateCoord x i c)
        = fun (t : ℝ) (j : ι) => if j = i then updateVec (x i) c t else x j := by
      funext t j
      by_cases hj : j = i
      · subst hj
        simp [updateCoord_apply_self]
      · have hif : (if j = i then updateVec (x i) c t else x j) = x j := by
          simp [hj]
        rw [hif]
        exact updateCoord_apply_of_ne x i j c t hj
    rw [hfun]
    exact continuous_pi fun j => by
      by_cases hj : j = i
      · have heq : (fun t : ℝ => (if j = i then updateVec (x i) c t else x j))
            = (fun t : ℝ => updateVec (x i) c t) := by
          simp [hj]
        rw [heq]
        exact continuous_updateVec _ _
      · have heq : (fun t : ℝ => (if j = i then updateVec (x i) c t else x j))
            = (fun _ : ℝ => x j) := by
          simp [hj]
        rw [heq]
        exact continuous_const
  exact hmain

/-- 局部极小沿坐标切片的回拉（中文）：若 `V` 在 `x` 处取局部极小，则
`V ∘ (updateCoord x i c ·)` 在 `(x i) c` 处取局部极小。

Pullback of the local minimum along a coordinate slice: if `V` has a
local minimum at `x`, then `V ∘ (updateCoord x i c ·)` has a local
minimum at `(x i) c`. -/
theorem isLocalMin_comp_updateCoord {ι : Type*} [DecidableEq ι] (ff : ForceField ι)
    {x : Pos ι} (hmin : IsLocalMin (stericEnergy ff) x) (i : ι) (c : Fin 3) :
    IsLocalMin (fun t => stericEnergy ff (updateCoord x i c t)) ((x i) c) := by
  have hcont : ContinuousAt (fun t : ℝ => updateCoord x i c t) ((x i) c) :=
    (continuous_updateCoord x i c).continuousAt
  have hev : ∀ᶠ y in nhds x, stericEnergy ff x ≤ stericEnergy ff y := hmin
  have h2 : Filter.Tendsto (fun t : ℝ => updateCoord x i c t)
      (nhds ((x i) c)) (nhds x) := by
    have h3 := hcont.tendsto
    rw [updateCoord_at_t0] at h3
    exact h3
  have hev2 : ∀ᶠ t in nhds ((x i) c),
      stericEnergy ff x ≤ stericEnergy ff (updateCoord x i c t) :=
    h2.eventually hev
  show ∀ᶠ t in nhds ((x i) c),
      stericEnergy ff (updateCoord x i c ((x i) c))
        ≤ stericEnergy ff (updateCoord x i c t)
  rw [updateCoord_at_t0]
  exact hev2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- 主定理一（平衡构型，中文）：若 `x` 是位阻能的局部极小点，且每个原子
坐标切片 `t ↦ V(updateCoord x i c t)` 在 `(x i) c` 处可导，则 `x` 是平衡
构型：全部 `3|ι|` 个坐标导数为零。这是卡片「对核坐标极小化 V 即得平衡
几何构型」的形式化对应。可导性是显式定理假设，其可满足性由具体 witness
示例证明。证明由费马内点定理逐坐标完成，非定义展开。

Primary theorem (equilibrium): if `x` is a local minimizer of the steric
energy and every atomic coordinate slice
`t ↦ V(updateCoord x i c t)` is differentiable at `(x i) c`, then `x` is
an equilibrium geometry: all `3|ι|` coordinate derivatives vanish.  This
formalizes the card's claim that minimizing `V` with respect to the
nuclear coordinates gives an equilibrium geometry.  Differentiability is
an explicit theorem hypothesis whose satisfiability is demonstrated by
the concrete witness.  The proof applies Fermat's lemma coordinate by
coordinate — not a definitional unfolding. -/
theorem isEquilibrium_of_isLocalMin (ff : ForceField ι) {x : Pos ι}
    (hmin : IsLocalMin (stericEnergy ff) x)
    (hd : ∀ (i : ι) (c : Fin 3),
      DifferentiableAt ℝ (fun t => stericEnergy ff (updateCoord x i c t)) ((x i) c)) :
    IsEquilibriumGeometry ff x := by
  intro i c
  have hFermat := hasDerivAt_eq_zero_of_isLocalMin
    ((hd i c).hasDerivAt) (isLocalMin_comp_updateCoord ff hmin i c)
  exact (hd i c).hasDerivAt.congr_deriv hFermat

/-! ## Differentiability of the distance slice -/

/-- 向量距离的分量公式（中文）：`dist a b = √(∑_k (a_k − b_k)²)`。

Component formula for the distance on `Vec`:
`dist a b = √(∑_k (a_k − b_k)²)`. -/
lemma dist_vec_eq_sqrt (a b : Vec) : dist a b = Real.sqrt (∑ k : Fin 3, (a k - b k) ^ 2) := by
  rw [dist_eq_norm, PiLp.norm_eq_of_L2]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by
    rw [Real.norm_eq_abs, sq_abs]
    rfl)

/-- 距离切片可导性（中文）：若 `u₀ ≠ v`，则
`t ↦ dist (updateVec u₀ c t) v` 在 `(u₀) c` 处可导——这是距离函数在
非重合构型处光滑性的坐标切片形式，用于为具体 witness 卸下可导性假设。

Differentiability of the distance slice: if `u₀ ≠ v`, then
`t ↦ dist (updateVec u₀ c t) v` is differentiable at `(u₀) c` — the
coordinate-slice form of smoothness of the distance away from coincident
configurations, used to discharge the differentiability hypotheses for
the concrete witness. -/
theorem differentiableAt_dist_updateVec {u₀ : Vec} {c : Fin 3} {v : Vec} (hne : u₀ ≠ v) :
    DifferentiableAt ℝ (fun t => dist (updateVec u₀ c t) v) ((u₀) c) := by
  -- the slice is a sum of squares of affine functions of t, under a sqrt
  have hdsummand : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun t => ((if k = c then t else u₀ k) - v k) ^ 2) ((u₀) c) := by
    intro k
    by_cases hk : k = c
    · have heq : (fun t : ℝ => ((if k = c then t else u₀ k) - v k) ^ 2)
          = (fun t : ℝ => (t - v k) ^ 2) := by simp [hk]
      rw [heq]
      exact DifferentiableAt.fun_pow
        (differentiableAt_id.sub (differentiableAt_const _)) 2
    · have heq : (fun t : ℝ => ((if k = c then t else u₀ k) - v k) ^ 2)
          = (fun t : ℝ => (u₀ k - v k) ^ 2) := by simp [hk]
      rw [heq]
      exact DifferentiableAt.fun_pow (differentiableAt_const _) 2
  have hsum : DifferentiableAt ℝ
      (fun t : ℝ => ∑ k : Fin 3, ((if k = c then t else u₀ k) - v k) ^ 2) ((u₀) c) := by
    refine DifferentiableAt.congr_of_eventuallyEq
      (DifferentiableAt.sum (u := Finset.univ) (fun k (_ : k ∈ Finset.univ) => hdsummand k)) ?_
    exact Filter.Eventually.of_forall (fun t => by
      simp only [Finset.sum_apply])
  -- the radicand is strictly positive at (u₀) c since u₀ ≠ v
  have hsumpos : 0 < ∑ k : Fin 3, ((u₀ k - v k) ^ 2) := by
    obtain ⟨k, hk⟩ : ∃ k : Fin 3, ofLp u₀ k ≠ ofLp v k :=
      not_forall.1 (fun hcon => hne (WithLp.ofLp_injective 2 (funext hcon)))
    exact Finset.sum_pos' (fun k _ => sq_nonneg _)
      ⟨k, Finset.mem_univ k, sq_pos_iff.2 (sub_ne_zero.2 hk)⟩
  have hsqrtdiff : DifferentiableAt ℝ
      (fun t : ℝ => Real.sqrt (∑ k : Fin 3, ((if k = c then t else u₀ k) - v k) ^ 2))
      ((u₀) c) := by
    have hrad : (∑ k : Fin 3, ((if k = c then (u₀) c else u₀ k) - v k) ^ 2)
        = ∑ k : Fin 3, ((u₀ k - v k) ^ 2) := by
      exact Finset.sum_congr rfl (fun k _ => by
        by_cases hk : k = c
        · rw [hk]
          simp
        · simp [hk])
    have hsqrt : DifferentiableAt ℝ Real.sqrt
        (∑ k : Fin 3, ((if k = c then (u₀) c else u₀ k) - v k) ^ 2) := by
      rw [hrad]
      exact (Real.hasDerivAt_sqrt (ne_of_gt hsumpos)).differentiableAt
    exact DifferentiableAt.comp ((u₀) c) hsqrt hsum
  refine hsqrtdiff.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => ?_))
  show dist (updateVec u₀ c t) v
      = Real.sqrt (∑ k : Fin 3, ((if k = c then t else u₀ k) - v k) ^ 2)
  rw [dist_vec_eq_sqrt]
  congr 1
  exact Finset.sum_congr rfl (fun k _ => by rw [updateVec_apply])

end MM
end RightInterfacePart2

section RightInterfacePart3
/-
  Theory TH-000085 — Molecular-Mechanics Force Field (MM, 分子力学力场)
  Proof aggregator and the global-minimization theorem.

  Theory Card (statement_zh): 分子力学把分子视为经典原子体系,原子间以经验
  力场相互作用,总势能(位阻能)为
  V=∑_bonds ½k_r(r−r₀)²+∑_angles ½k_θ(θ−θ₀)²+∑_torsions (V_n/2)[1+cos(nφ−γ)]
  +∑_{i<j}^{nonbonded}[A/r^12−B/r^6+q_iq_j/(4πε₀r)],
  包括谐振键伸缩与键角弯曲项、余弦扭转项,以及仅对力场非键排除规则所允许
  原子对计算的 van der Waals 与静电项。对核坐标极小化 V 即得平衡几何构型
  与位阻能;不显式处理电子自由度。

  This module assembles the per-term inequalities of `Proofs.Terms` into
  the global-minimization theorem `isGlobalMin_stericEnergy`: a geometry
  that simultaneously attains every term's minimum (bonds at reference
  lengths, angles at reference angles, torsions at the phase minimum
  `cos(nφ−γ) = −1`, nonbonded pairs at their Lennard-Jones well depths)
  is a global minimizer of the steric energy, and the steric energy of
  that geometry equals the sum of the per-pair well depths
  `−∑_p B²/(4A)`.  The proof is `Finset`-sum monotonicity over the four
  term classes — not a definitional unfolding.  Together with
  `Proofs.Calculus.isEquilibrium_of_isLocalMin` this captures the card's
  sentence "minimizing V gives an equilibrium geometry and the steric
  energy".  The Coulomb-sign hypothesis `hc` (like-signed charges on
  allowed pairs) is exactly what makes the classical energy bounded
  below; it is recorded in report.json (premise_gaps).

  `isLocalMin_of_forall_le` converts a global minimum into the local
  hypothesis of the equilibrium theorem.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace MM

variable {ι : Type*} [DecidableEq ι]

/-- 全局极小给出局部极小（中文）：处处极小当然是局部极小。

A global minimum is a local minimum. -/
theorem isLocalMin_of_forall_le {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (h : ∀ y, f x ≤ f y) : IsLocalMin f x :=
  Filter.Eventually.of_forall h

section
variable [Fintype ι] (ff : ForceField ι) {x : Pos ι}

omit [DecidableEq ι] [Fintype ι] in
/-- 主定理二（全局极小，中文）：若构型 `x` 同时使每一项取到各自的极小——
所有键长处于参考值 `r₀`、所有键角处于参考值 `θ₀`、所有扭转相位处于极小
`cos(nφ−γ) = −1`、所有允许非键对处于 LJ 井底（对势取值 `−B²/(4A)`）——
则 `x` 是位阻能的全局极小点，且位阻能等于井深之和
`−∑_p B²/(4A_p)`。这是卡片「对核坐标极小化 V 即得平衡几何构型与位阻能」
的可解实例形式化：证明由四类项的非负性/下界经有限和单调性完成，非定义
展开。同号电荷假设 `hc` 是经典能量有下界的确切条件（记录于 premise_gaps）。

Primary theorem (global minimum): if the configuration `x` simultaneously
minimizes every term — all bonds at reference lengths `r₀`, all angles at
reference `θ₀`, all torsion phases at the minimum `cos(nφ−γ) = −1`, and
all allowed nonbonded pairs at their Lennard-Jones well depths (pair
energy `−B²/(4A)`) — then `x` is a global minimizer of the steric energy
and the steric energy equals the sum of the well depths `−∑_p B²/(4A_p)`.
This formalizes the card's "minimizing V gives an equilibrium geometry
and the steric energy" in its exactly-solvable instance.  The proof
composes the per-term nonnegativity/lower bounds by finite-sum
monotonicity — not a definitional unfolding.  The like-signed-charge
hypothesis `hc` is exactly what makes the classical energy bounded below
(recorded in premise_gaps). -/
theorem isGlobalMin_stericEnergy (x : Pos ι)
    (hb : ∀ b ∈ ff.bonds, dist (x b.1) (x b.2) = ff.bondR0 b)
    (ha : ∀ a ∈ ff.angles, bondAngle x a = ff.angleT0 a)
    (ht : ∀ t ∈ ff.torsions,
      Real.cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t) = -1)
    (hp : ∀ p ∈ ff.nonbonded,
      nonbondedPairEnergy ff x p = -((ff.ljB p) ^ 2 / (4 * ff.ljA p)))
    (hc : ∀ p ∈ ff.nonbonded, 0 ≤ ff.q p.1 * ff.q p.2) :
    (∀ y : Pos ι, stericEnergy ff x ≤ stericEnergy ff y) ∧
      stericEnergy ff x = -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p)) := by
  -- the value of the steric energy at x
  have hvx : stericEnergy ff x
      = -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p)) := by
    have hbond : bondEnergy ff x = 0 := by
      refine Finset.sum_eq_zero (fun b hb' => ?_)
      exact bondTerm_eq_zero ff x b (hb b hb')
    have hang : angleEnergy ff x = 0 := by
      refine Finset.sum_eq_zero (fun a ha' => ?_)
      exact angleTerm_eq_zero ff x a (ha a ha')
    have htors : torsionEnergy ff x = 0 := by
      refine Finset.sum_eq_zero (fun t ht' => ?_)
      exact torsionTerm_eq_zero ff x t (ht t ht')
    have hnb : nonbondedEnergy ff x
        = -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p)) := by
      rw [nonbondedEnergy, Finset.sum_congr rfl (fun p hp' => hp p hp')]
      exact Finset.sum_neg_distrib (fun p => (ff.ljB p) ^ 2 / (4 * ff.ljA p))
    rw [stericEnergy, hbond, hang, htors, hnb]
    ring
  refine ⟨fun y => ?_, hvx⟩
  -- lower bound for every configuration y
  have h1 := bondEnergy_nonneg ff y
  have h2 := angleEnergy_nonneg ff y
  have h3 := torsionEnergy_nonneg ff y
  have h4 := nonbondedEnergy_ge ff y hc
  rw [hvx]
  simp only [stericEnergy]
  linarith

end

end MM
end RightInterfacePart3

section RightInterfacePart4
/-
  Theory TH-000085 — Molecular-Mechanics Force Field (MM, 分子力学力场)
  Statements module: the card-level bundled result and concrete
  non-triviality witnesses.

  Theory Card (statement_zh): 分子力学把分子视为经典原子体系,原子间以经验
  力场相互作用,总势能(位阻能)为
  V=∑_bonds ½k_r(r−r₀)²+∑_angles ½k_θ(θ−θ₀)²+∑_torsions (V_n/2)[1+cos(nφ−γ)]
  +∑_{i<j}^{nonbonded}[A/r^12−B/r^6+q_iq_j/(4πε₀r)],
  包括谐振键伸缩与键角弯曲项、余弦扭转项,以及仅对力场非键排除规则所允许
  原子对计算的 van der Waals 与静电项。对核坐标极小化 V 即得平衡几何构型
  与位阻能;不显式处理电子自由度。

  Results:
  * `minimization_gives_equilibrium_geometry` — the card's sentence as a
    bundled theorem: a configuration minimizing every term of `V` is a
    global minimizer, its steric energy is the sum of the well depths,
    and (under coordinate-slice differentiability) it is an equilibrium
    geometry;
  * concrete non-triviality witnesses in `MM.Examples`:
    - a two-atom model (one bond + one allowed nonbonded pair) whose
      reference geometry is a global minimizer with steric energy
      exactly `−1`, whose coordinate slices are provably differentiable,
      and which is therefore an equilibrium geometry — discharging the
      differentiability hypotheses of the equilibrium theorem;
    - an exclusion witness: the same molecule with the pair excluded has
      steric energy `0 ≠ −1`, i.e. the nonbonded exclusion rule changes
      the energy exactly as the card states;
    - a four-atom model with all four term classes (bonds, angle,
      torsion, allowed nonbonded pair) simultaneously minimized — a
      global minimizer with steric energy exactly `−1/27`.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace MM

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- 卡片主句的捆绑定理（中文）：对核坐标极小化 V 即得平衡几何构型与
位阻能。形式化为：若构型 `x` 使每一项取到各自极小（键长处于 `r₀`、键角
处于 `θ₀`、扭转相位处于 `cos(nφ−γ) = −1`、允许非键对处于 LJ 井底
`−B²/(4A)`，且允许对电荷同号），则 (i) `x` 是位阻能的全局极小点，(ii)
位阻能等于井深之和 `−∑_p B²/(4A_p)`，(iii) 在坐标切片可导时 `x` 是平衡
几何构型（全部坐标导数为零）。

The card's sentence as a bundled theorem: minimizing `V` with respect to
the nuclear coordinates gives an equilibrium geometry and the steric
energy.  Formalized: if `x` simultaneously minimizes every term (bonds at
`r₀`, angles at `θ₀`, torsion phases at `cos(nφ−γ) = −1`, allowed
nonbonded pairs at the Lennard-Jones well depths `−B²/(4A)`, with
like-signed charges on allowed pairs), then (i) `x` is a global minimizer
of the steric energy, (ii) the steric energy equals the sum of the well
depths `−∑_p B²/(4A_p)`, and (iii) under coordinate-slice
differentiability `x` is an equilibrium geometry (all coordinate
derivatives vanish). -/
theorem minimization_gives_equilibrium_geometry (ff : ForceField ι) (x : Pos ι)
    (hb : ∀ b ∈ ff.bonds, dist (x b.1) (x b.2) = ff.bondR0 b)
    (ha : ∀ a ∈ ff.angles, bondAngle x a = ff.angleT0 a)
    (ht : ∀ t ∈ ff.torsions,
      Real.cos ((ff.period t : ℝ) * torsionAngle x t - ff.phase t) = -1)
    (hp : ∀ p ∈ ff.nonbonded,
      nonbondedPairEnergy ff x p = -((ff.ljB p) ^ 2 / (4 * ff.ljA p)))
    (hc : ∀ p ∈ ff.nonbonded, 0 ≤ ff.q p.1 * ff.q p.2)
    (hd : ∀ (i : ι) (c : Fin 3),
      DifferentiableAt ℝ (fun t => stericEnergy ff (updateCoord x i c t)) ((x i) c)) :
    (∀ y : Pos ι, stericEnergy ff x ≤ stericEnergy ff y)
      ∧ stericEnergy ff x = -(∑ p ∈ ff.nonbonded, (ff.ljB p) ^ 2 / (4 * ff.ljA p))
      ∧ IsEquilibriumGeometry ff x := by
  obtain ⟨h1, h2⟩ := isGlobalMin_stericEnergy ff x hb ha ht hp hc
  exact ⟨h1, h2, isEquilibrium_of_isLocalMin ff (isLocalMin_of_forall_le h1) hd⟩

namespace Examples

/-! ## A two-atom witness: bond + allowed nonbonded pair -/

/-- 双原子 witness 模型（中文）：一根键 `(0, 1)`（`k_r = r₀ = 1`），一个
允许非键对 `(0, 1)`（`A = 1, B = 2`），电荷为零，`ε₀ = 1`；键角与扭转
集合为空。

Two-atom witness model: one bond `(0, 1)` with `k_r = r₀ = 1`, one
allowed nonbonded pair `(0, 1)` with `A = 1, B = 2`, zero charges,
`ε₀ = 1`; empty angle and torsion sets. -/
noncomputable def ff2 : ForceField (Fin 2) where
  bonds := {(0, 1)}
  angles := ∅
  torsions := ∅
  nonbonded := {(0, 1)}
  bondK _ := 1
  bondR0 _ := 1
  angleK _ := 1
  angleT0 _ := 1
  Vn _ := 2
  period _ := 2
  phase _ := 0
  ljA _ := 1
  ljB _ := 2
  q _ := 0
  epsilon0 := 1
  bondK_pos := by intro _; norm_num
  angleK_pos := by intro _; norm_num
  Vn_nonneg := by intro _; norm_num
  ljA_pos := by intro _; norm_num
  ljB_nonneg := by intro _; norm_num
  epsilon0_pos := by norm_num

/-- Witness geometry: atom 0 at the origin, atom 1 one unit away. -/
def x2 : Pos (Fin 2) := fun i => if i = 0 then vec3 0 0 0 else vec3 1 0 0

@[simp] theorem x2_0 : x2 0 = vec3 0 0 0 := by simp [x2]
@[simp] theorem x2_1 : x2 1 = vec3 1 0 0 := by simp [x2]

/-- 两 witness 原子距离为 1（即处于参考键长）。

The witness bond distance is `1`, the reference bond length. -/
theorem x2_dist : dist (x2 0) (x2 1) = 1 := by
  rw [x2_0, x2_1, dist_vec_eq_sqrt]
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- witness 两原子不重合（中文）。The two witness atoms are distinct. -/
theorem x2_ne : vec3 0 0 0 ≠ vec3 1 0 0 := by
  intro h
  have h0 := congrArg (fun w : Vec => w 0) h
  simp at h0

/-- witness 的非键对能量在参考几何取井底值（中文）：`1/1^12 − 2/1^6 + 0
= −1 = −B²/(4A)`。

The witness nonbonded pair energy at the reference geometry attains its
well depth: `1/1^12 − 2/1^6 + 0 = −1 = −B²/(4A)`. -/
theorem twoAtom_pairEnergy :
    nonbondedPairEnergy ff2 x2 (0, 1) = -((ff2.ljB (0, 1)) ^ 2 / (4 * ff2.ljA (0, 1))) := by
  simp only [nonbondedPairEnergy, ljPairEnergy, coulombPairEnergy, x2_dist]
  simp only [ff2]
  norm_num

/-- 双原子 witness 的位阻能恰为 `−1`（中文）：键项为零（在参考键长），
非键对处于 LJ 井底 `−1`。

The steric energy of the two-atom witness is exactly `−1`: the bond term
vanishes at the reference length and the nonbonded pair sits at its
Lennard-Jones well depth `−1`. -/
theorem twoAtom_stericEnergy : stericEnergy ff2 x2 = -1 := by
  simp only [stericEnergy, bondEnergy, angleEnergy, torsionEnergy, nonbondedEnergy, ff2,
    Finset.sum_empty, Finset.sum_singleton, bondTerm, nonbondedPairEnergy, ljPairEnergy,
    coulombPairEnergy, x2_dist]
  norm_num

/-- 双原子 witness 是全局极小（中文）：由主定理二（键处于参考键长、允许
对处于井底、同号电荷）。

The two-atom witness is a global minimizer, by the global-minimum theorem
(bond at the reference length, the allowed pair at its well depth,
like-signed charges). -/
theorem twoAtom_isGlobalMin : ∀ y : Pos (Fin 2), stericEnergy ff2 x2 ≤ stericEnergy ff2 y :=
  (isGlobalMin_stericEnergy ff2 x2
    (fun b hb => by
      rcases Finset.mem_singleton.mp hb with rfl
      rw [x2_dist]
      rfl)
    (fun a ha => absurd ha (Finset.notMem_empty a))
    (fun t ht => absurd ht (Finset.notMem_empty t))
    (fun p hp => by
      rcases Finset.mem_singleton.mp hp with rfl
      exact twoAtom_pairEnergy)
    (fun p hp => by
      rcases Finset.mem_singleton.mp hp with rfl
      simp only [ff2]
      norm_num)).1

/-- witness 对势型函数在 `r ≠ 0` 处可导（中文）：
`r ↦ ½(r − r₀)² + A/r^12 − B/r^6` 在 witness 数值下的光滑性。

The witness pair-energy profile is differentiable away from `r = 0`. -/
theorem differentiableAt_pairF {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ
      (fun r : ℝ => 1 / 2 * (1:ℝ) * (r - 1) ^ 2 + 1 / r ^ 12 - 2 / r ^ 6) r := by
  have hpow12 : DifferentiableAt ℝ (fun r : ℝ => r ^ 12) r := differentiableAt_id.pow 12
  have hpow6 : DifferentiableAt ℝ (fun r : ℝ => r ^ 6) r := differentiableAt_id.pow 6
  have hden12 : (fun r : ℝ => r ^ 12) r ≠ 0 := pow_ne_zero 12 hr
  have hden6 : (fun r : ℝ => r ^ 6) r ≠ 0 := pow_ne_zero 6 hr
  have h1 : DifferentiableAt ℝ (fun r : ℝ => 1 / r ^ 12) r :=
    DifferentiableAt.div (differentiableAt_const 1) hpow12 hden12
  have h2 : DifferentiableAt ℝ (fun r : ℝ => 2 / r ^ 6) r :=
    DifferentiableAt.div (differentiableAt_const 2) hpow6 hden6
  refine (DifferentiableAt.add ?_ h1).sub h2
  exact (differentiableAt_const ((1:ℝ) / 2 * 1)).mul
    (DifferentiableAt.fun_pow (differentiableAt_id.sub (differentiableAt_const 1)) 2)

/-- 双原子 witness 的坐标切片可导（中文）：对每个原子 `i` 与坐标 `c`，
切片 `t ↦ V(updateCoord x2 i c t)` 在 `(x2 i) c` 处可导——距离函数在
两原子不重合处光滑（`differentiableAt_dist_updateVec`），对势型函数在
`r ≠ 0` 处光滑（`differentiableAt_pairF`）。这就卸下了平衡定理的全部
可导性假设。

Every coordinate slice of the two-atom witness is differentiable: for
each atom `i` and coordinate `c`, the slice
`t ↦ V(updateCoord x2 i c t)` is differentiable at `(x2 i) c` — the
distance is smooth away from coincident atoms
(`differentiableAt_dist_updateVec`) and the pair profile is smooth away
from `r = 0` (`differentiableAt_pairF`).  This discharges every
differentiability hypothesis of the equilibrium theorem. -/
theorem twoAtom_differentiable (i : Fin 2) (c : Fin 3) :
    DifferentiableAt ℝ (fun t => stericEnergy ff2 (updateCoord x2 i c t)) ((x2 i) c) := by
  -- the slice is the pair profile applied to the distance slice
  have hF : ∀ (y : Pos (Fin 2)), stericEnergy ff2 y
      = 1 / 2 * (1:ℝ) * (dist (y 0) (y 1) - 1) ^ 2
        + 1 / dist (y 0) (y 1) ^ 12 - 2 / dist (y 0) (y 1) ^ 6 := by
    intro y
    simp only [stericEnergy, bondEnergy, angleEnergy, torsionEnergy, nonbondedEnergy,
      bondTerm, nonbondedPairEnergy, ljPairEnergy, coulombPairEnergy]
    simp only [ff2]
    norm_num
    ring
  by_cases hi : i = 0
  · -- atom 0 moves
    subst hi
    have hslice : DifferentiableAt ℝ
        (fun t : ℝ => dist (updateVec (x2 0) c t) (x2 1)) ((x2 0) c) :=
      differentiableAt_dist_updateVec (show x2 0 ≠ x2 1 by rw [x2_0, x2_1]; exact x2_ne)
    have hr0 : dist (updateVec (x2 0) c ((x2 0) c)) (x2 1) ≠ 0 := by
      rw [updateVec_at_own, x2_dist]
      norm_num
    have hprof : DifferentiableAt ℝ
        (fun r : ℝ => 1 / 2 * (1:ℝ) * (r - 1) ^ 2 + 1 / r ^ 12 - 2 / r ^ 6)
        (dist (updateVec (x2 0) c ((x2 0) c)) (x2 1)) :=
      differentiableAt_pairF hr0
    have hsplit : (fun t : ℝ => stericEnergy ff2 (updateCoord x2 0 c t))
        = (fun r : ℝ => 1 / 2 * (1:ℝ) * (r - 1) ^ 2 + 1 / r ^ 12 - 2 / r ^ 6)
          ∘ (fun t : ℝ => dist (updateVec (x2 0) c t) (x2 1)) := by
      funext t
      simp only [Function.comp_apply, hF, updateCoord_apply_self,
        updateCoord_apply_of_ne x2 0 1 c t (by decide)]
    rw [hsplit]
    exact DifferentiableAt.comp (𝕜 := ℝ) ((x2 0) c) hprof hslice
  · -- atom 1 moves; use dist_comm to bring the moving atom to the first slot
    have hval : (i : ℕ) = 1 := by
      have hne : i.val ≠ 0 := fun hz => hi (Fin.ext hz)
      have hlt := i.isLt
      omega
    have hi1 : i = 1 := Fin.val_inj.mp hval
    subst hi1
    have hslice : DifferentiableAt ℝ
        (fun t : ℝ => dist (updateVec (x2 1) c t) (x2 0)) ((x2 1) c) :=
      differentiableAt_dist_updateVec
        (show x2 1 ≠ x2 0 by rw [x2_1, x2_0]; exact Ne.symm x2_ne)
    have hr0 : dist (updateVec (x2 1) c ((x2 1) c)) (x2 0) ≠ 0 := by
      rw [updateVec_at_own, dist_comm, x2_dist]
      norm_num
    have hprof : DifferentiableAt ℝ
        (fun r : ℝ => 1 / 2 * (1:ℝ) * (r - 1) ^ 2 + 1 / r ^ 12 - 2 / r ^ 6)
        (dist (updateVec (x2 1) c ((x2 1) c)) (x2 0)) :=
      differentiableAt_pairF hr0
    have hsplit : (fun t : ℝ => stericEnergy ff2 (updateCoord x2 1 c t))
        = (fun r : ℝ => 1 / 2 * (1:ℝ) * (r - 1) ^ 2 + 1 / r ^ 12 - 2 / r ^ 6)
          ∘ (fun t : ℝ => dist (updateVec (x2 1) c t) (x2 0)) := by
      funext t
      simp only [Function.comp_apply, hF, updateCoord_apply_self,
        updateCoord_apply_of_ne x2 1 0 c t (by decide), dist_comm]
    rw [hsplit]
    exact DifferentiableAt.comp (𝕜 := ℝ) ((x2 1) c) hprof hslice

/-- 双原子 witness 是平衡几何构型（中文）：由平衡定理——局部极小（来自
全局极小）+ 坐标切片可导（上面已证）。这闭合了卡片句「对核坐标极小化 V
即得平衡几何构型」：witness 的极小点确实是平衡构型。

The two-atom witness is an equilibrium geometry, by the equilibrium
theorem: it is a local minimum (from the global minimum) and its
coordinate slices are differentiable (proved above).  This closes the
card's sentence "minimizing V gives an equilibrium geometry": the
witness's minimizer is genuinely an equilibrium configuration. -/
theorem twoAtom_isEquilibrium : IsEquilibriumGeometry ff2 x2 :=
  isEquilibrium_of_isLocalMin ff2 (isLocalMin_of_forall_le twoAtom_isGlobalMin)
    twoAtom_differentiable

/-! ## The exclusion rule changes the energy -/

/-- 排除 witness（中文）：同一分子但把唯一非键对排除——即力场的非键排除
规则把它从允许集中移除。

The exclusion witness: the same molecule with its only nonbonded pair
excluded — the force field's nonbonded exclusion rule removes it from
the allowed set. -/
noncomputable def ff2x : ForceField (Fin 2) := {ff2 with nonbonded := ∅}

/-- 排除后非键能量为零（中文）：仅对允许对求和，被排除对不贡献。

The nonbonded energy vanishes after exclusion: the sum runs only over
allowed pairs, and the excluded pair contributes nothing. -/
theorem exclusion_nonbonded_zero : nonbondedEnergy ff2x x2 = 0 :=
  nonbondedEnergy_empty ff2x x2 rfl

/-- 排除规则改变能量（中文）：同一几何下，`V(排除后) = 0 ≠ −1 = V(排除前)`
——卡片「仅对非键排除规则所允许原子对计算」非平凡成立。

The exclusion rule changes the energy: at the same geometry,
`V(after exclusion) = 0 ≠ −1 = V(before exclusion)` — the card's
"counted only for pairs allowed by the exclusion rules" holds
non-trivially. -/
theorem exclusion_changes : stericEnergy ff2x x2 ≠ stericEnergy ff2 x2 := by
  have h : stericEnergy ff2x x2 = 0 := by
    simp only [stericEnergy, bondEnergy, angleEnergy, torsionEnergy, nonbondedEnergy, ff2x,
      Finset.sum_empty, Finset.sum_singleton, bondTerm, x2_dist, ff2]
    norm_num
  rw [h, twoAtom_stericEnergy]
  norm_num

/-! ## A four-atom witness: all four term classes minimized simultaneously -/

/-- 四原子 witness 力场（中文）：三根键（`k_r = 3, r₀ = 1`）、一个键角
（`k_θ = 2, θ₀ = π/2`）、一个扭转（`V_n = 2, n = 2, γ = 0`）、一个允许
非键对 `(0, 3)`（`A = 27, B = 2`，其 LJ 井底距离为 `(2A/B)^{1/6} = √3`），
电荷为零，`ε₀ = 1`。

Four-atom witness force field: three bonds (`k_r = 3, r₀ = 1`), one bond
angle (`k_θ = 2, θ₀ = π/2`), one torsion (`V_n = 2, n = 2, γ = 0`), and
one allowed nonbonded pair `(0, 3)` (`A = 27, B = 2`, whose Lennard-Jones
well sits at `(2A/B)^{1/6} = √3`), zero charges, `ε₀ = 1`. -/
noncomputable def ff4 : ForceField (Fin 4) where
  bonds := {(0, 1), (1, 2), (2, 3)}
  angles := {(0, 1, 2)}
  torsions := {(0, 1, 2, 3)}
  nonbonded := {(0, 3)}
  bondK _ := 3
  bondR0 _ := 1
  angleK _ := 2
  angleT0 _ := Real.pi / 2
  Vn _ := 2
  period _ := 2
  phase _ := 0
  ljA _ := 27
  ljB _ := 2
  q _ := 0
  epsilon0 := 1
  bondK_pos := by intro _; norm_num
  angleK_pos := by intro _; norm_num
  Vn_nonneg := by intro _; norm_num
  ljA_pos := by intro _; norm_num
  ljB_nonneg := by intro _; norm_num
  epsilon0_pos := by norm_num

/-- Witness geometry: a right-angle kink followed by a perpendicular step,
    so that every bond vector has unit length, the bond angle is `π/2`,
    and the two torsion-plane normals are orthogonal. -/
def x4 : Pos (Fin 4) := fun i =>
  if i = 0 then vec3 0 0 0 else if i = 1 then vec3 1 0 0 else if i = 2 then vec3 1 1 0
    else vec3 1 1 1

@[simp] theorem x4_0 : x4 0 = vec3 0 0 0 := by simp [x4]
@[simp] theorem x4_1 : x4 1 = vec3 1 0 0 := by simp [x4]
@[simp] theorem x4_2 : x4 2 = vec3 1 1 0 := by simp [x4]
@[simp] theorem x4_3 : x4 3 = vec3 1 1 1 := by simp [x4]

theorem x4_d01 : dist (x4 0) (x4 1) = 1 := by
  rw [x4_0, x4_1, dist_vec_eq_sqrt]
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem x4_d12 : dist (x4 1) (x4 2) = 1 := by
  rw [x4_1, x4_2, dist_vec_eq_sqrt]
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem x4_d23 : dist (x4 2) (x4 3) = 1 := by
  rw [x4_2, x4_3, dist_vec_eq_sqrt]
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem x4_d03 : dist (x4 0) (x4 3) = Real.sqrt 3 := by
  rw [x4_0, x4_3, dist_vec_eq_sqrt]
  simp [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- witness 键角余弦为零（即键角 `π/2`）。

The witness bond angle has cosine `0`, i.e. the angle is `π/2`. -/
theorem witness_cosAngle : cosAngle x4 (0, 1, 2) = 0 := by
  unfold cosAngle
  simp only [x4_0, x4_1, x4_2, sub_vec3]
  simp [inner_vec3, norm_vec3]

theorem witness_bondAngle : bondAngle x4 (0, 1, 2) = Real.pi / 2 := by
  rw [bondAngle, witness_cosAngle, Real.arccos_zero]

/-- witness 扭转余弦为零（法向正交，扭转角 `π/2`）。

The witness torsion has cosine `0`: the plane normals are orthogonal, so
the torsion angle is `π/2`. -/
theorem witness_cosTorsion : cosTorsion x4 (0, 1, 2, 3) = 0 := by
  unfold cosTorsion
  simp only [x4_0, x4_1, x4_2, x4_3, sub_vec3, cross_vec3]
  simp [inner_vec3, norm_vec3]

theorem witness_torsionAngle : torsionAngle x4 (0, 1, 2, 3) = Real.pi / 2 := by
  rw [torsionAngle, witness_cosTorsion, Real.arccos_zero]

/-- witness 扭转相位处于极小：`cos(nφ − γ) = cos(2·π/2 − 0) = −1`。

The witness torsion phase sits at its minimum:
`cos(nφ − γ) = cos(2·π/2 − 0) = −1`. -/
theorem witness_torsion_min :
    Real.cos ((ff4.period (0, 1, 2, 3) : ℝ) * torsionAngle x4 (0, 1, 2, 3)
      - ff4.phase (0, 1, 2, 3)) = -1 := by
  rw [witness_torsionAngle]
  have hcast : ((ff4.period (0, 1, 2, 3) : ℕ) : ℝ) = 2 := by simp [ff4]
  have hphase : ff4.phase (0, 1, 2, 3) = 0 := by simp [ff4]
  rw [hcast, hphase, show ((2:ℝ) * (Real.pi / 2) - (0:ℝ)) = Real.pi from by ring]
  exact Real.cos_pi

/-- witness 非键对 `(0, 3)` 处于 LJ 井底：距离 `√3` 满足
`r^6 = 27 = 2A/B`，对势取 `−1/27 = −B²/(4A)`。

The witness nonbonded pair `(0, 3)` sits at its Lennard-Jones well: the
distance `√3` satisfies `r^6 = 27 = 2A/B` and the pair energy is
`−1/27 = −B²/(4A)`. -/
theorem witness_pair : nonbondedPairEnergy ff4 x4 (0, 3)
    = -((ff4.ljB (0, 3)) ^ 2 / (4 * ff4.ljA (0, 3))) := by
  have h6 : (Real.sqrt 3) ^ 6 = 27 := by
    rw [show (6:ℕ) = 2 + 2 + 2 from rfl, pow_add, pow_add]
    simp only [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    norm_num
  have h12 : (Real.sqrt 3) ^ 12 = 729 := by
    rw [show (12:ℕ) = 6 + 6 from rfl, pow_add, h6]
    norm_num
  simp only [nonbondedPairEnergy, ljPairEnergy, coulombPairEnergy, x4_d03]
  simp only [ff4]
  rw [h12, h6]
  norm_num

/-- 四原子 witness 同时取到全部四类项的极小，故为全局极小，且位阻能恰为
`−1/27`（键项 `0` + 角项 `0` + 扭转项 `0` + 非键井深 `−1/27`）。由主定理
二完成，非定义展开。

The four-atom witness simultaneously minimizes all four term classes, so
it is a global minimizer with steric energy exactly `−1/27` (bond `0` +
angle `0` + torsion `0` + nonbonded well `−1/27`), by the global-minimum
theorem — not a definitional unfolding. -/
theorem witness_globalMin :
    (∀ y : Pos (Fin 4), stericEnergy ff4 x4 ≤ stericEnergy ff4 y)
      ∧ stericEnergy ff4 x4 = -1 / 27 := by
  obtain ⟨h1, h2⟩ := isGlobalMin_stericEnergy ff4 x4
    (fun b hb => by
      simp only [ff4, Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · rw [x4_d01]; rfl
      · rw [x4_d12]; rfl
      · rw [x4_d23]; rfl)
    (fun a ha => by
      rcases Finset.mem_singleton.mp ha with rfl
      exact witness_bondAngle)
    (fun t ht => by
      rcases Finset.mem_singleton.mp ht with rfl
      exact witness_torsion_min)
    (fun p hp => by
      rcases Finset.mem_singleton.mp hp with rfl
      exact witness_pair)
    (fun p hp => by
      rcases Finset.mem_singleton.mp hp with rfl
      simp only [ff4]
      norm_num)
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [ff4, Finset.sum_singleton]
  norm_num

end Examples

end MM
end RightInterfacePart4
