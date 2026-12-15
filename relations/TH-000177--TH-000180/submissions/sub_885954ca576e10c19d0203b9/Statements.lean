/-
Relation statements for the MBD ↔ REGSOL study.

Everything below is relative to the candidate space and the explicit bridge
premise `ChemRelation.SharedConstants` recorded in `report.json`.

The finding is a **mathematical coincidence of the thermal-energy balance**:

* `kernel_scale_bridge` — the two constant vocabularies are one: the kernel
  theorem `PhysicalConstants.R_eq` gives `R = N_A k_B`, so the molar gas constant
  of the right artifact and the Boltzmann constant of the left artifact are the
  same thermal scale.
* `mb_mode_kinetic_energy` — at the Maxwell–Boltzmann most probable speed the
  molecular kinetic energy is *exactly* `k_B T`:
  `½ m v_mp² = k_B T` (`E_kin/(k_B T) = 1`).
* `spinodal_curvature_energy` — at every regular-solution spinodal composition
  the interaction *curvature* energy per molecule is the same thermal energy:
  `2 (W/N_A) x (1-x) = k_B T`; equivalently the interaction energy itself is
  `k_B T / 2` (`spinodal_interaction_half`).
* `coincidence` — therefore the left mode energy and the right spinodal energy
  are literally equal, both being `k_B T`.
* `coincidence_boundary` — the right-hand locus is empty for `W ≤ 0`, so the
  coincidence is conditional on demixing being possible at all.

The factor `2` in the right-hand energy is the second-derivative factor of the
quadratic interaction `W x (1-x)`; it is precisely what makes the two balances
*coincide* rather than *coincide identically*, and no implication, equivalence or
regime limit between the two theories follows from it.
-/
import Definitions

namespace ChemRelation

open ChemLean.Kernel
open ChemLean

noncomputable section

/-! ## The kernel-level constant bridge -/

/-- **Kernel scale bridge.**  Both artifacts use one `PhysicalConstants` record,
so the gas constant of the regular solution and the Boltzmann constant of the
Maxwell–Boltzmann density are related by the kernel theorem `R = N_A k_B`. -/
theorem kernel_scale_bridge (C : PhysicalConstants) (M : REGSOL.Model)
    (hbridge : SharedConstants C M) :
    M.constants.R = M.constants.NA * M.constants.kB := by
  rw [← hbridge.constants_eq]
  exact C.R_eq

/-! ## The left-hand energy balance: Maxwell–Boltzmann mode -/

/-- **Maxwell–Boltzmann mode as a unit energy balance.**  At the most probable
speed `v_mp = sqrt (2 k_B T / m)` the molecular kinetic energy `½ m v²` equals
`k_B T`; the dimensionless group `E_kin/(k_B T)` is exactly `1`. -/
theorem mb_mode_kinetic_energy (kB m T : ℝ) (hkB : 0 < kB) (hm : 0 < m) (hT : 0 < T) :
    kineticEnergy m (MBD.mostProbableSpeed kB m T) = kB * T := by
  have h : 0 < 2 * kB * T / m := by positivity
  rw [kineticEnergy, MBD.mostProbableSpeed, Real.sq_sqrt (le_of_lt h)]
  field_simp

/-! ## The right-hand energy balance: regular-solution spinodal -/

/-- **Spinodal as a unit energy balance.**  At any composition where the mixing
curvature vanishes, `g'' = R T/(x(1-x)) - 2 W = 0`, the curvature energy per
molecule `2 (W/N_A) x (1-x)` equals `k_B T`.  This uses `R = N_A k_B` from the
kernel. -/
theorem spinodal_curvature_energy (C : PhysicalConstants) (M : REGSOL.Model)
    (hbridge : SharedConstants C M) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hzero : REGSOL.curvature M T x = 0) :
    molecularInteractionEnergy C M.W x = C.kB * T := by
  have hxpos : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
  have hxne : x * (1 - x) ≠ 0 := ne_of_gt hxpos
  have hmain : M.constants.R * T = 2 * M.W * (x * (1 - x)) := by
    have h := hzero
    unfold REGSOL.curvature at h
    have h' : M.constants.R * T / (x * (1 - x)) = 2 * M.W := by linarith
    rwa [div_eq_iff hxne] at h'
  have hR : M.constants.R = M.constants.NA * M.constants.kB :=
    kernel_scale_bridge C M hbridge
  have hNA : M.constants.NA ≠ 0 := ne_of_gt M.constants.NA_pos
  have hbal : 2 * M.W * (x * (1 - x)) = M.constants.NA * (M.constants.kB * T) := by
    rw [← hmain, hR]
    ring
  rw [hbridge.constants_eq]
  unfold molecularInteractionEnergy molecularInteraction
  field_simp
  linarith [hbal]

/-- **The interaction energy itself is half the thermal energy** at a spinodal
composition: `(W/N_A) x (1-x) = k_B T / 2`. -/
theorem spinodal_interaction_half (C : PhysicalConstants) (M : REGSOL.Model)
    (hbridge : SharedConstants C M) (T : ℝ) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hzero : REGSOL.curvature M T x = 0) :
    molecularInteraction C M.W * (x * (1 - x)) = C.kB * T / 2 := by
  have h := spinodal_curvature_energy C M hbridge T hT hx hzero
  simp only [molecularInteractionEnergy, molecularInteraction] at h ⊢
  linarith [h]

/-! ## The coincidence -/

/-- **The coincidence.**  The kinetic energy at the Maxwell–Boltzmann most
probable speed and the interaction curvature energy at any regular-solution
spinodal composition are the *same number*, `k_B T`: one equality of three
quantities across the two artifacts. -/
theorem coincidence (C : PhysicalConstants) (M : REGSOL.Model) (m T : ℝ)
    (hbridge : SharedConstants C M) (hm : 0 < m) (hT : 0 < T) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hzero : REGSOL.curvature M T x = 0) :
    kineticEnergy m (MBD.mostProbableSpeed C.kB m T) = molecularInteractionEnergy C M.W x := by
  rw [mb_mode_kinetic_energy C.kB m T C.kB_pos hm hT,
    spinodal_curvature_energy C M hbridge T hT hx hzero]

/-! ## Compatibility boundary (exclusion point) -/

/-- **Boundary of the coincidence.**  For `W ≤ 0` the regular solution has no
spinodal composition at any positive temperature, so the right-hand side of the
coincidence is *empty*: the relation holds only where demixing is possible. -/
theorem coincidence_boundary (M : REGSOL.Model) (hW : M.W ≤ 0) (T : ℝ) (hT : 0 < T) :
    ¬ ∃ x ∈ Set.Ioo (0 : ℝ) 1, REGSOL.curvature M T x = 0 :=
  REGSOL.no_spinodal_of_nonpositive_interaction M hW T hT

/-! ## Concrete witnesses (non-vacuity) -/

/-- The kernel record with every constant set to `1`. -/
abbrev unitConstants : PhysicalConstants := REGSOL.unitConstants

/-- The regular solution with `R = 1` and `W = 1` (so `T_c = 1/2`). -/
abbrev unitModel : REGSOL.Model := REGSOL.unitModel

/-- The two unit records share one constant record. -/
theorem witness_bridge : SharedConstants unitConstants unitModel := ⟨rfl⟩

/-- Left witness: at `m = 1`, `T = 1/2`, `k_B = 1` the most probable speed is
`1` and the kinetic energy there is exactly `1/2 = k_B T`. -/
theorem witness_left :
    kineticEnergy 1 (MBD.mostProbableSpeed 1 1 (1 / 2)) = (1 : ℝ) * (1 / 2) := by
  have h : (0 : ℝ) ≤ 2 * 1 * (1 / 2) / 1 := by norm_num
  rw [kineticEnergy, MBD.mostProbableSpeed, Real.sq_sqrt h]
  norm_num

/-- Right witness: for `R = W = 1` at `T = T_c = 1/2` the critical composition
`x = 1/2` is spinodal (`g'' = 0`), and the curvature energy there is
`2 * (1/1) * (1/4) = 1/2 = k_B T`. -/
theorem witness_right :
    REGSOL.curvature unitModel (1 / 2) (1 / 2) = 0 ∧
      molecularInteractionEnergy unitConstants 1 (1 / 2) = (1 : ℝ) * (1 / 2) := by
  constructor
  · norm_num [REGSOL.curvature, unitModel, unitConstants, REGSOL.unitModel,
      REGSOL.unitConstants]
  · norm_num [molecularInteractionEnergy, molecularInteraction, unitConstants,
      REGSOL.unitConstants]

/-- Combined witness: at the same numerical data (`m = 1`, `k_B = R = W = 1`,
`T = 1/2`) the two energy balances give the same value `1/2`, so the coincidence
is not vacuous. -/
theorem witness_coincidence :
    kineticEnergy 1 (MBD.mostProbableSpeed 1 1 (1 / 2)) =
      molecularInteractionEnergy unitConstants 1 (1 / 2) := by
  rw [witness_left]
  have h := witness_right.2
  rw [h]

/-! ## Assembled main declaration -/

/-- **`ChemRelation.Result`** — the proved relation between TH-000177 (MBD) and
TH-000180 (REGSOL): under the shared-constant bridge, (i) the kernel identity
`R = N_A k_B` holds, (ii) the Maxwell–Boltzmann mode is the locus `½ m v² = k_B T`,
(iii) every regular-solution spinodal composition is the locus
`2 (W/N_A) x (1-x) = k_B T`, equivalently `(W/N_A) x(1-x) = k_B T/2`, and
(iv) the two loci carry the *same* energy value `k_B T`. -/
theorem Result (C : PhysicalConstants) (M : REGSOL.Model) (m T : ℝ)
    (hbridge : SharedConstants C M) (hm : 0 < m) (hT : 0 < T) :
    (M.constants.R = M.constants.NA * M.constants.kB) ∧
      kineticEnergy m (MBD.mostProbableSpeed C.kB m T) = C.kB * T ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, REGSOL.curvature M T x = 0 →
        molecularInteractionEnergy C M.W x = C.kB * T) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, REGSOL.curvature M T x = 0 →
        molecularInteraction C M.W * (x * (1 - x)) = C.kB * T / 2) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, REGSOL.curvature M T x = 0 →
        kineticEnergy m (MBD.mostProbableSpeed C.kB m T) =
          molecularInteractionEnergy C M.W x) :=
  ⟨kernel_scale_bridge C M hbridge,
    mb_mode_kinetic_energy C.kB m T C.kB_pos hm hT,
    fun x hx hzero => spinodal_curvature_energy C M hbridge T hT hx hzero,
    fun x hx hzero => spinodal_interaction_half C M hbridge T hT hx hzero,
    fun x hx hzero => coincidence C M m T hbridge hm hT hx hzero⟩

end

end ChemRelation