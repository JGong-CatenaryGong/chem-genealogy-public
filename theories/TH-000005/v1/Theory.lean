import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
  M0 statement skeleton for the Jahn-Teller effect, version
  `jt-symmetry-breaking-v1`.

  Scope (M0 decision D5): the symmetry theorem's declared hypotheses and a
  linear `E (x) e` vibronic model with an explicit two-component distortion
  coordinate and splitting. Pseudo-Jahn-Teller coupling, quadratic warping, and
  Renner-Teller physics are excluded.

  Convention (adopted from `docs/M0-CONSISTENCY.md` section 6.3): with a
  two-component `e` distortion `Q = (Q_theta, Q_eps)`, `Q^2 = Q_theta^2 +
  Q_eps^2`, curvature `K > 0`, and linear vibronic coupling `g`,
  `H(Q) = (K/2) Q^2 1 + g (Q_theta sigma_z + Q_eps sigma_x)`,
  `E+- = (K/2) Q^2 +- |g| |Q|`, `|Q|_min = |g|/K`,
  `E_JT := g^2/(2K)`, and `Delta_ad(|Q|_min) = 2 g^2/K = 4 E_JT`.
  The lower surface is isotropic, so its minima form the ring `|Q| = |g|/K`,
  not a unique point. The coordinate `Q` is declared mass-weighted Cartesian in
  the card; a Cartesian convention must be declared explicitly if used.

  The numeric carrier is `Real`. No chemical claim is made by the definitions
  below; the card in `audit/theory-cards/JT.json` is authoritative.
-/

noncomputable section

namespace CompChemGenealogy.Theories.JT

/-- A one-mode linear `E (x) e` Jahn-Teller model. `K` is the harmonic
curvature and `g` the linear vibronic coupling; `K_pos` records `K > 0`. -/
structure JTLinearModel where
  /-- Harmonic curvature `K > 0`. -/
  K : ℝ
  /-- Linear vibronic coupling `g`; its sign is absorbed by `Q -> -Q`. -/
  g : ℝ
  /-- Positivity of the curvature. -/
  K_pos : 0 < K

/-- The symmetric harmonic part `(K/2) |Q|^2` of both adiabatic surfaces. -/
def harmonicPart (M : JTLinearModel) (rho : ℝ) : ℝ :=
  (M.K / 2) * rho ^ 2

/-- Lower adiabatic surface `(K/2) |Q|^2 - |g| |Q|`, written in the radial
coordinate `rho = |Q|`. -/
def lowerSurface (M : JTLinearModel) (rho : ℝ) : ℝ :=
  harmonicPart M rho - |M.g| * |rho|

/-- Upper adiabatic surface `(K/2) |Q|^2 + |g| |Q|`. -/
def upperSurface (M : JTLinearModel) (rho : ℝ) : ℝ :=
  harmonicPart M rho + |M.g| * |rho|

/-- Adiabatic splitting `E+ - E- = 2 |g| |Q|`. -/
def splitting (M : JTLinearModel) (rho : ℝ) : ℝ :=
  upperSurface M rho - lowerSurface M rho

/-- The splitting is the linear law `2 |g| |Q|`. -/
theorem splitting_eq (M : JTLinearModel) (rho : ℝ) :
    splitting M rho = 2 * |M.g| * |rho| := by
  unfold splitting upperSurface lowerSurface harmonicPart
  ring

/-- Distortion radius at the lower-surface minimum, `|Q|_min = |g|/K`. -/
def minimumRadius (M : JTLinearModel) : ℝ :=
  |M.g| / M.K

/-- The lower surface takes the value `-g^2/(2K)` on the minimum ring. -/
theorem lowerSurface_at_minimumRadius (M : JTLinearModel) :
    lowerSurface M (minimumRadius M) = - M.g ^ 2 / (2 * M.K) := by
  have hg2 : |M.g| ^ 2 = M.g ^ 2 := sq_abs M.g
  have hmin : 0 ≤ minimumRadius M :=
    div_nonneg (abs_nonneg M.g) (le_of_lt M.K_pos)
  unfold lowerSurface harmonicPart minimumRadius
  rw [show |(|M.g| / M.K)| = |M.g| / M.K from abs_of_nonneg hmin]
  field_simp [ne_of_gt M.K_pos]
  nlinarith [hg2]

/-- The minimum radius is nonnegative. -/
theorem minimumRadius_nonneg (M : JTLinearModel) : 0 ≤ minimumRadius M := by
  unfold minimumRadius
  exact div_nonneg (abs_nonneg M.g) (le_of_lt M.K_pos)

/-- The minimum radius is positive for nonzero coupling. -/
theorem minimumRadius_pos (M : JTLinearModel) (hg : M.g ≠ 0) :
    0 < minimumRadius M := by
  unfold minimumRadius
  exact div_pos (abs_pos.mpr hg) M.K_pos

/-- Jahn-Teller stabilization energy, convention `E_JT := g^2/(2K)`. -/
def stabilizationEnergy (M : JTLinearModel) : ℝ :=
  M.g ^ 2 / (2 * M.K)

/-- Adiabatic gap at the minimum radius, `2 g^2/K = 4 E_JT`. -/
def gapAtMinimum (M : JTLinearModel) : ℝ :=
  2 * M.g ^ 2 / M.K

/-- The gap at the minimum radius equals `4 E_JT`. -/
theorem gapAtMinimum_eq_four_stabilization (M : JTLinearModel) :
    gapAtMinimum M = 4 * stabilizationEnergy M := by
  unfold gapAtMinimum stabilizationEnergy
  ring

/-- The stabilization energy is positive for nonzero coupling. -/
theorem stabilizationEnergy_pos (M : JTLinearModel) (hg : M.g ≠ 0) :
    0 < stabilizationEnergy M := by
  unfold stabilizationEnergy
  exact div_pos (sq_pos_of_ne_zero hg) (mul_pos (by norm_num) M.K_pos)

/-- Completing the square: the lower surface differs from its minimum-ring
value by a nonnegative square. -/
theorem lowerSurface_add_stabilization (M : JTLinearModel) (rho : ℝ) :
    lowerSurface M rho + stabilizationEnergy M =
      (M.K / 2) * (|rho| - minimumRadius M) ^ 2 := by
  have hK : M.K ≠ 0 := ne_of_gt M.K_pos
  unfold lowerSurface harmonicPart stabilizationEnergy minimumRadius
  field_simp [hK]
  ring_nf
  try simp only [sq_abs]

/-- The lower surface is bounded below by its value on the minimum ring. -/
theorem lowerSurface_at_minimumRadius_le (M : JTLinearModel) (rho : ℝ) :
    lowerSurface M (minimumRadius M) ≤ lowerSurface M rho := by
  have hmin := lowerSurface_add_stabilization M (minimumRadius M)
  have hrho := lowerSurface_add_stabilization M rho
  have hleft : lowerSurface M (minimumRadius M) + stabilizationEnergy M = 0 := by
    rw [hmin, abs_of_nonneg (minimumRadius_nonneg M)]
    ring
  have hK2 : 0 < M.K / 2 := by linarith [M.K_pos]
  have hsquare : 0 ≤ (M.K / 2) * (|rho| - minimumRadius M) ^ 2 :=
    mul_nonneg (le_of_lt hK2) (sq_nonneg _)
  linarith

/-- Equality in the lower-surface bound holds exactly on the minimum ring. -/
theorem lowerSurface_eq_minimum_iff (M : JTLinearModel) (rho : ℝ) :
    lowerSurface M rho = lowerSurface M (minimumRadius M) ↔
      |rho| = minimumRadius M := by
  have hmin := lowerSurface_add_stabilization M (minimumRadius M)
  have hleft : lowerSurface M (minimumRadius M) + stabilizationEnergy M = 0 := by
    rw [hmin, abs_of_nonneg (minimumRadius_nonneg M)]
    ring
  constructor
  · intro heq
    have hrho := lowerSurface_add_stabilization M rho
    have hzero : (M.K / 2) * (|rho| - minimumRadius M) ^ 2 = 0 := by
      linarith
    have hK2 : 0 < M.K / 2 := by linarith [M.K_pos]
    have hsqzero : (|rho| - minimumRadius M) ^ 2 = 0 := by
      exact (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hK2)
    have habs : |rho| - minimumRadius M = 0 := sq_eq_zero_iff.mp hsqzero
    linarith
  · intro habs
    have hrho := lowerSurface_add_stabilization M rho
    have hsquare : (|rho| - minimumRadius M) ^ 2 = 0 := by
      rw [habs]
      ring
    rw [hsquare, mul_zero] at hrho
    linarith

/-- Distortion is present when the linear coupling is nonzero. -/
def IsActive (M : JTLinearModel) : Prop :=
  M.g ≠ 0

/-- Squared radius of a two-component distortion. -/
def radiusSq (Qtheta Qeps : ℝ) : ℝ :=
  Qtheta ^ 2 + Qeps ^ 2

/-- The minimum set is the ring of two-component distortions whose squared
radius is `(|g|/K)^2`; it is not a unique point. -/
def IsMinimumRing (M : JTLinearModel) (Qtheta Qeps : ℝ) : Prop :=
  radiusSq Qtheta Qeps = (minimumRadius M) ^ 2

/-- The lower surface on the two-component distortion space, written through
the radial coordinate `|Q| = sqrt (Q_theta^2 + Q_eps^2)`. -/
def lowerSurfaceAt (M : JTLinearModel) (Qtheta Qeps : ℝ) : ℝ :=
  lowerSurface M (Real.sqrt (radiusSq Qtheta Qeps))

/-- The upper surface on the two-component distortion space. -/
def upperSurfaceAt (M : JTLinearModel) (Qtheta Qeps : ℝ) : ℝ :=
  upperSurface M (Real.sqrt (radiusSq Qtheta Qeps))

/-- The squared radius is nonnegative. -/
theorem radiusSq_nonneg (Qtheta Qeps : ℝ) : 0 ≤ radiusSq Qtheta Qeps := by
  unfold radiusSq
  positivity

/-- The minimum ring is nonempty; `(minimumRadius, 0)` is on it. -/
theorem minimumRing_nonempty (M : JTLinearModel) :
    IsMinimumRing M (minimumRadius M) 0 := by
  unfold IsMinimumRing radiusSq
  ring

/-- Every point of the minimum ring has the same lower-surface energy. -/
theorem lowerSurfaceAt_minimumRing (M : JTLinearModel) {Qtheta Qeps : ℝ}
    (h : IsMinimumRing M Qtheta Qeps) :
    lowerSurfaceAt M Qtheta Qeps = - stabilizationEnergy M := by
  have hsqrt : Real.sqrt (radiusSq Qtheta Qeps) = minimumRadius M := by
    rw [h, Real.sqrt_sq_eq_abs, abs_of_nonneg (minimumRadius_nonneg M)]
  rw [lowerSurfaceAt, hsqrt]
  unfold lowerSurface harmonicPart
  rw [abs_of_nonneg (minimumRadius_nonneg M)]
  unfold minimumRadius stabilizationEnergy
  field_simp [ne_of_gt M.K_pos]
  ring_nf
  try simp only [sq_abs]

/-- Any distortion off the minimum ring has strictly higher lower-surface
energy. -/
theorem lowerSurfaceAt_gt_of_not_minimumRing (M : JTLinearModel) {Qtheta Qeps : ℝ}
    (h : ¬ IsMinimumRing M Qtheta Qeps) :
    - stabilizationEnergy M < lowerSurfaceAt M Qtheta Qeps := by
  have hle : lowerSurface M (minimumRadius M) ≤
      lowerSurface M (Real.sqrt (radiusSq Qtheta Qeps)) :=
    lowerSurface_at_minimumRadius_le M _
  have hne : lowerSurface M (Real.sqrt (radiusSq Qtheta Qeps)) ≠
      lowerSurface M (minimumRadius M) := by
    intro heq
    have habs : |Real.sqrt (radiusSq Qtheta Qeps)| = minimumRadius M :=
      (lowerSurface_eq_minimum_iff M _).mp heq
    have hsqrt_nonneg : 0 ≤ Real.sqrt (radiusSq Qtheta Qeps) := Real.sqrt_nonneg _
    have hsqrt : Real.sqrt (radiusSq Qtheta Qeps) = minimumRadius M := by
      simpa [abs_of_nonneg hsqrt_nonneg] using habs
    apply h
    unfold IsMinimumRing
    have hsq := congrArg (fun x : ℝ => x ^ 2) hsqrt
    dsimp only at hsq
    rw [Real.sq_sqrt (radiusSq_nonneg Qtheta Qeps)] at hsq
    exact hsq
  have hlt : lowerSurface M (minimumRadius M) <
      lowerSurface M (Real.sqrt (radiusSq Qtheta Qeps)) :=
    lt_of_le_of_ne hle (Ne.symm hne)
  have hmin : lowerSurface M (minimumRadius M) = - stabilizationEnergy M := by
    rw [lowerSurface_at_minimumRadius]
    unfold stabilizationEnergy
    ring
  unfold lowerSurfaceAt
  rw [← hmin]
  exact hlt

/-- A distortion point is on the minimum ring exactly when its lower-surface
energy equals the minimum value. -/
theorem lowerSurfaceAt_eq_minimum_iff (M : JTLinearModel) {Qtheta Qeps : ℝ} :
    lowerSurfaceAt M Qtheta Qeps = - stabilizationEnergy M ↔
      IsMinimumRing M Qtheta Qeps := by
  constructor
  · intro h
    by_contra hnot
    have hlt := lowerSurfaceAt_gt_of_not_minimumRing M hnot
    linarith
  · intro h
    exact lowerSurfaceAt_minimumRing M h

/-- The gap at the minimum radius is the splitting on the minimum ring. -/
theorem gapAtMinimum_eq_splitting_at_minimumRadius (M : JTLinearModel) :
    gapAtMinimum M = splitting M (minimumRadius M) := by
  rw [splitting_eq]
  unfold gapAtMinimum minimumRadius
  rw [abs_of_nonneg (div_nonneg (abs_nonneg M.g) (le_of_lt M.K_pos))]
  field_simp [ne_of_gt M.K_pos]
  ring_nf
  try simp only [sq_abs]

/-- The splitting on the minimum ring is `4 E_JT`. -/
theorem splitting_at_minimumRadius (M : JTLinearModel) :
    splitting M (minimumRadius M) = 4 * stabilizationEnergy M := by
  rw [← gapAtMinimum_eq_splitting_at_minimumRadius, gapAtMinimum_eq_four_stabilization]

/-- The symmetry-theorem hypotheses, kept as named propositions so that no
hypothesis is hidden and so that the linear-molecule exception is not admitted
by an `or` clause. -/
structure JTSymmetryPremises where
  /-- The molecule is nonlinear. -/
  nonlinear : Prop
  /-- The electronic degeneracy is orbital, not a spin degeneracy. -/
  orbitalDegeneracy : Prop
  /-- Spin degeneracy alone is excluded by the 1937 theorem. -/
  spinDegeneracyExcluded : Prop
  /-- Accidental degeneracy is disregarded in the symmetry argument. -/
  accidentalDegeneracyDisregarded : Prop
  /-- A Kramers-protected doublet is absent from the theorem's application. -/
  kramersProtectionAbsent : Prop

/-- Conjunction of the declared symmetry premises: nonlinear **and** the
applicable orbital/nondegeneracy conditions, not an alternative. -/
def TheoremHypotheses (P : JTSymmetryPremises) : Prop :=
  P.nonlinear ∧ P.orbitalDegeneracy ∧ P.spinDegeneracyExcluded ∧
    P.accidentalDegeneracyDisregarded ∧ P.kramersProtectionAbsent

/-- Definitional unfolding of the activity predicate. -/
theorem isActive_iff (M : JTLinearModel) :
    IsActive M ↔ M.g ≠ 0 :=
  Iff.rfl

/-- A model with nonzero linear coupling. -/
def activeWitness : JTLinearModel :=
  { K := 1, g := 0.5, K_pos := by norm_num }

/-- A model with no linear coupling: no distortion and no splitting. -/
def inactiveWitness : JTLinearModel :=
  { K := 1, g := 0, K_pos := by norm_num }

example : activeWitness.K = 1 := rfl

example : inactiveWitness.g = 0 := rfl

end CompChemGenealogy.Theories.JT
