import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
  M0 statement skeleton for the two-state conical-intersection theory version,
  `ci-two-state-v1`.

  Conventions fixed by M0 decisions D1 and D14 and by
  `docs/M0-CONSISTENCY.md`: with `H(q) = [[a(q), b(q)], [b(q), d(q)]]` in a
  declared real diabatic basis,
  `E+- = (a+d)/2 +- (1/2) sqrt((a-d)^2 + 4 b^2)`, and the adiabatic eigenvalue
  gap is `Delta_ad = sqrt((a-d)^2 + 4 b^2)`. The factor-of-two expression in the
  original plan is rejected. `Delta_cross = 2 |b|` and `Delta_access` are
  distinct observables. `Delta_access` is measured along a declared path
  relative to a declared initial (Franck-Condon) region, not automatically
  relative to a global minimum. The set `{q : Delta_ad(q) <= E*}` is only a
  near-degeneracy set, not an accessibility predicate.

  The numeric carrier is `Real`. No chemical claim is made by the definitions
  below; the card in `audit/theory-cards/CI.json` is authoritative.
-/

noncomputable section

open scoped Matrix

namespace CompChemGenealogy.Theories.CI

/-- A real symmetric two-state Hamiltonian in a declared real diabatic basis. -/
structure TwoStateHamiltonian where
  /-- Diabatic energy of state 1. -/
  a : ℝ
  /-- Real diabatic coupling, a basis-phase-sensitive off-diagonal element. -/
  b : ℝ
  /-- Diabatic energy of state 2. -/
  d : ℝ

/-- The declared real symmetric two-state matrix `[[a, b], [b, d]]`. -/
def hamiltonianMatrix (H : TwoStateHamiltonian) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![H.a, H.b; H.b, H.d]

/-- The characteristic value `(a - E)(d - E) - b^2` used to state the
eigenvalue equation without a matrix library dependency in the statement. -/
def characteristicAt (H : TwoStateHamiltonian) (E : ℝ) : ℝ :=
  (H.a - E) * (H.d - E) - H.b ^ 2

/-- Branching coordinate `u = (a - d) / 2`. -/
def branchingU (H : TwoStateHamiltonian) : ℝ :=
  (H.a - H.d) / 2

/-- Branching coordinate `v = b`. -/
def branchingV (H : TwoStateHamiltonian) : ℝ :=
  H.b

/-- Squared adiabatic eigenvalue gap `(a - d)^2 + 4 b^2`. -/
def adiabaticGapSq (H : TwoStateHamiltonian) : ℝ :=
  (H.a - H.d) ^ 2 + 4 * H.b ^ 2

/-- Nonnegative adiabatic gap `sqrt((a - d)^2 + 4 b^2)`. This is the derived
standard eigenvalue gap; it is not twice the gap. -/
def adiabaticGap (H : TwoStateHamiltonian) : ℝ :=
  Real.sqrt (adiabaticGapSq H)

/-- The squared gap is nonnegative. -/
theorem adiabaticGapSq_nonneg (H : TwoStateHamiltonian) : 0 ≤ adiabaticGapSq H := by
  unfold adiabaticGapSq
  nlinarith [sq_nonneg (H.a - H.d), sq_nonneg H.b]

/-- The adiabatic gap is nonnegative. -/
theorem adiabaticGap_nonneg (H : TwoStateHamiltonian) : 0 ≤ adiabaticGap H :=
  Real.sqrt_nonneg _

/-- Squaring the adiabatic gap returns the squared gap. -/
theorem adiabaticGap_sq (H : TwoStateHamiltonian) :
    adiabaticGap H ^ 2 = adiabaticGapSq H := by
  unfold adiabaticGap
  exact Real.sq_sqrt (adiabaticGapSq_nonneg H)

/-- Degeneracy condition `a = d` and `b = 0` in the real two-state model. -/
def IsDegenerate (H : TwoStateHamiltonian) : Prop :=
  H.a = H.d ∧ H.b = 0

/-- The zero-set identity: the adiabatic gap vanishes exactly at the CI. -/
theorem adiabaticGap_eq_zero_iff (H : TwoStateHamiltonian) :
    adiabaticGap H = 0 ↔ IsDegenerate H := by
  unfold adiabaticGap adiabaticGapSq IsDegenerate
  rw [Real.sqrt_eq_zero (by nlinarith [sq_nonneg (H.a - H.d), sq_nonneg H.b])]
  constructor
  · intro h
    have h1 : (H.a - H.d) ^ 2 = 0 := by nlinarith [sq_nonneg H.b, h]
    have h2 : H.b ^ 2 = 0 := by nlinarith [sq_nonneg (H.a - H.d), h]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sq_eq_zero_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    ring

/-- Upper adiabatic eigenvalue `(a+d)/2 + gap/2`. -/
def eigenvaluePlus (H : TwoStateHamiltonian) : ℝ :=
  (H.a + H.d) / 2 + adiabaticGap H / 2

/-- Lower adiabatic eigenvalue `(a+d)/2 - gap/2`. -/
def eigenvalueMinus (H : TwoStateHamiltonian) : ℝ :=
  (H.a + H.d) / 2 - adiabaticGap H / 2

/-- Spectral gap reconstructed as an eigenvalue difference. -/
def spectralGap (H : TwoStateHamiltonian) : ℝ :=
  eigenvaluePlus H - eigenvalueMinus H

/-- The eigenvalue difference equals the closed-form adiabatic gap. -/
theorem spectralGap_eq_adiabaticGap (H : TwoStateHamiltonian) :
    spectralGap H = adiabaticGap H := by
  unfold spectralGap eigenvaluePlus eigenvalueMinus
  ring

/-- The spectral gap is nonnegative. -/
theorem spectralGap_nonneg (H : TwoStateHamiltonian) : 0 ≤ spectralGap H := by
  rw [spectralGap_eq_adiabaticGap]
  exact adiabaticGap_nonneg H

/-- The spectral gap vanishes exactly at the conical intersection. -/
theorem spectralGap_eq_zero_iff (H : TwoStateHamiltonian) :
    spectralGap H = 0 ↔ IsDegenerate H := by
  rw [spectralGap_eq_adiabaticGap, adiabaticGap_eq_zero_iff]

/-- The spectral gap is strictly positive exactly away from the conical
intersection. -/
theorem spectralGap_pos_iff (H : TwoStateHamiltonian) :
    0 < spectralGap H ↔ ¬ IsDegenerate H := by
  constructor
  · intro hpos hdegenerate
    have hzero : spectralGap H = 0 := (spectralGap_eq_zero_iff H).mpr hdegenerate
    linarith
  · intro hnot
    rcases lt_or_eq_of_le (spectralGap_nonneg H) with hpos | hzero
    · exact hpos
    · exact absurd ((spectralGap_eq_zero_iff H).mp hzero.symm) hnot

/-- The shifted determinant of the declared matrix is the characteristic
value. -/
theorem det_shifted_hamiltonianMatrix (H : TwoStateHamiltonian) (E : ℝ) :
    Matrix.det (hamiltonianMatrix H - E • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      characteristicAt H E := by
  rw [Matrix.det_fin_two]
  simp [hamiltonianMatrix, characteristicAt]
  ring

/-- `eigenvaluePlus` is a root of the declared 2x2 characteristic equation. -/
theorem characteristicAt_eigenvaluePlus (H : TwoStateHamiltonian) :
    characteristicAt H (eigenvaluePlus H) = 0 := by
  have hsq : adiabaticGap H ^ 2 = adiabaticGapSq H := adiabaticGap_sq H
  unfold characteristicAt eigenvaluePlus adiabaticGapSq at *
  nlinarith [hsq]

/-- `eigenvalueMinus` is a root of the declared 2x2 characteristic equation. -/
theorem characteristicAt_eigenvalueMinus (H : TwoStateHamiltonian) :
    characteristicAt H (eigenvalueMinus H) = 0 := by
  have hsq : adiabaticGap H ^ 2 = adiabaticGapSq H := adiabaticGap_sq H
  unfold characteristicAt eigenvalueMinus adiabaticGapSq at *
  nlinarith [hsq]

/-- The two declared eigenvalues sum to the matrix trace. -/
theorem eigenvaluePlus_add_eigenvalueMinus (H : TwoStateHamiltonian) :
    eigenvaluePlus H + eigenvalueMinus H = H.a + H.d := by
  unfold eigenvaluePlus eigenvalueMinus
  ring

/-- The two declared eigenvalues multiply to the matrix determinant. -/
theorem eigenvaluePlus_mul_eigenvalueMinus (H : TwoStateHamiltonian) :
    eigenvaluePlus H * eigenvalueMinus H = H.a * H.d - H.b ^ 2 := by
  have hsq : adiabaticGap H ^ 2 = adiabaticGapSq H := adiabaticGap_sq H
  unfold eigenvaluePlus eigenvalueMinus adiabaticGapSq at *
  nlinarith [hsq]

/-- The lower declared eigenvalue is below the upper one. -/
theorem eigenvalueMinus_le_eigenvaluePlus (H : TwoStateHamiltonian) :
    eigenvalueMinus H ≤ eigenvaluePlus H := by
  unfold eigenvalueMinus eigenvaluePlus
  have hgap : 0 ≤ adiabaticGap H := adiabaticGap_nonneg H
  linarith

/-- Equality of the two declared eigenvalues is exactly degeneracy. -/
theorem eigenvaluePlus_eq_eigenvalueMinus_iff (H : TwoStateHamiltonian) :
    eigenvaluePlus H = eigenvalueMinus H ↔ IsDegenerate H := by
  have hgap : eigenvaluePlus H - eigenvalueMinus H = adiabaticGap H := by
    unfold eigenvaluePlus eigenvalueMinus
    ring
  constructor
  · intro h
    have hzero : adiabaticGap H = 0 := by linarith
    exact (adiabaticGap_eq_zero_iff H).mp hzero
  · intro hdegenerate
    have hzero : adiabaticGap H = 0 := (adiabaticGap_eq_zero_iff H).mpr hdegenerate
    linarith

/-- An eigenvector for `eigenvaluePlus`, with a fallback that keeps the vector
nonzero at the degenerate zero-coupling point. -/
def eigenvectorPlus (H : TwoStateHamiltonian) : Fin 2 → ℝ :=
  if H.b = 0 ∧ eigenvaluePlus H = H.a then ![1, 0]
  else ![H.b, eigenvaluePlus H - H.a]

/-- An eigenvector for `eigenvalueMinus`, with the same degenerate fallback. -/
def eigenvectorMinus (H : TwoStateHamiltonian) : Fin 2 → ℝ :=
  if H.b = 0 ∧ eigenvalueMinus H = H.a then ![1, 0]
  else ![H.b, eigenvalueMinus H - H.a]

/-- The declared upper eigenvector is nonzero. -/
theorem eigenvectorPlus_ne_zero (H : TwoStateHamiltonian) :
    eigenvectorPlus H ≠ 0 := by
  unfold eigenvectorPlus
  split_ifs with h
  · intro hzero
    have hfirst := congrFun hzero 0
    simp at hfirst
  · intro hzero
    have hfirst := congrFun hzero 0
    have hsecond := congrFun hzero 1
    simp at hfirst hsecond
    exact h ⟨hfirst, by linarith⟩

/-- The declared lower eigenvector is nonzero. -/
theorem eigenvectorMinus_ne_zero (H : TwoStateHamiltonian) :
    eigenvectorMinus H ≠ 0 := by
  unfold eigenvectorMinus
  split_ifs with h
  · intro hzero
    have hfirst := congrFun hzero 0
    simp at hfirst
  · intro hzero
    have hfirst := congrFun hzero 0
    have hsecond := congrFun hzero 1
    simp at hfirst hsecond
    exact h ⟨hfirst, by linarith⟩

/-- The declared upper eigenvector solves the actual 2x2 matrix eigenvalue
equation. -/
theorem hamiltonianMatrix_mulVec_eigenvectorPlus (H : TwoStateHamiltonian) :
    hamiltonianMatrix H *ᵥ eigenvectorPlus H = eigenvaluePlus H • eigenvectorPlus H := by
  have hchar : characteristicAt H (eigenvaluePlus H) = 0 :=
    characteristicAt_eigenvaluePlus H
  unfold eigenvectorPlus
  split_ifs with h
  · obtain ⟨hb, hE⟩ := h
    funext i
    fin_cases i <;>
      simp [hamiltonianMatrix, Matrix.mulVec, dotProduct, hb, hE]
  · funext i
    fin_cases i <;>
      simp [hamiltonianMatrix, Matrix.mulVec, dotProduct, characteristicAt] at hchar ⊢
    · ring
    · nlinarith [hchar]

/-- The declared lower eigenvector solves the actual 2x2 matrix eigenvalue
equation. -/
theorem hamiltonianMatrix_mulVec_eigenvectorMinus (H : TwoStateHamiltonian) :
    hamiltonianMatrix H *ᵥ eigenvectorMinus H = eigenvalueMinus H • eigenvectorMinus H := by
  have hchar : characteristicAt H (eigenvalueMinus H) = 0 :=
    characteristicAt_eigenvalueMinus H
  unfold eigenvectorMinus
  split_ifs with h
  · obtain ⟨hb, hE⟩ := h
    funext i
    fin_cases i <;>
      simp [hamiltonianMatrix, Matrix.mulVec, dotProduct, hb, hE]
  · funext i
    fin_cases i <;>
      simp [hamiltonianMatrix, Matrix.mulVec, dotProduct, characteristicAt] at hchar ⊢
    · ring
    · nlinarith [hchar]

/-- Gap at a diabatic crossing, `Delta_cross = 2 |b|` when `a = d`. This is a
coupling scale, not the gap field `Delta_ad`. -/
def crossingGap (H : TwoStateHamiltonian) : ℝ :=
  2 * |H.b|

/-- Rank-2 transversality test in the two-dimensional branching plane: the
determinant of the Jacobian of `q -> (u, v)` is nonzero. -/
def IsTransverse (detJacobian : ℝ) : Prop :=
  detJacobian ≠ 0

/-- Dimension of the intersection seam for `N` internal coordinates, under
transversality. The declared domain is `N >= 2`. -/
def seamDimension (internalDimension : Nat) : Nat :=
  internalDimension - 2

/-- A declared path through the two-state parameter space, a declared
lower-surface landscape, a finite path sample, a finite seam-segment sample,
and a declared initial (Franck-Condon) region. -/
structure CIPath where
  /-- The Hamiltonian along the path parameter `s`. -/
  point : ℝ → TwoStateHamiltonian
  /-- The declared lower-surface landscape along the path. -/
  landscape : ℝ → ℝ
  /-- Sampled path parameters. -/
  sample : List ℝ
  /-- Sampled path parameters that lie on the declared seam segment. -/
  seamSample : List ℝ
  /-- Path parameter of the declared initial (Franck-Condon) region. -/
  initial : ℝ

/-- Sampled minimum of the pointwise adiabatic gap along a path, a discrete M0
stand-in for `Delta_min = inf_s Delta_ad(P(s))`. A finite sample may miss the
seam, so a positive sampled minimum does not prove that the path avoids it. -/
def minimumAdiabaticGap (P : CIPath) : ℝ :=
  match P.sample with
  | [] => adiabaticGap (P.point P.initial)
  | s :: rest =>
      rest.foldl
        (fun acc t => min acc (adiabaticGap (P.point t)))
        (adiabaticGap (P.point s))

/-- Sampled accessibility barrier relative to the declared initial region. The
result is `none` for an empty seam sample: an empty sample is not silently
interpreted as a physical barrier of zero. -/
def accessibilityBarrier (P : CIPath) : Option ℝ :=
  match P.seamSample with
  | [] => none
  | s :: rest =>
      let reference := P.landscape P.initial
      some (rest.foldl
        (fun acc t => min acc (P.landscape t - reference))
        (P.landscape s - reference))

/-- A declared value of the accessibility barrier, with a nonempty-seam witness
carried by the `some` constructor. -/
def HasAccessibilityBarrier (P : CIPath) (b : ℝ) : Prop :=
  accessibilityBarrier P = some b

/-- Near-degeneracy predicate at a declared energy threshold `E*`: a sampled
geometry lies in the near-degeneracy set when its pointwise gap is at most
`E*`. This is not an accessibility predicate (M0 decision D14). -/
def NearDegenerateAt (H : TwoStateHamiltonian) (threshold : ℝ) : Prop :=
  adiabaticGap H ≤ threshold

/-- The sampled near-degeneracy set `N_CI(E*)`, not an accessibility set. -/
def nearDegenerateSamples (P : CIPath) (threshold : ℝ) : List ℝ :=
  P.sample.filter (fun s => adiabaticGap (P.point s) ≤ threshold)

/-- Definitional unfolding of the degeneracy predicate. -/
theorem isDegenerate_iff (H : TwoStateHamiltonian) :
    IsDegenerate H ↔ H.a = H.d ∧ H.b = 0 :=
  Iff.rfl

/-- Definitional unfolding of the transversality predicate. -/
theorem isTransverse_iff (detJacobian : ℝ) :
    IsTransverse detJacobian ↔ detJacobian ≠ 0 :=
  Iff.rfl

/-- Non-vacuity witness: the fully degenerate zero matrix. -/
def degenerateWitness : TwoStateHamiltonian :=
  { a := 0, b := 0, d := 0 }

/-- Avoided-crossing witness: gap `2` at `a = d = 0`, `b = 1`. -/
def avoidedCrossingWitness : TwoStateHamiltonian :=
  { a := 0, b := 1, d := 0 }

example : degenerateWitness.a = degenerateWitness.d := rfl

example : avoidedCrossingWitness.b = 1 := rfl

/-- A constant-matrix path with a declared landscape. -/
def pathConst (V : ℝ → ℝ) : CIPath where
  point := fun _ => degenerateWitness
  landscape := V
  sample := [0, 1]
  seamSample := [1]
  initial := 0

/-- A low-barrier landscape. -/
def landscapeLow (s : ℝ) : ℝ := 0.1 * s

/-- A high-barrier landscape. -/
def landscapeHigh (s : ℝ) : ℝ := 0.4 * s

/-- The same degenerate Hamiltonian with the low-barrier landscape has barrier
`0.1`. -/
example : accessibilityBarrier (pathConst landscapeLow) = some 0.1 := by
  norm_num [accessibilityBarrier, pathConst, landscapeLow]

/-- The same degenerate Hamiltonian with the high-barrier landscape has a
different barrier. -/
example : accessibilityBarrier (pathConst landscapeLow) ≠
    accessibilityBarrier (pathConst landscapeHigh) := by
  norm_num [accessibilityBarrier, pathConst, landscapeLow, landscapeHigh]

/-- A Hamiltonian with gap `|g|` at `a = d = 0`. -/
def gapModel (g : ℝ) : TwoStateHamiltonian :=
  { a := 0, b := g / 2, d := 0 }

/-- The squared gap of `gapModel g` is `g^2`. -/
theorem gapModel_gapSq (g : ℝ) : adiabaticGapSq (gapModel g) = g ^ 2 := by
  unfold adiabaticGapSq gapModel
  ring

/-- The gap of `gapModel g` is `|g|`. -/
theorem gapModel_gap (g : ℝ) : adiabaticGap (gapModel g) = |g| := by
  unfold adiabaticGap
  rw [gapModel_gapSq, Real.sqrt_sq_eq_abs]

/-- A constant-`gapModel` path with a declared landscape. -/
def pathGap (g : ℝ) (V : ℝ → ℝ) : CIPath where
  point := fun _ => gapModel g
  landscape := V
  sample := [0, 1]
  seamSample := [1]
  initial := 0

/-- Two different pointwise gaps, `0.1` and `0.3`, with the same declared
landscape barrier `0.1`. -/
example : adiabaticGap (gapModel 0.1) = 0.1 ∧
    adiabaticGap (gapModel 0.3) = 0.3 ∧
    accessibilityBarrier (pathGap 0.1 landscapeLow) = some 0.1 ∧
    accessibilityBarrier (pathGap 0.3 landscapeLow) = some 0.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gapModel_gap]; norm_num
  · rw [gapModel_gap]; norm_num
  · norm_num [accessibilityBarrier, pathGap, landscapeLow]
  · norm_num [accessibilityBarrier, pathGap, landscapeLow]

/-- Independence witness: two pointwise gaps with the same declared landscape
barrier. The gap does not determine the accessibility barrier. -/
theorem differentGaps_sameBarrier :
    adiabaticGap (gapModel 0.1) = 0.1 ∧
    adiabaticGap (gapModel 0.3) = 0.3 ∧
    accessibilityBarrier (pathGap 0.1 landscapeLow) = some 0.1 ∧
    accessibilityBarrier (pathGap 0.3 landscapeLow) = some 0.1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [gapModel_gap]; norm_num
  · rw [gapModel_gap]; norm_num
  · norm_num [accessibilityBarrier, pathGap, landscapeLow]
  · norm_num [accessibilityBarrier, pathGap, landscapeLow]

/-- Independence witness: one pointwise gap with two declared landscape
barriers. The accessibility barrier does not determine the gap. -/
theorem sameGap_differentBarriers :
    adiabaticGap (gapModel 0.2) = 0.2 ∧
    accessibilityBarrier (pathGap 0.2 landscapeLow) = some 0.1 ∧
    accessibilityBarrier (pathGap 0.2 landscapeHigh) = some 0.4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [gapModel_gap]; norm_num
  · norm_num [accessibilityBarrier, pathGap, landscapeLow]
  · norm_num [accessibilityBarrier, pathGap, landscapeHigh]

end CompChemGenealogy.Theories.CI
