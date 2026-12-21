import Definitions
import Mathlib.Tactic

/-!
# Proofs for the relation between TH-000227 and TH-000229

All proofs are elementary finite-dimensional algebra and interval-free real
arithmetic.  The central lemma is `rdmOp_pathCoeff`: right multiplication of a
diagonal coefficient operator by an orthogonal rotation leaves the one-particle
reduced density operator unchanged.  The main theorem `Result` packages the
conditional composition described in `Statements.lean`.
-/

namespace ChemRelation

open NO ChemLean.ACHYB
open MeasureTheory Set
open scoped Interval

noncomputable section

/-- A linear isometry equivalence has its inverse as adjoint, hence the
one-particle reduced density operator `2 C C*` is invariant under right
composition with the rotation. -/
lemma rdmOp_rotEq (θ : ℝ) :
    rdmOp ((diagOp witnessC).comp (rotEquiv θ).toLinearMap) =
      rdmOp (diagOp witnessC) := by
  apply LinearMap.ext
  intro x
  unfold rdmOp
  simp only [LinearMap.smul_apply, LinearMap.comp_apply]
  have hadj : LinearMap.adjoint (rotEquiv θ).toLinearMap =
      (rotEquiv θ).symm.toLinearMap :=
    LinearIsometryEquiv.adjoint_toLinearMap_eq_symm (rotEquiv θ)
  rw [LinearMap.adjoint_comp, hadj]
  simp

/-- The right one-particle reduced density operator is constant along the
bridge rotation family. -/
lemma rdmOp_pathCoeff (ψ : ℝ) :
    rdmOp (pathCoeff ψ) = rdmOp (diagOp witnessC) := by
  unfold pathCoeff
  exact rdmOp_rotEq (ψ * Real.pi / 2)

/-- Under any bridge model, the right one-particle reduced density operator at
the left state coordinate is the base diagonal witness operator. -/
lemma rdmOp_toCoeff (B : BridgeData) (ψ : ℝ) :
    rdmOp (B.toCoeff ψ) = rdmOp (diagOp witnessC) := by
  rw [B.toCoeff_eq ψ]
  exact rdmOp_pathCoeff ψ

/-- The natural-orbital eigenrelation at the bridged state. -/
lemma rdmOp_toCoeff_apply (B : BridgeData) (ψ : ℝ) (i : Fin 2) :
    rdmOp (B.toCoeff ψ) (orbBasis 2 i) = natOcc witnessC i • orbBasis 2 i := by
  rw [rdmOp_toCoeff]
  exact rdm_diag witnessC i

/-- The complex exponential at `π/2` is the imaginary unit. -/
lemma circle_exp_pi_div_two_coe : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
  rw [Circle.coe_exp]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]

/-- The inverse isometry sends the first orbital basis vector to `1`. -/
lemma isometry_symm_basis0 :
    (Complex.isometryOfOrthonormal (orbBasis (n := 2))).symm (orbBasis 2 0) = 1 := by
  have he0 : Complex.isometryOfOrthonormal (orbBasis (n := 2)) 1 = orbBasis 2 0 := by
    rw [Complex.isometryOfOrthonormal_apply]
    simp
  rw [← he0]
  simp

/-- The bridge at zero coordinate is the right diagonal principal-expansion
witness state. -/
lemma pathCoeff_zero : pathCoeff 0 = diagOp witnessC := by
  simp [pathCoeff, rotEquiv]

/-- A quarter-turn sends the first natural orbital to the second. -/
lemma rotEquiv_pi_div_two_basis0 :
    rotEquiv (Real.pi / 2) (orbBasis 2 0) = orbBasis 2 1 := by
  unfold rotEquiv
  change Complex.isometryOfOrthonormal (orbBasis 2)
    (rotation (Circle.exp (Real.pi / 2))
      ((Complex.isometryOfOrthonormal (orbBasis 2)).symm (orbBasis 2 0))) =
    orbBasis 2 1
  rw [isometry_symm_basis0, rotation_apply, mul_one]
  rw [Complex.isometryOfOrthonormal_apply]
  simp [circle_exp_pi_div_two_coe]

/-- The bridge sends the first basis vector at zero coordinate to `(4/5) b₀`. -/
lemma pathCoeff_zero_basis0 :
    pathCoeff 0 (orbBasis 2 0) = (4 / 5 : ℝ) • orbBasis 2 0 := by
  rw [pathCoeff_zero, diagOp_basis]
  simp [witnessC]

/-- At coordinate one the bridge has made a quarter-turn. -/
lemma pathCoeff_one :
    pathCoeff 1 = (diagOp witnessC).comp (rotEquiv (Real.pi / 2)).toLinearMap := by
  simp [pathCoeff]

/-- The quarter-turn sends `b₀` to `(3/5) b₁`. -/
lemma pathCoeff_one_basis0 :
    pathCoeff 1 (orbBasis 2 0) = (3 / 5 : ℝ) • orbBasis 2 1 := by
  rw [pathCoeff_one]
  simp [LinearMap.comp_apply, rotEquiv_pi_div_two_basis0, diagOp_basis, witnessC]

/-- The bridge path is nonconstant: its endpoints differ. -/
lemma pathCoeff_one_ne_zero : pathCoeff 1 ≠ pathCoeff 0 := by
  intro h
  have hval := congrArg (fun T : CoeffOp 2 => T (orbBasis 2 0)) h
  have hi := congrArg (fun x : Orb 2 => inner ℝ (orbBasis 2 0) x) hval
  rw [pathCoeff_one_basis0, pathCoeff_zero_basis0] at hi
  rw [inner_smul_right, inner_smul_right] at hi
  rw [inner_basis_basis, inner_basis_self] at hi
  norm_num at hi

/-- Under any bridge model, the right state at the left endpoint is the base
diagonal witness, and the path endpoints differ. -/
lemma toCoeff_endpoint_ne_zero (B : BridgeData) :
    B.toCoeff (linearWitness.groundState 0) = diagOp witnessC ∧
      B.toCoeff (linearWitness.groundState 1) ≠
        B.toCoeff (linearWitness.groundState 0) := by
  have h0 : linearWitness.groundState 0 = (0 : ℝ) := by
    change (0 : ℝ) = 0
    rfl
  have h1 : linearWitness.groundState 1 = (1 : ℝ) := by
    change (1 : ℝ) = 1
    rfl
  constructor
  · rw [h0, B.toCoeff_eq 0]
    exact pathCoeff_zero
  · rw [h1, h0]
    have hb1 : B.toCoeff (1 : ℝ) = pathCoeff 1 := B.toCoeff_eq 1
    have hb0 : B.toCoeff (0 : ℝ) = pathCoeff 0 := B.toCoeff_eq 0
    rw [hb1, hb0]
    exact pathCoeff_one_ne_zero

/-- The right witness state has natural occupations `32/25` and `18/25`. -/
lemma natOcc_witnessC_zero : natOcc witnessC 0 = 32 / 25 := by
  unfold natOcc witnessC
  norm_num

lemma natOcc_witnessC_one : natOcc witnessC 1 = 18 / 25 := by
  unfold natOcc witnessC
  norm_num

/-- The two natural occupations sum to the electron number `2`. -/
lemma natOcc_witnessC_sum : (∑ i : Fin 2, natOcc witnessC i) = 2 := by
  rw [natOcc_sum, hsSq_diag]
  simp [witnessC, Fin.sum_univ_two]
  norm_num

/-- The right unrenormalised rank-1 truncation error at the witness state. -/
lemma trunc_error_witnessC :
    hsSq (diagOp witnessC - truncOp 1 witnessC) = 9 / 25 := by
  rw [trunc_error]
  unfold tailWeightSq
  simp [witnessC, Fin.sum_univ_two]
  norm_num

/-- The ordered-weight premise for the right witness state. -/
lemma witnessC_ordered : OrderedWeights witnessC := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [witnessC] at hij ⊢ <;> norm_num

/-- The right witness state is normalised. -/
lemma witnessC_norm : hsSq (diagOp witnessC) = 1 := by
  rw [hsSq_diag]
  simp [witnessC, Fin.sum_univ_two]
  norm_num

/-- The retained prefix weight is positive. -/
lemma witnessC_prefix_pos : 0 < truncNormSq 1 witnessC := by
  unfold truncNormSq
  simp [witnessC, Fin.sum_univ_two]

/-- The right rank-1 renormalised truncation is rank at most one and has
squared Hilbert-Schmidt distance `2/5`. -/
lemma optimal_attained_witnessC :
    RankLe (normalizedTrunc 1 witnessC) 1 ∧
      hsSq (diagOp witnessC - normalizedTrunc 1 witnessC) = 2 / 5 := by
  have hopt := optimal_attained witnessC witnessC_ordered witnessC_norm
    (k := 1) witnessC_prefix_pos
  have hsqrt : Real.sqrt (16 / 25) = 4 / 5 := by
    have hsq : (16 / 25 : ℝ) = (4 / 5) ^ 2 := by norm_num
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 5)]
  refine ⟨hopt.1, ?_⟩
  rw [hopt.2]
  have htr : truncNormSq 1 witnessC = 16 / 25 := by
    unfold truncNormSq
    simp [witnessC, Fin.sum_univ_two]
    norm_num
  rw [htr, hsqrt]
  norm_num

/-- The left correlation energy is not the right unrenormalised truncation
error. -/
lemma correlationEnergy_ne_truncError :
    correlationEnergy linearWitness ≠
      hsSq (diagOp witnessC - truncOp 1 witnessC) := by
  rw [linearWitness_correlationEnergy, trunc_error_witnessC]
  norm_num

/-- The left correlation energy is not the right renormalised truncation
distance. -/
lemma correlationEnergy_ne_normalizedDistance :
    correlationEnergy linearWitness ≠
      hsSq (diagOp witnessC - normalizedTrunc 1 witnessC) := by
  rw [linearWitness_correlationEnergy, optimal_attained_witnessC.2]
  norm_num

lemma couplingEE_constantPath (lam : ℝ) : couplingEE constantPath lam = 3 := by
  simp [couplingEE, constantPath]

/-- The integrand `W` along the constant path is the constant `2`. -/
lemma W_constantPath (lam : ℝ) : W constantPath lam = 2 := by
  simp [W, couplingEE, constantPath]
  norm_num

/-- The constant path has zero correlation energy. -/
lemma constantPath_correlationEnergy : correlationEnergy constantPath = 0 := by
  unfold correlationEnergy xcEnergy exactExchange
  have hfun : (fun lam : ℝ => W constantPath lam) = fun _ => (2 : ℝ) := by
    funext lam
    exact W_constantPath lam
  rw [hfun]
  simp [W_constantPath]

/-- **Distinguishability boundary.**  Two admissible left paths, the moving
witness `linearWitness` and the constant path `constantPath`, have the same
right one-particle reduced density operator along their whole parameter ranges
but different correlation energies (`1` versus `0`).  Thus the right
natural-orbital/1-RDM data do not determine the left correlation energy. -/
theorem sameRightData_differentCorrelation (B : BridgeData) :
    (∀ lam : ℝ,
      rdmOp (B.toCoeff (constantPath.groundState lam)) =
        rdmOp (B.toCoeff (linearWitness.groundState lam))) ∧
      correlationEnergy constantPath = 0 ∧
      correlationEnergy linearWitness = 1 := by
  refine ⟨?_, constantPath_correlationEnergy, linearWitness_correlationEnergy⟩
  intro lam
  rw [rdmOp_toCoeff B (constantPath.groundState lam),
    rdmOp_toCoeff B (linearWitness.groundState lam)]


/-- **Proof of the primary relation theorem — conditional composition.**
For every bridge identification `B : ChemRelation.BridgeData`, the right
one-particle reduced density operator is constant along the concrete left
adiabatic path; its natural-orbital occupations are `32/25` and `18/25`; the
left path has `E_xc = 3`, `E_x = 2`, `E_c = 1`; the right rank-1 truncation
has errors `9/25` and `2/5`; the path is nonconstant; and `E_c` is numerically
distinct from both right truncation errors. -/
theorem result (B : BridgeData) : ResultStatement B := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro lam
    exact rdmOp_toCoeff B (linearWitness.groundState lam)
  · intro lam i
    exact rdmOp_toCoeff_apply B (linearWitness.groundState lam) i
  · exact ⟨natOcc_witnessC_zero, natOcc_witnessC_one, natOcc_witnessC_sum⟩
  · exact ⟨linearWitness_correlationEnergy, linearWitness_xcEnergy,
      linearWitness_exactExchange⟩
  · exact ⟨trunc_error_witnessC, optimal_attained_witnessC.1,
      optimal_attained_witnessC.2⟩
  · exact toCoeff_endpoint_ne_zero B
  · exact ⟨correlationEnergy_ne_truncError, correlationEnergy_ne_normalizedDistance⟩
  · exact ⟨constantPath_correlationEnergy,
      (sameRightData_differentCorrelation B).1⟩

end

end ChemRelation

