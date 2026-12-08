import Definitions

namespace LinearVariation

open scoped BigOperators Matrix

/-!
## Auxiliary lemmas

Everything below is stated for the real Euclidean model of `Definitions.lean`.
-/

section Aux

variable {M N : ℕ}

/-! ### Coefficient-space bridge -/

/-- `hamiltonianMatrix A F` is symmetric when `A` is. -/
theorem hamiltonianMatrix_isSymm {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) : (hamiltonianMatrix A F).IsSymm := by
  have hAt : Aᵀ = A := hA
  unfold Matrix.IsSymm hamiltonianMatrix
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hAt]
  simp [Matrix.mul_assoc]

/-- `overlapMatrix F` is always symmetric. -/
theorem overlapMatrix_isSymm (F : BasisFunctions M N) : (overlapMatrix F).IsSymm := by
  unfold Matrix.IsSymm overlapMatrix
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The overlap of two trial functions, expressed in coefficient space. -/
theorem trialState_dotProduct (F : BasisFunctions M N) (x y : Fin N → ℝ) :
    trialState F x ⬝ᵥ trialState F y = x ⬝ᵥ (overlapMatrix F *ᵥ y) := by
  unfold trialState overlapMatrix
  symm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

/-- The Hamiltonian matrix element between two trial functions, expressed in
coefficient space.  Self-adjointness of `A` is used here. -/
theorem trialState_dotProduct_hamiltonian {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (x y : Fin N → ℝ) :
    trialState F x ⬝ᵥ (A *ᵥ trialState F y) = x ⬝ᵥ (hamiltonianMatrix A F *ᵥ y) := by
  have hAt : Aᵀ = A := hA
  unfold trialState hamiltonianMatrix
  symm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose, hAt, ← Matrix.mulVec_mulVec,
    dotProduct_comm]
  exact Matrix.IsSymm.dotProduct_mulVec_comm hA

theorem overlapDenominator_eq (F : BasisFunctions M N) (c : Fin N → ℝ) :
    overlapDenominator F c = c ⬝ᵥ (overlapMatrix F *ᵥ c) :=
  trialState_dotProduct F c c

theorem energyNumerator_eq {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c : Fin N → ℝ) :
    energyNumerator A F c = c ⬝ᵥ (hamiltonianMatrix A F *ᵥ c) :=
  trialState_dotProduct_hamiltonian hA F c c

/-! ### The matrix elements of the card -/

/-- $H_{ij}=\langle f_i|\hat H|f_j\rangle$ with $f_i$ the $i$-th column of `F`. -/
theorem hamiltonianMatrix_apply (A : ExactHamiltonian M) (F : BasisFunctions M N)
    (i j : Fin N) :
    hamiltonianMatrix A F i j = (fun m => F m i) ⬝ᵥ (A *ᵥ (fun m => F m j)) := by
  unfold hamiltonianMatrix
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl (fun k _ => ?_))
  ring

/-- $S_{ij}=\langle f_i|f_j\rangle$ with $f_i$ the $i$-th column of `F`. -/
theorem overlapMatrix_apply (F : BasisFunctions M N) (i j : Fin N) :
    overlapMatrix F i j = (fun m => F m i) ⬝ᵥ (fun m => F m j) := by
  unfold overlapMatrix
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct]

/-! ### Elementary facts about the overlap -/

theorem eq_zero_of_dotProduct_self_eq_zero {n : Type*} [Fintype n] (w : n → ℝ)
    (h : w ⬝ᵥ w = 0) : w = 0 := by
  funext i
  have hnonneg : ∀ j ∈ (Finset.univ : Finset n), 0 ≤ w j * w j :=
    fun j _ => mul_self_nonneg (w j)
  have hi : w i * w i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
  rcases mul_eq_zero.mp hi with h0 | h0
  · simp [h0]
  · simp [h0]

theorem c_ne_zero_of_overlapDenominator_ne_zero (F : BasisFunctions M N) (c : Fin N → ℝ)
    (h : overlapDenominator F c ≠ 0) : c ≠ 0 := by
  intro hc
  subst hc
  simp [overlapDenominator, trialState] at h

/-! ### Quadratic expansions along a direction -/

theorem energyNumerator_smul {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c v : Fin N → ℝ) (t : ℝ) :
    energyNumerator A F (c + t • v) =
      energyNumerator A F c + 2 * t * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ c)) +
        t ^ 2 * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ v)) := by
  simp only [energyNumerator_eq hA]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hsym : c ⬝ᵥ (hamiltonianMatrix A F *ᵥ v) = v ⬝ᵥ (hamiltonianMatrix A F *ᵥ c) :=
    Matrix.IsSymm.dotProduct_mulVec_comm (hamiltonianMatrix_isSymm hA F)
  rw [hsym]
  ring

theorem overlapDenominator_smul (F : BasisFunctions M N) (c v : Fin N → ℝ) (t : ℝ) :
    overlapDenominator F (c + t • v) =
      overlapDenominator F c + 2 * t * (v ⬝ᵥ (overlapMatrix F *ᵥ c)) +
        t ^ 2 * (v ⬝ᵥ (overlapMatrix F *ᵥ v)) := by
  simp only [overlapDenominator_eq]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hsym : c ⬝ᵥ (overlapMatrix F *ᵥ v) = v ⬝ᵥ (overlapMatrix F *ᵥ c) :=
    Matrix.IsSymm.dotProduct_mulVec_comm (overlapMatrix_isSymm F)
  rw [hsym]
  ring

/-! ### The directional derivative of the variational energy -/

theorem hasDerivAt_quadratic (a b d : ℝ) :
    HasDerivAt (fun t : ℝ => a + 2 * t * b + t ^ 2 * d) (2 * b) 0 := by
  have hb : HasDerivAt (fun t : ℝ => 2 * t * b) (2 * b) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul 2).mul_const b using 1
    ring
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 * d) 0 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const d using 1
    norm_num
  have h := (hb.const_add a).add hd
  convert h using 1
  ring

/-- The directional derivative of $E_\phi$ along `v` at `c`.  This is the
formal content of "minimising $E_\phi$ with respect to the $c_i$". -/
theorem hasDerivAt_variationalEnergy {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c v : Fin N → ℝ) (hden : overlapDenominator F c ≠ 0) :
    HasDerivAt (fun t : ℝ => variationalEnergy A F (c + t • v))
      (2 * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ c) * overlapDenominator F c -
            energyNumerator A F c * (v ⬝ᵥ (overlapMatrix F *ᵥ c))) /
        (overlapDenominator F c) ^ 2) 0 := by
  have hnum : HasDerivAt (fun t : ℝ => energyNumerator A F (c + t • v))
      (2 * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ c))) 0 := by
    have hfun : (fun t : ℝ => energyNumerator A F (c + t • v)) =
        fun t => energyNumerator A F c +
          2 * t * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ c)) +
          t ^ 2 * (v ⬝ᵥ (hamiltonianMatrix A F *ᵥ v)) :=
      funext (fun t => energyNumerator_smul hA F c v t)
    rw [hfun]
    exact hasDerivAt_quadratic _ _ _
  have hden' : HasDerivAt (fun t : ℝ => overlapDenominator F (c + t • v))
      (2 * (v ⬝ᵥ (overlapMatrix F *ᵥ c))) 0 := by
    have hfun : (fun t : ℝ => overlapDenominator F (c + t • v)) =
        fun t => overlapDenominator F c +
          2 * t * (v ⬝ᵥ (overlapMatrix F *ᵥ c)) +
          t ^ 2 * (v ⬝ᵥ (overlapMatrix F *ᵥ v)) :=
      funext (fun t => overlapDenominator_smul F c v t)
    rw [hfun]
    exact hasDerivAt_quadratic _ _ _
  have h0 : overlapDenominator F (c + (0 : ℝ) • v) ≠ 0 := by
    simpa using hden
  have hd := hnum.div hden' h0
  unfold variationalEnergy
  convert hd using 1
  simp only [zero_smul, add_zero]
  ring

/-! ### The secular equations -/

/-- **Minimisation gives the secular equations.**  If the variational energy is
stationary at `c`, then `c` solves the secular equations at $E=E_\phi$. -/
theorem stationary_implies_secular {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c : Fin N → ℝ) (hden : overlapDenominator F c ≠ 0)
    (hst : IsVariationalStationary A F c) :
    IsSecularSolution A F (variationalEnergy A F c) c := by
  set H := hamiltonianMatrix A F
  set S := overlapMatrix F
  set a := energyNumerator A F c
  set d := overlapDenominator F c
  have hall : ∀ v : Fin N → ℝ, v ⬝ᵥ (H *ᵥ c) * d = a * (v ⬝ᵥ (S *ᵥ c)) := by
    intro v
    have h1 : HasDerivAt (fun t : ℝ => variationalEnergy A F (c + t • v)) 0 0 := hst v
    have h2 := hasDerivAt_variationalEnergy hA F c v hden
    have h3 : (0 : ℝ) =
        2 * (v ⬝ᵥ (H *ᵥ c) * d - a * (v ⬝ᵥ (S *ᵥ c))) / d ^ 2 := h1.unique h2
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have h4 : 2 * (v ⬝ᵥ (H *ᵥ c) * d - a * (v ⬝ᵥ (S *ᵥ c))) = 0 := by
      rcases div_eq_zero_iff.mp h3.symm with h | h
      · exact h
      · exact absurd h hd2
    linarith
  have hall2 : ∀ v : Fin N → ℝ, v ⬝ᵥ (H *ᵥ c - variationalEnergy A F c • (S *ᵥ c)) = 0 := by
    intro v
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hv := hall v
    have hE : variationalEnergy A F c = a / d := rfl
    have hrew : v ⬝ᵥ (H *ᵥ c) - variationalEnergy A F c * (v ⬝ᵥ (S *ᵥ c)) =
        (v ⬝ᵥ (H *ᵥ c) * d - a * (v ⬝ᵥ (S *ᵥ c))) / d := by
      rw [hE]
      field_simp [hden]
    rw [hrew, hv, sub_self, zero_div]
  have hself : (H *ᵥ c - variationalEnergy A F c • (S *ᵥ c)) ⬝ᵥ
      (H *ᵥ c - variationalEnergy A F c • (S *ᵥ c)) = 0 := hall2 _
  have hzero : H *ᵥ c - variationalEnergy A F c • (S *ᵥ c) = 0 :=
    eq_zero_of_dotProduct_self_eq_zero _ hself
  unfold IsSecularSolution secularMatrix
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
  exact hzero

/-- **A nontrivial secular solution forces the secular determinant to vanish.** -/
theorem det_eq_zero_of_secular_solution (A : ExactHamiltonian M) (F : BasisFunctions M N)
    (E : ℝ) (c : Fin N → ℝ) (hc : c ≠ 0) (hsec : IsSecularSolution A F E c) :
    (secularMatrix A F E).det = 0 := by
  by_contra hdet
  have hunit : IsUnit (secularMatrix A F E).det := isUnit_iff_ne_zero.mpr hdet
  have hinv : (secularMatrix A F E)⁻¹ * secularMatrix A F E = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  have h0 : (secularMatrix A F E)⁻¹ *ᵥ (secularMatrix A F E *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  rw [hsec, Matrix.mulVec_zero] at h0
  exact hc h0.symm

/-- **A secular solution has variational energy $E$.**  Equivalently
$\langle\phi|\hat H|\phi\rangle = E\,\langle\phi|\phi\rangle$. -/
theorem variationalEnergy_eq_of_secular {A : ExactHamiltonian M} (hA : A.IsSymm)
    (F : BasisFunctions M N) (c : Fin N → ℝ) (E : ℝ)
    (hden : overlapDenominator F c ≠ 0) (hsec : IsSecularSolution A F E c) :
    variationalEnergy A F c = E := by
  unfold IsSecularSolution secularMatrix at hsec
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hsec
  unfold variationalEnergy
  rw [energyNumerator_eq hA, overlapDenominator_eq]
  rw [hsec, dotProduct_smul, smul_eq_mul]
  have hd : c ⬝ᵥ (overlapMatrix F *ᵥ c) ≠ 0 := by
    simpa [overlapDenominator_eq] using hden
  exact mul_div_cancel_right₀ E hd

end Aux

/-!
## Unpacking the exact spectral data
-/

section Spectral

variable {M N : ℕ}

/-- Parseval identity for the exact eigenbasis. -/
theorem SpectralResolution.parseval {A : ExactHamiltonian M} (R : SpectralResolution A)
    (x : Fin M → ℝ) :
    x ⬝ᵥ x = ∑ k, (R.eigenvec k ⬝ᵥ x) ^ 2 := by
  have hx : x ⬝ᵥ x = (∑ k, (R.eigenvec k ⬝ᵥ x) • R.eigenvec k) ⬝ᵥ
      (∑ k, (R.eigenvec k ⬝ᵥ x) • R.eigenvec k) :=
    congrArg₂ (· ⬝ᵥ ·) (R.complete x) (R.complete x)
  rw [hx]
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Finset.mul_sum]
  simp only [R.orthonorm, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- Spectral decomposition of the exact energy expectation value. -/
theorem SpectralResolution.energy_decomposition {A : ExactHamiltonian M}
    (R : SpectralResolution A) (x : Fin M → ℝ) :
    x ⬝ᵥ (A *ᵥ x) = ∑ k, R.energy k * (R.eigenvec k ⬝ᵥ x) ^ 2 := by
  have hAx0 : A *ᵥ x = A *ᵥ ∑ k, (R.eigenvec k ⬝ᵥ x) • R.eigenvec k :=
    congrArg (A *ᵥ ·) (R.complete x)
  have hAx : A *ᵥ x = ∑ k, ((R.eigenvec k ⬝ᵥ x) * R.energy k) • R.eigenvec k := by
    rw [hAx0, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.mulVec_smul, R.eigen k, smul_smul]
  have h : x ⬝ᵥ (A *ᵥ x) =
      (∑ k, (R.eigenvec k ⬝ᵥ x) • R.eigenvec k) ⬝ᵥ
        (∑ k, ((R.eigenvec k ⬝ᵥ x) * R.energy k) • R.eigenvec k) :=
    congrArg₂ (· ⬝ᵥ ·) (R.complete x) hAx
  rw [h]
  simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Finset.mul_sum]
  simp only [R.orthonorm, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  ring

/-- **Rayleigh–Ritz variational principle for the ground level.**  Every trial
function with nonvanishing norm has variational energy at least the lowest
exact energy. -/
theorem SpectralResolution.ground_le_variationalEnergy {A : ExactHamiltonian M}
    (R : SpectralResolution A) (F : BasisFunctions M N) (c : Fin N → ℝ)
    (hden : overlapDenominator F c ≠ 0) :
    R.energy R.lowest ≤ variationalEnergy A F c := by
  set x := trialState F c
  have hnum : energyNumerator A F c = ∑ k, R.energy k * (R.eigenvec k ⬝ᵥ x) ^ 2 :=
    R.energy_decomposition x
  have hden' : overlapDenominator F c = ∑ k, (R.eigenvec k ⬝ᵥ x) ^ 2 :=
    R.parseval x
  have hnn : 0 ≤ overlapDenominator F c := by
    rw [hden']
    exact Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hdpos : 0 < overlapDenominator F c := lt_of_le_of_ne hnn (Ne.symm hden)
  have hle : R.energy R.lowest * overlapDenominator F c ≤ energyNumerator A F c := by
    rw [hnum, hden', Finset.mul_sum]
    refine Finset.sum_le_sum (fun k _ => ?_)
    exact mul_le_mul_of_nonneg_right (R.lowest_le k) (sq_nonneg _)
  unfold variationalEnergy
  rw [le_div_iff₀ hdpos]
  exact hle

/-- The same bound, phrased through the shared kernel interface
`ChemLean.Kernel.VariationalInterface`. -/
theorem rayleighRitzInterface_ground_le {A : ExactHamiltonian M} (R : SpectralResolution A)
    (F : BasisFunctions M N) (c : Fin N → ℝ) (hden : overlapDenominator F c ≠ 0) :
    (rayleighRitzInterface A F R).energy 0 ≤
      (rayleighRitzInterface A F R).energyExpectation c := by
  have h0 : (rayleighRitzInterface A F R).energy 0 = R.energy R.lowest := by
    change (if h : 0 < M then R.energy ⟨0, h⟩ else R.energy R.lowest) = R.energy R.lowest
    simp [SpectralResolution.lowest, R.dim_pos]
  rw [h0]
  exact R.ground_le_variationalEnergy F c hden

end Spectral

end LinearVariation
