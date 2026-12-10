/-
  TH-000142 — Reciprocal Lattice and the Laue Diffraction Condition (RECIP)

  Proofs module.

  The proof has three independent parts:

  * scalar-triple-product identities give `a_i · b_j = 2π δ_ij`;
  * bilinearity of the inner product gives `G · R = 2π N` for an integer `N`,
    hence `exp(i G · R) = 1`;
  * the law of cosines, the elastic equal-norm hypothesis and the half-angle
    identity give `|k_f-k_i| = 2|k_i| sin θ`; substituting `|k_i| = 2π/λ`
    and `d = 2π/|G|` gives first-order Bragg diffraction.  The same argument
    applied to `n G` gives the higher-order condition.

  理论卡编号 TH-000142 —— 倒易点阵与 Laue 衍射条件（RECIP），证明模块。

  证明分为三个独立部分：

  * 由标量三重积恒等式得到 `a_i · b_j = 2π δ_ij`；
  * 由内积双线性得到 `G · R = 2π N`（`N` 为整数），故
    `exp(i G · R) = 1`；
  * 由余弦定理、弹性散射的等模条件及半角恒等式得到
    `|k_f-k_i| = 2|k_i| sin θ`；代入 `|k_i| = 2π/λ` 与
    `d = 2π/|G|` 即得一阶 Bragg 衍射条件。对 `n G` 重复同一论证得到
    高阶条件。
-/

import Definitions

set_option maxHeartbeats 1000000

noncomputable section

namespace RECIP

/-- Reciprocal-basis duality, including all off-diagonal zero entries. -/
theorem reciprocal_duality (C : PrimitiveBasis) (i j : Fin 3) :
    inner ℝ (C.a i) (C.b j) = 2 * Real.pi * (if i = j then 1 else 0) := by
  have hself (u v : Vec3) : inner ℝ u (cross v u) = 0 := by
    simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hleft (u v : Vec3) : inner ℝ u (cross u v) = 0 := by
    simp [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hcyclic (u v w : Vec3) : inner ℝ v (cross w u) = inner ℝ u (cross v w) := by
    have h₁ : inner ℝ v (cross w u) = inner ℝ w (cross u v) := by
      simpa [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        triple_product_permutation v w u
    exact h₁.trans (by
      simpa [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        triple_product_permutation w u v)
  have hcyclic' (u v w : Vec3) : inner ℝ w (cross u v) = inner ℝ u (cross v w) := by
    simpa [cross, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      triple_product_permutation w u v
  have hV : inner ℝ (C.a 0) (cross (C.a 1) (C.a 2)) ≠ 0 := ne_of_gt C.volume_pos
  have hV1 : inner ℝ (C.a 1) (cross (C.a 2) (C.a 0)) ≠ 0 := by
    rw [hcyclic]
    exact hV
  have hV2 : inner ℝ (C.a 2) (cross (C.a 0) (C.a 1)) ≠ 0 := by
    rw [hcyclic']
    exact hV
  fin_cases i <;> fin_cases j <;>
    simp [PrimitiveBasis.b, reciprocalBasis, cellVolume, inner_smul_right,
      hself, hleft, hcyclic] <;>
    field_simp [hV, hV1, hV2] <;>
    try exact hcyclic _ _ _

/-- The inner product of a reciprocal vector and a lattice vector is an integer
    multiple of `2π`. -/
theorem reciprocal_inner_lattice (C : PrimitiveBasis) (h n : Fin 3 → ℤ) :
    inner ℝ (reciprocalVector C.a h) (latticeVector C.a n) =
      2 * Real.pi * ((h 0 * n 0 + h 1 * n 1 + h 2 * n 2 : ℤ) : ℝ) := by
  have hd (i j : Fin 3) : inner ℝ (reciprocalBasis C.a i) (C.a j) =
      2 * Real.pi * (if j = i then 1 else 0) := by
    change inner ℝ (C.b i) (C.a j) = _
    rw [real_inner_comm]
    exact reciprocal_duality C j i
  simp [reciprocalVector, latticeVector, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, hd]
  ring

/-- Laue phase rule: every reciprocal-lattice vector has unit phase on every
    lattice translation. -/
theorem laue_phase (C : PrimitiveBasis) (h n : Fin 3 → ℤ) :
    phase (reciprocalVector C.a h) (latticeVector C.a n) = 1 := by
  rw [phase, reciprocal_inner_lattice]
  have hz : (((2 * Real.pi * ((h 0 * n 0 + h 1 * n 1 + h 2 * n 2 : ℤ) : ℝ) : ℝ) : ℂ) *
      Complex.I) =
      ((h 0 * n 0 + h 1 * n 1 + h 2 * n 2 : ℤ) : ℂ) *
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hz]
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_int_mul_two_pi_mul_I (h 0 * n 0 + h 1 * n 1 + h 2 * n 2)

/-- Elastic scattering with Bragg angle `θ` obeys
    `|k_f-k_i| = 2|k_i| sin θ`. -/
theorem elastic_norm_eq (lam : ℝ) (kᵢ k_f : Vec3) (E : ElasticScattering lam kᵢ k_f)
    (B : BraggAngle kᵢ k_f) :
    ‖k_f - kᵢ‖ = 2 * ‖kᵢ‖ * Real.sin B.theta := by
  have hsin : 0 ≤ Real.sin B.theta :=
    Real.sin_nonneg_of_nonneg_of_le_pi B.theta_nonneg
      (by linarith [Real.pi_pos, B.theta_le_pi_div_two])
  have hsq : ‖k_f - kᵢ‖ * ‖k_f - kᵢ‖ =
      (2 * ‖kᵢ‖ * Real.sin B.theta) * (2 * ‖kᵢ‖ * Real.sin B.theta) := by
    calc
      ‖k_f - kᵢ‖ * ‖k_f - kᵢ‖ =
          ‖k_f‖ * ‖k_f‖ + ‖kᵢ‖ * ‖kᵢ‖ -
            2 * ‖k_f‖ * ‖kᵢ‖ * Real.cos (InnerProductGeometry.angle k_f kᵢ) :=
        InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle k_f kᵢ
      _ = ‖kᵢ‖ * ‖kᵢ‖ + ‖kᵢ‖ * ‖kᵢ‖ -
            2 * ‖kᵢ‖ * ‖kᵢ‖ * Real.cos (2 * B.theta) := by
        rw [E.scattered_norm, E.incident_norm, InnerProductGeometry.angle_comm,
          B.scattering_angle]
      _ = (2 * ‖kᵢ‖ * Real.sin B.theta) * (2 * ‖kᵢ‖ * Real.sin B.theta) := by
        rw [Real.cos_two_mul]
        nlinarith [Real.sin_sq_add_cos_sq B.theta]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by simpa [pow_two] using hsq)

/-- The two norm formulas appearing in the card, under the Laue condition. -/
theorem laue_norm_eq (lam : ℝ) (kᵢ k_f G : Vec3) (E : ElasticScattering lam kᵢ k_f)
    (B : BraggAngle kᵢ k_f) (hL : LaueCondition kᵢ k_f G) :
    ‖G‖ = 2 * ‖kᵢ‖ * Real.sin B.theta ∧
      ‖G‖ = (4 * Real.pi * Real.sin B.theta) / lam := by
  have hq := elastic_norm_eq lam kᵢ k_f E B
  have hqG : ‖G‖ = 2 * ‖kᵢ‖ * Real.sin B.theta := by
    change k_f - kᵢ = G at hL
    rwa [← hL]
  refine ⟨hqG, ?_⟩
  rw [hqG, E.incident_norm]
  ring

/-- The Laue condition implies the first-order Bragg condition.  The hypothesis
    `G ≠ 0` is exactly the domain condition for `d_{hkl} = 2π/|G|`. -/
theorem laue_implies_bragg (lam : ℝ) (kᵢ k_f G : Vec3) (E : ElasticScattering lam kᵢ k_f)
    (B : BraggAngle kᵢ k_f) (hL : LaueCondition kᵢ k_f G) (hG : G ≠ 0) :
    FirstOrderBraggCondition lam (interplanarSpacing G) B.theta := by
  have hnorm : ‖G‖ = (4 * Real.pi * Real.sin B.theta) / lam :=
    (laue_norm_eq lam kᵢ k_f G E B hL).2
  have hcross : lam * ‖G‖ = 4 * Real.pi * Real.sin B.theta := by
    rw [hnorm]
    field_simp [ne_of_gt E.wavelength_pos]
  unfold FirstOrderBraggCondition interplanarSpacing
  field_simp [norm_ne_zero_iff.mpr hG]
  convert hcross using 1 <;> norm_num

/-- Norm scaling for the `n`-th integer multiple of a reciprocal vector. -/
theorem higherOrderVector_norm (G : Vec3) (n : ℕ) :
    ‖higherOrderVector G n‖ = (n : ℝ) * ‖G‖ := by
  simp [higherOrderVector, norm_smul]

/-- Higher-order Bragg condition for `q = n G`, with positive order `n`. -/
theorem higher_order_bragg (n : ℕ) (hn : 0 < n) (lam : ℝ) (kᵢ k_f G : Vec3)
    (E : ElasticScattering lam kᵢ k_f) (B : BraggAngle kᵢ k_f)
    (hL : LaueCondition kᵢ k_f (higherOrderVector G n)) (hG : G ≠ 0) :
    HigherOrderBraggCondition n lam (interplanarSpacing G) B.theta := by
  have hq := elastic_norm_eq lam kᵢ k_f E B
  change k_f - kᵢ = higherOrderVector G n at hL
  have hnorm : (n : ℝ) * ‖G‖ = (4 * Real.pi * Real.sin B.theta) / lam := by
    rw [← higherOrderVector_norm, ← hL]
    rw [hq, E.incident_norm]
    ring
  have hcross : (n : ℝ) * lam * ‖G‖ = 4 * Real.pi * Real.sin B.theta := by
    calc
      (n : ℝ) * lam * ‖G‖ = lam * ((n : ℝ) * ‖G‖) := by ring
      _ = lam * ((4 * Real.pi * Real.sin B.theta) / lam) := by rw [hnorm]
      _ = 4 * Real.pi * Real.sin B.theta := by
        field_simp [ne_of_gt E.wavelength_pos]
  unfold HigherOrderBraggCondition interplanarSpacing
  field_simp [norm_ne_zero_iff.mpr hG]
  convert hcross using 1 <;> norm_num

/-- Integer multiples of reciprocal vectors remain reciprocal-lattice vectors. -/
theorem higherOrderVector_isReciprocal (C : PrimitiveBasis) {G : Vec3}
    (hG : IsReciprocalVector C.a G) (n : ℕ) :
    IsReciprocalVector C.a (higherOrderVector G n) := by
  rcases hG with ⟨h, rfl⟩
  refine ⟨fun i => (n : ℤ) * h i, ?_⟩
  simp [higherOrderVector, reciprocalVector, Int.cast_mul, smul_add, smul_smul]

/-- No reciprocal basis vector vanishes when `V_c > 0`. -/
theorem reciprocal_basis_ne_zero (C : PrimitiveBasis) (i : Fin 3) : C.b i ≠ 0 := by
  intro hb
  have hd := reciprocal_duality C i i
  simp [hb] at hd

/-- Nonvacuity: every admissible primitive basis has a nonzero reciprocal vector,
    so the interplanar-spacing definition has a nonempty domain of examples. -/
theorem exists_nonzero_reciprocal_vector (C : PrimitiveBasis) :
    ∃ G : Vec3, IsReciprocalVector C.a G ∧ G ≠ 0 := by
  refine ⟨C.b 0, ⟨![1, 0, 0], ?_⟩, reciprocal_basis_ne_zero C 0⟩
  simp [reciprocalVector, PrimitiveBasis.b]

/-- The spacing `2π/|G|` is strictly positive on its declared domain. -/
theorem interplanarSpacing_pos {G : Vec3} (hG : G ≠ 0) : 0 < interplanarSpacing G := by
  unfold interplanarSpacing
  exact div_pos (mul_pos (by norm_num) Real.pi_pos) (norm_pos_iff.mpr hG)

/-- Explicit nonvacuity witness: the standard cubic cell has unit volume. -/
theorem cubic_volume_eq_one :
    cellVolume (cubicVectors 0) (cubicVectors 1) (cubicVectors 2) = 1 := by
  simp [cubicVectors, cellVolume, cross, cross_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]

/-- The cubic witness instantiates the full reciprocal-duality theorem. -/
theorem cubic_reciprocal_duality (i j : Fin 3) :
    inner ℝ (cubicVectors i) (reciprocalBasis cubicVectors j) =
      2 * Real.pi * (if i = j then 1 else 0) := by
  let C : PrimitiveBasis := ⟨cubicVectors, by rw [cubic_volume_eq_one]; norm_num⟩
  exact reciprocal_duality C i j

/-- The cubic witness also instantiates the nontrivial Laue phase theorem. -/
theorem cubic_phase_example :
    phase (reciprocalVector cubicVectors ![1, 0, 0])
      (latticeVector cubicVectors ![1, 0, 0]) = 1 := by
  let C : PrimitiveBasis := ⟨cubicVectors, by rw [cubic_volume_eq_one]; norm_num⟩
  exact laue_phase C ![1, 0, 0] ![1, 0, 0]

end RECIP
