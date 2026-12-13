/-
  Proofs of the Fick diffusion formalization (TH-000191).

  Fick 扩散形式化（TH-000191）的证明。
-/
import Statements

noncomputable section

open MeasureTheory

namespace FICK

/-- 中心 Gaussian 因子的二阶矩可积。

    The second moment of a centred Gaussian factor is integrable. -/
theorem integrable_sq_gaussianReal (v : NNReal) :
    Integrable (fun t : ℝ => t ^ 2) (ProbabilityTheory.gaussianReal 0 v) :=
  (memLp_two_iff_integrable_sq (f := fun x : ℝ => x) (by fun_prop)).mp
    (ProbabilityTheory.memLp_id_gaussianReal 2)

/-- 标准正态因子的二阶矩等于其方差参数：`∫ x² dN(0,v) = v`。

    The second moment of a centred Gaussian factor equals its variance
    parameter: `∫ x² dN(0,v) = v`. -/
theorem integral_sq_gaussianReal (v : NNReal) :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 v) = (v : ℝ) := by
  have h := ProbabilityTheory.variance_eq_integral
    (μ := ProbabilityTheory.gaussianReal 0 v) (X := fun x : ℝ => x) (by fun_prop)
  rw [ProbabilityTheory.variance_fun_id_gaussianReal,
    ProbabilityTheory.integral_id_gaussianReal] at h
  simpa using h.symm

/-- 传播子是概率测度。

    The propagator is a probability measure. -/
theorem propagator_univ (d : ℕ) (v : NNReal) : propagator d v Set.univ = 1 := by
  simp [propagator]

/-- 传播子的均方位移：`d` 个方差 `v` 的独立因子之和给出 `d v`。

    The mean-squared displacement of the propagator: the sum of `d`
    independent factors of variance `v` gives `d v`. -/
theorem msd_propagator (d : ℕ) (v : NNReal) :
    ∫ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ∂(propagator d v) = (d : ℝ) * (v : ℝ) := by
  rw [show (∫ x : Fin d → ℝ, (∑ i : Fin d, (x i) ^ 2) ∂(propagator d v))
      = ∫ x : Fin d → ℝ, (∑ i ∈ (Finset.univ : Finset (Fin d)), (x i) ^ 2) ∂(propagator d v)
      by simp]
  rw [integral_finsetSum (f := fun (i : Fin d) (x : Fin d → ℝ) => (x i) ^ 2)]
  · have hterm : ∀ i : Fin d,
        ∫ x : Fin d → ℝ, (x i) ^ 2 ∂(propagator d v) = (v : ℝ) := by
      intro i
      change ∫ x : Fin d → ℝ, (x i) ^ 2
          ∂(Measure.pi (fun (_ : Fin d) => ProbabilityTheory.gaussianReal 0 v :
            (Fin d) → Measure ℝ)) = (v : ℝ)
      rw [MeasureTheory.integral_comp_eval
        (μ := fun _ : Fin d => ProbabilityTheory.gaussianReal 0 v) (i := i)
        (f := fun t : ℝ => t ^ 2) (by fun_prop)]
      exact integral_sq_gaussianReal v
    rw [Finset.sum_congr rfl (fun i _ => hterm i)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp [nsmul_eq_mul]
  · intro i _
    change Integrable (fun x : Fin d → ℝ => (x i) ^ 2)
        (Measure.pi (fun (_ : Fin d) => ProbabilityTheory.gaussianReal 0 v :
          (Fin d) → Measure ℝ))
    exact MeasureTheory.integrable_comp_eval
      (μ := fun _ : Fin d => ProbabilityTheory.gaussianReal 0 v) (i := i)
      (f := fun t : ℝ => t ^ 2) (integrable_sq_gaussianReal v)

/-- 质量守恒：传播子的总测度为一，故总量等于源强度。

    Mass conservation: the propagator has total measure one, so the total
    amount equals the source strength. -/
theorem massStatement_proof (d : ℕ) (M D t : ℝ) : massStatement d M D t := by
  have h1 : fickPropagator d D t Set.univ = 1 := by
    unfold fickPropagator
    exact propagator_univ d (fickVariance D t)
  have h2 : (fickPropagator d D t).real Set.univ = 1 := by
    rw [Measure.real, h1]
    simp
  refine ⟨h1, ?_⟩
  unfold totalAmount
  rw [integral_const, h2, one_smul]

/-- 均方位移 `⟨|X_t|²⟩ = 2 d D t`。

    Mean-squared displacement `⟨|X_t|²⟩ = 2 d D t`. -/
theorem msdStatement_proof (d : ℕ) (D t : ℝ) (hD : 0 < D) (ht : 0 < t) :
    msdStatement d D t := by
  unfold msdStatement meanSquaredDisplacement fickPropagator
  rw [msd_propagator]
  have hv : (fickVariance D t : ℝ) = 2 * D * t := by
    unfold fickVariance
    exact Real.coe_toNNReal (2 * D * t) (by positivity)
  rw [hv]
  ring

/-- Fick 第二定律：第一定律与无源连续方程给出 `∂_t φ = D ∇²φ`。

    Fick's second law: the first law and the source-free continuity equation
    give `∂_t φ = D ∇²φ`. -/
theorem secondLaw_proof : secondLawStatement := by
  intro F _ _ D nabla div' phi dtphi J hcont hfirst
  have h : dtphi = -(div' J) := by
    rw [eq_neg_iff_add_eq_zero]
    exact hcont
  rw [h, hfirst]
  simp

/-- 主命题。

    The main proposition. -/
theorem Result_proof (d : ℕ) (M D t : ℝ) : Result d M D t := by
  intro _hM hD ht
  exact ⟨massStatement_proof d M D t, msdStatement_proof d D t hD ht⟩

/-- 见证：一维 `D = 1, t = 1` 给出 `⟨X²⟩ = 2`；三维 `D = 2, t = 1` 给出
    `⟨|X|²⟩ = 12`；`M = 5` 的总量为 `5`。

    Witness: `D = 1, t = 1` in one dimension gives `⟨X²⟩ = 2`; `D = 2, t = 1`
    in three dimensions gives `⟨|X|²⟩ = 12`; the amount for `M = 5` is `5`. -/
theorem witness : witnessStatement := by
  refine ⟨?_, ?_, (massStatement_proof 1 5 1 1).2⟩
  · have h := msdStatement_proof 1 1 1 (by norm_num) (by norm_num)
    unfold msdStatement at h
    simpa using h
  · have h := msdStatement_proof 3 2 1 (by norm_num) (by norm_num)
    unfold msdStatement at h
    norm_num at h
    exact h

end FICK
