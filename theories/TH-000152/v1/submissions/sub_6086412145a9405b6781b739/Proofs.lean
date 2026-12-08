/-
  TH-000152 — Time-Dependent Schrödinger Equation and Unitary Evolution
  Proofs module.

  The mathematical development follows the card.

  1. The evolution operator `U(t) = exp(t • (-i Ĥ / ħ))` is unitary.  Its
     generator is skew-adjoint, and the exponential of a skew-adjoint element of
     a star Banach algebra is unitary.  Consequently `U(t)` preserves the inner
     product and the norm, and `U` is a one-parameter unitary group with
     `U(0) = 1` and `U(s+t) = U(s)U(t)`.
  2. `U(t)` solves the time-dependent Schrödinger equation
     `i ħ ∂ₜ U(t)ψ = Ĥ U(t)ψ`, and its generator commutes with `Ĥ`.
  3. For time-independent self-adjoint `Ĥ`: the expectation value of `Ĥ` is
     conserved, `d⟨Ĥ⟩/dt = 0`; an eigenstate `Ĥψ = εψ` evolves only by the phase
     `e^{-iεt/ħ}`; and linearity gives preservation of superpositions.
  4. For a general time-dependent family of self-adjoint Hamiltonians `Ĥ(t)`,
     any differentiable solution of `i ħ Ψ' = Ĥ(t)Ψ` has constant squared norm,
     `‖Ψ(t)‖² = ‖Ψ(0)‖²`; equivalently `d‖Ψ‖²/dt = 0`.  Thus normalization is
     preserved for Hermitian time-dependent Hamiltonians as well.

  理论卡 TH-000152 —— 含时 Schrödinger 方程与酉演化，证明模块。

  数学论证按理论卡展开。

  1. 演化算子 `U(t) = exp(t • (-i Ĥ / ħ))` 是酉算子。其生成元反自伴，而星
     Banach 代数中反自伴元素的指数是酉元。因此 `U(t)` 保持内积与范数，且 `U`
     满足 `U(0) = 1`、`U(s+t) = U(s)U(t)` 的单参数酉群律。
  2. `U(t)` 满足含时 Schrödinger 方程
     `i ħ ∂ₜ U(t)ψ = Ĥ U(t)ψ`，且其生成元与 `Ĥ` 对易。
  3. 对不含时的自伴 `Ĥ`：`Ĥ` 的期望值守恒，`d⟨Ĥ⟩/dt = 0`；本征态
     `Ĥψ = εψ` 只发生相位演化 `e^{-iεt/ħ}`；线性性给出态叠加的保持。
  4. 对一般含时的自伴 Hamilton 量族 `Ĥ(t)`，`i ħ Ψ' = Ĥ(t)Ψ` 的任意可微解
     满足平方范数守恒，`‖Ψ(t)‖² = ‖Ψ(0)‖²`；等价地 `d‖Ψ‖²/dt = 0`。因此对
     Hermitian 含时 Hamilton 量，归一化同样保持。
-/
import Definitions

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

open scoped InnerProductSpace

noncomputable section

namespace TDSE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-! ## The generated unitary group -/

/-- The evolution operator at time zero is the identity. -/
theorem evolution_zero (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E) :
    evolution C H 0 = 1 := by
  unfold evolution
  simp

/-- `-i Ĥ / ħ` is skew-adjoint when `Ĥ` is self-adjoint. -/
theorem star_generator (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) : star (generator C H) = -generator C H := by
  unfold generator
  rw [star_smul, hH]
  have hc : star (-(Complex.I : ℂ) / (reducedPlanck C : ℂ)) =
      (Complex.I : ℂ) / (reducedPlanck C : ℂ) := by
    rw [star_div₀, star_neg]
    simp only [Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hc]
  module

theorem generator_mem_skewAdjoint (C : ChemLean.Kernel.PhysicalConstants)
    (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) :
    generator C H ∈ skewAdjoint (E →L[ℂ] E) := by
  rw [skewAdjoint.mem_iff, star_generator C H hH]

theorem real_smul_generator_mem_skewAdjoint (C : ChemLean.Kernel.PhysicalConstants)
    (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (t : ℝ) :
    t • generator C H ∈ skewAdjoint (E →L[ℂ] E) := by
  rw [skewAdjoint.mem_iff, star_smul, star_generator C H hH]
  module

/-- `U(t)` is unitary: it is the exponential of the skew-adjoint generator
`t • (-i Ĥ / ħ)`. -/
theorem evolution_unitary (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) (t : ℝ) : evolution C H t ∈ unitary (E →L[ℂ] E) := by
  unfold evolution
  exact NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
    (real_smul_generator_mem_skewAdjoint C H hH t)

/-- The one-parameter group law `U(s+t) = U(s)U(t)`. -/
theorem evolution_group (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (s t : ℝ) : evolution C H (s + t) = evolution C H s * evolution C H t := by
  unfold evolution
  rw [add_smul]
  rw [NormedSpace.exp_add_of_commute]
  exact (Commute.refl (generator C H)).smul_left s |>.smul_right t

/-- The generator commutes with every member of the generated group. -/
theorem evolution_commutes_generator (C : ChemLean.Kernel.PhysicalConstants)
    (H : E →L[ℂ] E) (t : ℝ) : Commute (generator C H) (evolution C H t) := by
  unfold evolution
  exact (Commute.refl (generator C H)).smul_right t |>.exp_right

theorem evolution_mul_generator (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (t : ℝ) : evolution C H t * generator C H = generator C H * evolution C H t :=
  (evolution_commutes_generator C H t).symm.eq

/-- The evolution operator family is a unitary family: unitary at every time,
identity at time zero, and a one-parameter group. -/
theorem evolution_isUnitaryFamily (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) : IsUnitaryFamily (evolution C H) :=
  ⟨evolution_unitary C H hH, evolution_zero C H, fun s t => evolution_group C H s t⟩

/-! ## Preservation of inner products, norms and superpositions -/

theorem evolution_inner_preserved (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) (t : ℝ) (φ ψ : E) :
    ⟪evolution C H t φ, evolution C H t ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary (evolution_unitary C H hH t) φ ψ

theorem evolution_norm_preserved (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) (t : ℝ) (ψ : E) :
    ‖evolution C H t ψ‖ = ‖ψ‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (evolution_unitary C H hH t) ψ

theorem evolution_norm_sq_preserved (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) (t : ℝ) (ψ : E) :
    ‖evolution C H t ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [evolution_norm_preserved C H hH t ψ]

/-- The evolution is complex-linear, hence preserves arbitrary superpositions
together with their relative phases. -/
theorem evolution_superposition (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (t : ℝ) (a b : ℂ) (φ ψ : E) :
    evolution C H t (a • φ + b • ψ) = a • evolution C H t φ + b • evolution C H t ψ := by
  rw [map_add, map_smul, map_smul]

/-! ## The Schrödinger equation for the exponential evolution -/

/-- `U(t)` solves `i ħ ∂ₜ U = Ĥ U` as an operator-valued derivative. -/
theorem evolution_hasDerivAt (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => evolution C H s) (evolution C H t * generator C H) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (𝔸 := E →L[ℂ] E) (generator C H) t
  simpa [evolution] using h

/-- `U(t)ψ` solves the time-dependent Schrödinger equation with the time-independent
Hamiltonian `Ĥ`. -/
theorem evolution_apply_hasDerivAt (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (t : ℝ) (ψ : E) :
    HasDerivAt (fun s : ℝ => evolution C H s ψ)
      ((-(Complex.I : ℂ) / (reducedPlanck C : ℂ)) • H (evolution C H t ψ)) t := by
  have hUf : HasFDerivAt (fun s : ℝ => evolution C H s)
      (ContinuousLinearMap.toSpanSingleton ℝ (evolution C H t * generator C H)) t :=
    (evolution_hasDerivAt C H t).hasFDerivAt
  have hφ : HasFDerivAt (fun A : E →L[ℂ] E => A ψ)
      ((ContinuousLinearMap.apply ℂ E ψ).restrictScalars ℝ) (evolution C H t) :=
    (ContinuousLinearMap.apply ℂ E ψ).restrictScalars ℝ |>.hasFDerivAt
  have hcomp := hφ.comp t hUf
  have hstate : HasDerivAt (fun s : ℝ => evolution C H s ψ)
      ((evolution C H t * generator C H) ψ) t := by
    convert hcomp.hasDerivAt using 2
    · rfl
    · simp
  have heq : (evolution C H t * generator C H) ψ = generator C H (evolution C H t ψ) := by
    rw [mul_apply_eq_comp, ← mul_apply_eq_comp,
      evolution_mul_generator, mul_apply_eq_comp]
  rw [heq] at hstate
  simpa [generator, smul_apply] using hstate

/-- The exponential evolution family solves the time-dependent Schrödinger equation
in the sense of `SolvesTDSE`. -/
theorem evolution_solvesTDSE (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (ψ : E) : SolvesTDSE C (fun _ : ℝ => H) (fun t : ℝ => evolution C H t ψ) := by
  intro t
  exact evolution_apply_hasDerivAt C H t ψ

/-! ## Conservation of the Hamiltonian expectation value -/

theorem commute_H_evolution (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E) (t : ℝ) :
    Commute H (evolution C H t) := by
  unfold evolution generator
  exact ((Commute.refl H).smul_right (-(Complex.I : ℂ) / (reducedPlanck C : ℂ))).smul_right t
    |>.exp_right

/-- For time-independent self-adjoint `Ĥ`, the expectation value of `Ĥ` is conserved. -/
theorem energy_expectation_conserved (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (hH : IsSelfAdjoint H) (ψ : E) (t : ℝ) :
    energyExpectation H (evolution C H t ψ) = energyExpectation H ψ := by
  unfold energyExpectation
  have hUH : H (evolution C H t ψ) = evolution C H t (H ψ) := by
    rw [← mul_apply_eq_comp, (commute_H_evolution C H t).eq,
      mul_apply_eq_comp]
  rw [hUH, evolution_inner_preserved C H hH]

/-- The time derivative of `⟨Ĥ⟩` vanishes at every time. -/
theorem energy_expectation_hasDerivAt_zero (C : ChemLean.Kernel.PhysicalConstants)
    (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (ψ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => energyExpectation H (evolution C H s ψ)) 0 t := by
  have hfun : (fun s : ℝ => energyExpectation H (evolution C H s ψ)) =
      fun _ => energyExpectation H ψ :=
    funext fun s => energy_expectation_conserved C H hH ψ s
  rw [hfun]
  exact hasDerivAt_const t _

/-! ## Stationary states: phase-only evolution -/

/-- If `Ĥψ = εψ`, then `U(t)ψ = e^{-iεt/ħ}ψ`.  In particular the state remains an
eigenstate of `Ĥ` with the same eigenvalue and only its phase changes. -/
theorem evolution_stationary (C : ChemLean.Kernel.PhysicalConstants) (H : E →L[ℂ] E)
    (ψ : E) (ε : ℂ) (hψ : H ψ = ε • ψ) (t : ℝ) :
    evolution C H t ψ =
      NormedSpace.exp (-(Complex.I * (t : ℂ) * ε / (reducedPlanck C : ℂ))) • ψ := by
  set cH : ℂ := -(Complex.I * (t : ℂ) / (reducedPlanck C : ℂ)) with hcH
  have htg : t • generator C H = cH • H := by
    unfold generator
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
    congr 1
    rw [hcH]
    have hħ : ((reducedPlanck C : ℂ)) ≠ 0 := by
      exact_mod_cast reducedPlanck_ne_zero C
    field_simp [hħ]
    try ring_nf
    try rfl
  set c : ℂ := -(Complex.I * (t : ℂ) * ε / (reducedPlanck C : ℂ)) with hc
  have hcε : cH * ε = c := by
    rw [hcH, hc]
    have hħ : ((reducedPlanck C : ℂ)) ≠ 0 := by
      exact_mod_cast reducedPlanck_ne_zero C
    field_simp [hħ]
    try ring_nf
    try rfl
  have hstep : (t • generator C H) ψ = c • ψ := by
    rw [htg, smul_apply, hψ, smul_smul, hcε]
  have hpow : ∀ n : ℕ, ((t • generator C H) ^ n) ψ = c ^ n • ψ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ, mul_apply_eq_comp, hstep, map_smul, ih, smul_smul]
        congr 1
        rw [pow_succ]
        ring
  have hsumop : Summable (fun n : ℕ => (Nat.factorial n : ℂ)⁻¹ • (t • generator C H) ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (t • generator C H)
  have hsum : Summable (fun n : ℕ => (Nat.factorial n : ℂ)⁻¹ • c ^ n) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) c
  calc
    evolution C H t ψ = (NormedSpace.exp (t • generator C H)) ψ := rfl
    _ = (∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • (t • generator C H) ^ n) ψ := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    _ = ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹ • (t • generator C H) ^ n) ψ := by
      exact (ContinuousLinearMap.apply ℂ E ψ).map_tsum hsumop
    _ = ∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • ((t • generator C H) ^ n) ψ := by
      simp only [smul_apply]
    _ = ∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • (c ^ n • ψ) := by
      simp only [hpow]
    _ = (∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • c ^ n) • ψ := by
      simp_rw [← smul_assoc]
      rw [hsum.tsum_smul_const ψ]
    _ = NormedSpace.exp c • ψ := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]

/-! ## General Hermitian time-dependent Hamiltonians -/

section RealInner

local instance instRealInnerProduct : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

/-- For a Hermitian time-dependent Hamiltonian, every differentiable solution of
the Schrödinger equation has vanishing derivative of the squared norm. -/
theorem norm_sq_hasDerivAt_zero_of_tdse
    (C : ChemLean.Kernel.PhysicalConstants) (H : ℝ → E →L[ℂ] E)
    (hH : ∀ t : ℝ, IsSelfAdjoint (H t)) (Ψ : ℝ → E) (hΨ : SolvesTDSE C H Ψ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ‖Ψ s‖ ^ 2) 0 t := by
  have hderiv := (hΨ t).norm_sq
  have hzero : (2 : ℝ) * ⟪Ψ t, (-(Complex.I : ℂ) / (reducedPlanck C : ℂ)) •
      H t (Ψ t)⟫_ℝ = 0 := by
    rw [real_inner_eq_re_inner (𝕜 := ℂ), inner_smul_right]
    have hz : IsSelfAdjoint (⟪Ψ t, H t (Ψ t)⟫_ℂ) := by
      change (starRingEnd ℂ) ⟪Ψ t, H t (Ψ t)⟫_ℂ = ⟪Ψ t, H t (Ψ t)⟫_ℂ
      rw [inner_conj_symm (H t (Ψ t)) (Ψ t)]
      exact (hH t).isSymmetric (Ψ t) (Ψ t)
    have hc : ((-(Complex.I : ℂ) / (reducedPlanck C : ℂ))).re = 0 := by
      simp
    have hzr : (⟪Ψ t, H t (Ψ t)⟫_ℂ).im = 0 :=
      (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr hz
    simp [RCLike.mul_re, hc, hzr]
  simpa [hzero] using hderiv

/-- Norm preservation for Hermitian time-dependent Hamiltonians: the squared norm
is constant along every solution. -/
theorem norm_sq_eq_of_tdse
    (C : ChemLean.Kernel.PhysicalConstants) (H : ℝ → E →L[ℂ] E)
    (hH : ∀ t : ℝ, IsSelfAdjoint (H t)) (Ψ : ℝ → E) (hΨ : SolvesTDSE C H Ψ) (t : ℝ) :
    ‖Ψ t‖ ^ 2 = ‖Ψ 0‖ ^ 2 := by
  have hdiff : Differentiable ℝ (fun s : ℝ => ‖Ψ s‖ ^ 2) :=
    fun s => (norm_sq_hasDerivAt_zero_of_tdse C H hH Ψ hΨ s).differentiableAt
  have hderiv : ∀ s : ℝ, deriv (fun s : ℝ => ‖Ψ s‖ ^ 2) s = 0 :=
    fun s => (norm_sq_hasDerivAt_zero_of_tdse C H hH Ψ hΨ s).deriv
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

/-- Normalization is preserved for Hermitian time-dependent Hamiltonians. -/
theorem norm_eq_of_tdse
    (C : ChemLean.Kernel.PhysicalConstants) (H : ℝ → E →L[ℂ] E)
    (hH : ∀ t : ℝ, IsSelfAdjoint (H t)) (Ψ : ℝ → E) (hΨ : SolvesTDSE C H Ψ) (t : ℝ) :
    ‖Ψ t‖ = ‖Ψ 0‖ := by
  have hsq := norm_sq_eq_of_tdse C H hH Ψ hΨ t
  nlinarith [hsq, norm_nonneg (Ψ t), norm_nonneg (Ψ 0)]

end RealInner

end TDSE
