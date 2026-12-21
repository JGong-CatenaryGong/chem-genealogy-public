import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Second-order reduced density matrix (2-RDM): statements and proofs
(TH-000257, RDM2)

This file proves the real-space normalization of the diagonal 2-RDM (the pair
density), its positivity and antisymmetry consequences, the contraction to the
first-order reduced density matrix, and the finite-basis contraction theorem
for a not necessarily orthonormal one-particle basis.  The central result is
`RDM2.pairDensity_trace`:

`∫∫ γ₂(r₁,r₂) dr₁dr₂ = N(N-1)` whenever `Ψ` is normalized,

which is the trace normalization stated in the theory card.  The proof is the
Fubini theorem applied to the L²-normalized wavefunction.  The finite-basis
part is the dual-basis expansion

`G = ∑_{i,j} ⟨p_i, G p_j⟩ |q_i⟩⟨q_j|`,

where `p` is the product basis `χ_μ ⊗ χ_ν` and `q` is the dual product basis,
which is exactly the contraction formula of the theory card.

中文摘要：本文件证明 2-RDM 对角元（电子对密度）的迹归一化
`∫∫ γ₂ = N(N-1)`、非负性、反对称波函数给出的 Pauli 空穴与交换对称性、
一阶约化密度矩阵的收缩及其迹 `N`，以及非正交基下的有限基 2-RDM 收缩公式。
主定理 `RDM2.pairDensity_trace` 由 Fubini 定理得到。
-/

namespace RDM2

open MeasureTheory
open scoped InnerProductSpace ComplexOrder ComplexConjugate TensorProduct
open Complex Module

noncomputable section

/-! ## Real-space pair density and its normalization -/

/-- The pair density is nonnegative. -/
theorem pairDensity_nonneg
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ) (Ψ : (X × X) × Y → ℂ) (a : X × X) :
    0 ≤ pairDensity ν N Ψ a := by
  unfold pairDensity
  refine mul_nonneg ?_ ?_
  · exact Nat.cast_nonneg _
  · exact integral_nonneg (fun y => Complex.normSq_nonneg _)

/-- The diagonal of the 2-RDM is the pair density: the integral of
`Ψ*(a,y) Ψ(a,y) = |Ψ(a,y)|²` over the remaining coordinates. -/
theorem twoRDM_diag_eq_pairDensity
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ) (Ψ : (X × X) × Y → ℂ) (a : X × X) :
    twoRDM ν N Ψ a a = (pairDensity ν N Ψ a : ℂ) := by
  unfold twoRDM pairDensity
  have hpoint : ∀ y : Y, star (Ψ (a, y)) * Ψ (a, y) =
      (Complex.normSq (Ψ (a, y)) : ℂ) := by
    intro y
    rw [Complex.star_def]
    exact (Complex.normSq_eq_conj_mul_self (z := Ψ (a, y))).symm
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  have h2 : (∫ y : Y, (Complex.normSq (Ψ (a, y)) : ℂ) ∂ν)
      = ((∫ y : Y, Complex.normSq (Ψ (a, y)) ∂ν : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [h2]
  norm_num

/-- **Trace normalization of the pair density.**
If `Ψ` is L²-normalized on the product configuration space, then
`∫∫ γ₂(r₁,r₂) dr₁dr₂ = N(N-1)`.  This is the central real-space statement of
the theory card. -/
theorem pairDensity_trace
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {N : ℕ} (_hN : 2 ≤ N) (Ψ : (X × X) × Y → ℂ)
    (hint : Integrable (fun p : (X × X) × Y => Complex.normSq (Ψ p))
      ((μ.prod μ).prod ν))
    (hnorm : ∫ p : (X × X) × Y, Complex.normSq (Ψ p) ∂((μ.prod μ).prod ν) = 1) :
    ∫ a : X × X, pairDensity ν N Ψ a ∂(μ.prod μ) = ((N * (N - 1) : ℕ) : ℝ) := by
  have h1 : (∫ a : X × X, pairDensity ν N Ψ a ∂(μ.prod μ))
      = ((N * (N - 1) : ℕ) : ℝ) *
          ∫ a : X × X, ∫ y : Y, Complex.normSq (Ψ (a, y)) ∂ν ∂(μ.prod μ) := by
    simp [pairDensity, integral_const_mul]
  rw [h1]
  have hfub : (∫ a : X × X, ∫ y : Y, Complex.normSq (Ψ (a, y)) ∂ν ∂(μ.prod μ))
      = ∫ p : (X × X) × Y, Complex.normSq (Ψ p) ∂((μ.prod μ).prod ν) :=
    (MeasureTheory.integral_prod (fun p : (X × X) × Y => Complex.normSq (Ψ p)) hint).symm
  rw [hfub, hnorm]
  ring

/-- The same trace identity stated with the bundled normalization predicate
`IsNormalized`. -/
theorem pairDensity_trace_of_isNormalized
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {N : ℕ} (hN : 2 ≤ N) (Ψ : (X × X) × Y → ℂ)
    (h : IsNormalized μ ν Ψ) :
    ∫ a : X × X, pairDensity ν N Ψ a ∂(μ.prod μ) = ((N * (N - 1) : ℕ) : ℝ) :=
  pairDensity_trace hN Ψ h.1 h.2

/-- The pair density is integrable on the two-coordinate space as soon as the
wavefunction is L²-integrable on the full configuration space. -/
theorem integrable_pairDensity_of_normalized
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (N : ℕ) (Ψ : (X × X) × Y → ℂ)
    (hint : Integrable (fun p : (X × X) × Y => Complex.normSq (Ψ p))
      ((μ.prod μ).prod ν)) :
    Integrable (pairDensity ν N Ψ) (μ.prod μ) := by
  have h1 : Integrable (fun a : X × X => ∫ y : Y, Complex.normSq (Ψ (a, y)) ∂ν)
      (μ.prod μ) :=
    hint.integral_prod_left
  exact h1.const_mul ((N * (N - 1) : ℕ) : ℝ)

/-! ## Reduction to the first-order reduced density matrix -/

/-- The diagonal of the 1-RDM as the integral of the pair density over the
second electron coordinate. -/
theorem oneRDM_diag_eq
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (N : ℕ) (Ψ : (X × X) × Y → ℂ) (r : X) :
    oneRDM μ ν N Ψ r r =
      (((N - 1 : ℕ)) : ℂ)⁻¹ * ((∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ : ℝ) : ℂ) := by
  unfold oneRDM
  congr 1
  have h : (∫ r2 : X, twoRDM ν N Ψ (r, r2) (r, r2) ∂μ)
      = ((∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ : ℝ) : ℂ) := by
    simp_rw [twoRDM_diag_eq_pairDensity]
    exact integral_ofReal
  rw [h]

/-- The trace of the 1-RDM is the electron number `N`, a consequence of the
pair-density trace identity and the contraction formula of the theory card. -/
theorem oneRDM_trace
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {N : ℕ} (hN : 2 ≤ N) (Ψ : (X × X) × Y → ℂ)
    (hint : Integrable (fun p : (X × X) × Y => Complex.normSq (Ψ p))
      ((μ.prod μ).prod ν))
    (hnorm : ∫ p : (X × X) × Y, Complex.normSq (Ψ p) ∂((μ.prod μ).prod ν) = 1) :
    ∫ r : X, oneRDM μ ν N Ψ r r ∂μ = (N : ℂ) := by
  have hdiag : ∀ r : X, oneRDM μ ν N Ψ r r =
      (((N - 1 : ℕ)) : ℂ)⁻¹ * ((∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ : ℝ) : ℂ) :=
    fun r => oneRDM_diag_eq N Ψ r
  simp_rw [hdiag]
  rw [integral_const_mul]
  have hreal : (∫ r : X, ((∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ : ℝ) : ℂ) ∂μ)
      = ((∫ r : X, ∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ ∂μ : ℝ) : ℂ) := by
    exact integral_ofReal
  rw [hreal]
  have hpint : Integrable (pairDensity ν N Ψ) (μ.prod μ) :=
    integrable_pairDensity_of_normalized N Ψ hint
  have hfub : (∫ r : X, ∫ r2 : X, pairDensity ν N Ψ (r, r2) ∂μ ∂μ)
      = ∫ a : X × X, pairDensity ν N Ψ a ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod (pairDensity ν N Ψ) hpint).symm
  rw [hfub, pairDensity_trace hN Ψ hint hnorm]
  have hN1 : 1 < N := lt_of_lt_of_le (by norm_num) hN
  have hNm1 : (N - 1 : ℕ) ≠ 0 := (Nat.sub_pos_of_lt hN1).ne'
  have hcast : (((N - 1 : ℕ)) : ℂ) ≠ 0 := by exact_mod_cast hNm1
  have hcoef : (((N - 1 : ℕ)) : ℂ)⁻¹ * ((((N * (N - 1) : ℕ) : ℝ) : ℂ)) = (N : ℂ) := by
    norm_num
    rw [mul_comm (N : ℂ) (((N - 1 : ℕ)) : ℂ)]
    rw [← mul_assoc, inv_mul_cancel₀ hcast, one_mul]
  exact hcoef

/-! ## Consequences of antisymmetry -/

/-- **Pauli hole.**  If `Ψ` is antisymmetric under the exchange of the two
distinguished coordinates, the pair density vanishes at electron coalescence:
`γ₂(r,r) = 0`. -/
theorem pairDensity_diag_eq_zero_of_antisymm
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ) (Ψ : (X × X) × Y → ℂ)
    (hanti : PairExchangeAntisymmetric Ψ) (x : X) :
    pairDensity ν N Ψ (x, x) = 0 := by
  have hzero : ∀ y : Y, Ψ ((x, x), y) = 0 := by
    intro y
    have h := hanti x x y
    have h' : Ψ ((x, x), y) = - Ψ ((x, x), y) := by simpa using h
    exact (CharZero.eq_neg_self_iff).mp h'
  unfold pairDensity
  have : (fun y : Y => Complex.normSq (Ψ ((x, x), y))) = fun _ => 0 := by
    funext y
    simp [hzero y]
  rw [this]
  simp

/-- Antisymmetry under the exchange of the two distinguished coordinates makes
the 2-RDM invariant under the simultaneous swap of both bra and ket pairs. -/
theorem twoRDM_swap_of_antisymm
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ) (Ψ : (X × X) × Y → ℂ)
    (hanti : PairExchangeAntisymmetric Ψ) (x x' y y' : X) :
    twoRDM ν N Ψ (y, x) (y', x') = twoRDM ν N Ψ (x, y) (x', y') := by
  unfold twoRDM
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro r
  dsimp only
  rw [hanti x' y' r, hanti x y r]
  simp

/-- Hermiticity of the 2-RDM kernel:
`γ₂(a',a) = γ₂(a,a')*`. -/
theorem twoRDM_hermitian
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) (N : ℕ) (Ψ : (X × X) × Y → ℂ) (a a' : X × X) :
    star (twoRDM ν N Ψ a' a) = twoRDM ν N Ψ a a' := by
  have hstar : star (∫ y : Y, star (Ψ (a, y)) * Ψ (a', y) ∂ν)
      = ∫ y : Y, star (Ψ (a', y)) * Ψ (a, y) ∂ν := by
    rw [Complex.star_def]
    rw [← integral_conj]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro y
    simp [mul_comm]
  unfold twoRDM
  rw [star_mul, star_natCast, mul_comm]
  exact congrArg (fun z => ((N * (N - 1) : ℕ) : ℂ) * z) hstar

/-! ## Finite-basis contraction -/

theorem rankOne_apply
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (v w x : W) : rankOne v w x = ⟪w, x⟫_ℂ • v := rfl

/-- **General dual-basis expansion.**  If `p` is a finite basis of a complex
inner-product space `W` and `q` is a biorthogonal family
(`⟪q i, p j⟫ = δ i j`), then every linear operator is the sum of its matrix
elements in the `p`-basis times the rank-one operators formed from the dual
family `q`.  This is the basis-contraction identity of the theory card. -/
theorem basis_expansion_of_dual
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : Basis ι ℂ W) (q : ι → W)
    (hbiorth : ∀ i j, ⟪q i, p j⟫_ℂ = if i = j then 1 else 0)
    (G : W →ₗ[ℂ] W) :
    G = ∑ i, ∑ j, ⟪p i, G (p j)⟫_ℂ • rankOne (q i) (q j) := by
  ext x
  have hrepr : ∀ j, p.repr x j = ⟪q j, x⟫_ℂ := by
    intro j
    conv_rhs => rw [← p.sum_repr x]
    simp only [inner_sum, inner_smul_right]
    simp [hbiorth j]
  have hp : x = ∑ j, ⟪q j, x⟫_ℂ • p j := by
    calc x = ∑ j, p.repr x j • p j := (p.sum_repr x).symm
      _ = ∑ j, ⟪q j, x⟫_ℂ • p j := by simp [hrepr]
  have hq : ∀ y : W, y = ∑ i, ⟪p i, y⟫_ℂ • q i := by
    intro y
    apply InnerProductSpace.ext_inner_left_basis p
    intro k
    rw [inner_sum]
    simp only [inner_smul_right]
    have hinner : ∀ i, ⟪p k, q i⟫_ℂ = if i = k then 1 else 0 := by
      intro i
      rw [← inner_conj_symm, hbiorth i k]
      by_cases h : i = k <;> simp [h]
    simp_rw [hinner]
    symm
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ k) h
  calc
    G x = G (∑ j, ⟪q j, x⟫_ℂ • p j) := by
      exact congrArg G hp
    _ = ∑ j, ⟪q j, x⟫_ℂ • G (p j) := by simp only [map_sum, map_smul]
    _ = ∑ j, ⟪q j, x⟫_ℂ • ∑ i, ⟪p i, G (p j)⟫_ℂ • q i := by
          apply Finset.sum_congr rfl
          intro j _
          exact congrArg (fun z => ⟪q j, x⟫_ℂ • z) (hq (G (p j)))
    _ = ∑ j, ∑ i, (⟪q j, x⟫_ℂ * ⟪p i, G (p j)⟫_ℂ) • q i := by
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_smul]
    _ = ∑ i, ∑ j, (⟪q j, x⟫_ℂ * ⟪p i, G (p j)⟫_ℂ) • q i := by
          rw [Finset.sum_comm]
    _ = ∑ i, ∑ j, (⟪p i, G (p j)⟫_ℂ * ⟪q j, x⟫_ℂ) • q i := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_comm]
    _ = (∑ i, ∑ j, ⟪p i, G (p j)⟫_ℂ • rankOne (q i) (q j)) x := by
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, rankOne_apply]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          rw [← smul_smul]

/-- The Gram matrix of a basis is Hermitian. -/
theorem overlap_isHermitian
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) :
    (overlap n χ).IsHermitian := by
  unfold overlap
  exact Matrix.isHermitian_gram (𝕜 := ℂ) (χ : Fin n → OneParticleSpace n)

/-- The Gram matrix of a basis is positive definite. -/
theorem overlap_posDef
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) :
    (overlap n χ).PosDef := by
  unfold overlap
  exact Matrix.posDef_gram_of_linearIndependent χ.linearIndependent

/-- The overlap matrix of a basis is invertible. -/
theorem overlap_isUnit
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) :
    IsUnit (overlap n χ) :=
  (overlap_posDef n χ).isUnit

/-- Entrywise identity behind the dual-basis construction:
`∑_k conj((S⁻¹)_{k i}) S_{k j} = δ_{i j}`. -/
theorem sum_inv_entry
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) (i j : Fin n) :
    (∑ k, star (overlapInv n χ k i) * (overlap n χ) k j) = if i = j then 1 else 0 := by
  have hSinv : (overlapInv n χ).IsHermitian := by
    unfold overlapInv
    rw [Matrix.IsHermitian, Matrix.conjTranspose_nonsing_inv]
    rw [overlap_isHermitian n χ]
  have hdet : IsUnit (overlap n χ).det :=
    (Matrix.isUnit_iff_isUnit_det (overlap n χ)).mp (overlap_isUnit n χ)
  calc
    (∑ k, star (overlapInv n χ k i) * (overlap n χ) k j)
        = ∑ k, overlapInv n χ i k * (overlap n χ) k j := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hSinv.apply i k]
    _ = if i = j then 1 else 0 := by
          have hmul : (overlapInv n χ) * (overlap n χ) = 1 := by
            unfold overlapInv
            exact Matrix.nonsing_inv_mul _ hdet
          have h := congrFun (congrFun hmul i) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using h

/-- The vectors `χ̃^μ` are biorthogonal to the original basis:
`⟨χ̃^μ, χ_ν⟩ = δ^μ_ν`. -/
theorem dualBasisVec_biorth
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) (i j : Fin n) :
    ⟪dualBasisVec n χ i, χ j⟫_ℂ = if i = j then 1 else 0 := by
  unfold dualBasisVec
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [LinearMap.coe_toContinuousLinearMap']
  rw [Basis.dualBasis_apply_self]
  by_cases h : i = j <;> simp [h, eq_comm]

/-- The dual basis obtained from the algebraic dual basis is exactly the
`S⁻¹`-combination `χ̃^μ = ∑_ν (S⁻¹)_{ν μ} χ_ν`. -/
theorem dualBasisVec_eq_sInv_sum
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n)) (i : Fin n) :
    dualBasisVec n χ i = ∑ j, overlapInv n χ j i • χ j := by
  apply InnerProductSpace.ext_inner_right_basis χ
  intro k
  rw [dualBasisVec_biorth]
  rw [sum_inner]
  simp only [inner_smul_left]
  have hgram : ∀ j : Fin n, ⟪χ j, χ k⟫_ℂ = (overlap n χ) j k := by
    intro j
    unfold overlap
    rw [Matrix.gram_apply]
  simp_rw [hgram]
  exact (sum_inv_entry n χ i k).symm

/-- The dual product basis is biorthogonal to the product basis:
`⟨χ̃^μ ⊗ χ̃^ν, χ_λ ⊗ χ_κ⟩ = δ^μ_λ δ^ν_κ`. -/
theorem dualProductBasisVec_biorth
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n))
    (i j : Fin n × Fin n) :
    ⟪dualProductBasisVec n χ i, twoBasis n χ j⟫_ℂ = if i = j then 1 else 0 := by
  rcases i with ⟨i1, i2⟩
  rcases j with ⟨j1, j2⟩
  simp [dualProductBasisVec, twoBasis, Basis.tensorProduct_apply, dualBasisVec_biorth]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]

/-- **Finite-basis contraction formula for the 2-RDM.**
For an operator `G` on the two-particle space, with `p_{μν} = χ_μ ⊗ χ_ν` and
dual `q_{μν} = χ̃^μ ⊗ χ̃^ν`,

`G = ∑_{μνλκ} ⟨p_{μν}, G p_{λκ}⟩ |q_{μν}⟩⟨q_{λκ}|`.

This is the card's real-space contraction formula written in the finite
product basis. -/
theorem twoRDM_basis_expansion
    (n : ℕ) (χ : Basis (Fin n) ℂ (OneParticleSpace n))
    (G : TwoParticleSpace n →ₗ[ℂ] TwoParticleSpace n) :
    G = ∑ i : Fin n × Fin n, ∑ j : Fin n × Fin n,
      ⟪twoBasis n χ i, G (twoBasis n χ j)⟫_ℂ •
        rankOne (dualProductBasisVec n χ i) (dualProductBasisVec n χ j) :=
  basis_expansion_of_dual (twoBasis n χ) (dualProductBasisVec n χ)
    (dualProductBasisVec_biorth n χ) G

end

end RDM2
