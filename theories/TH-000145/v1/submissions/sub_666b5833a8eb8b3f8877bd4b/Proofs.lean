/-
  Patterson autocorrelation and phase-information loss.
  Proofs file: all theorems, including the continuous autocorrelation lemmas and
  the discrete Fourier-coefficient identity `F[P](G) = |F(G)|²`.
-/
import Definitions
import Statements

set_option linter.unusedSectionVars false

attribute [local instance] Classical.propDecidable

namespace Patterson

open MeasureTheory Complex
open scoped BigOperators

/-! ## Continuous electron density -/

section Continuous

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableAdd E]

/-- Inversion symmetry of the Patterson function: `P(-u) = P(u)`.
This is the substitution `r ↦ r - u` in the defining integral. -/
theorem patterson_neg (μ : Measure E) [μ.IsAddRightInvariant] (ρ : E → ℝ) (u : E) :
    patterson μ ρ (-u) = patterson μ ρ u := by
  have h := integral_sub_right_eq_self (fun r : E => ρ (r + u) * ρ r) u (μ := μ)
  have h1 : patterson μ ρ (-u) = ∫ r, ρ (r - u + u) * ρ (r - u) ∂μ := by
    simp [patterson, sub_eq_add_neg]
  rw [h1, h]
  simp [patterson, mul_comm]

/-- Invariance of the Patterson function under translations of the density:
`P_{τ_t ρ}(u) = P_ρ(u)`.  The Patterson map depends only on interatomic vectors,
not on the origin of the density. -/
theorem patterson_translate (μ : Measure E) [μ.IsAddRightInvariant]
    (ρ : E → ℝ) (t u : E) :
    patterson μ (translateDensity ρ t) u = patterson μ ρ u := by
  have h := integral_sub_right_eq_self (fun r : E => ρ r * ρ (r + u)) t (μ := μ)
  have h1 : patterson μ (translateDensity ρ t) u
      = ∫ r, (fun s : E => ρ s * ρ (s + u)) (r - t) ∂μ := by
    simp only [patterson, translateDensity]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [sub_eq_add_neg, add_assoc, add_comm]
  rw [h1, h]
  simp [patterson]

/-- The zero-vector value of the Patterson function is the integrated squared
density, `P(0) = ∫ ρ(r)² dr`: at the origin all pairs are self-pairs. -/
theorem patterson_zero_eq (μ : Measure E) [μ.IsAddRightInvariant] (ρ : E → ℝ) :
    patterson μ ρ 0 = ∫ r, ρ r * ρ r ∂μ := by
  simp [patterson]

/-- The zero-vector Patterson peak is non-negative; it collects the (non-negative)
self-pair contributions `ρ(r)²`. -/
theorem patterson_zero_nonneg (μ : Measure E) [μ.IsAddRightInvariant] (ρ : E → ℝ) :
    0 ≤ patterson μ ρ 0 := by
  rw [patterson]
  refine integral_nonneg fun r => ?_
  simp only [add_zero]
  exact mul_self_nonneg (ρ r)

/-- The Patterson function at fixed `u` is a translation-invariant observable in
the sense of the shared kernel interface `ChemLean.Kernel.IsInvariantObservable`. -/
theorem patterson_isInvariantObservable (μ : Measure E) [μ.IsAddRightInvariant] (u : E) :
    ChemLean.Kernel.IsInvariantObservable (G := Multiplicative E) (X := E → ℝ)
      (fun ρ => patterson μ ρ u) := by
  intro g ρ
  exact patterson_translate μ ρ (Multiplicative.toAdd g) u

end Continuous

/-- Specialisation to Lebesgue measure on `ℝ³` (the setting of the theory card),
realised as the product measure on `Fin 3 → ℝ`. -/
theorem patterson_neg_euclidean3 (ρ : (Fin 3 → ℝ) → ℝ) (u : Fin 3 → ℝ) :
    patterson (volume : Measure (Fin 3 → ℝ)) ρ (-u)
      = patterson (volume : Measure (Fin 3 → ℝ)) ρ u :=
  patterson_neg volume ρ u

/-! ## Finite point-atom model -/

namespace AtomicModel

variable {ι : Type*} [Fintype ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inversion symmetry of the discrete Patterson map: `P(-u) = P(u)`.
Reversing every interatomic vector `r_j - r_i` into `r_i - r_j` swaps the pair
`(i, j)` with `(j, i)`, and the weights are symmetric. -/
theorem pattersonMap_neg (M : AtomicModel ι E) (u : E) :
    M.pattersonMap (-u) = M.pattersonMap u := by
  classical
  simp only [pattersonMap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : M.pos i - M.pos j = -u
  · have h' : M.pos j - M.pos i = u := by
      rw [← neg_sub (M.pos i) (M.pos j), h]
      simp
    simp [h, h', mul_comm]
  · have h' : M.pos j - M.pos i ≠ u := by
      intro hc
      apply h
      rw [← neg_sub (M.pos j) (M.pos i), hc]
    simp [h, h']

/-- The zero vector of the Patterson map contains all self-pairs: for non-negative
weights, `Σ_i w_i² ≤ P(0)`. -/
theorem self_pair_le_pattersonMap_zero (M : AtomicModel ι E) (hw : ∀ i, 0 ≤ M.weight i) :
    ∑ i, M.weight i ^ 2 ≤ M.pattersonMap 0 := by
  classical
  simp only [pattersonMap]
  refine Finset.sum_le_sum fun i _ => ?_
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι),
      0 ≤ (if M.pos j - M.pos i = 0 then M.weight i * M.weight j else 0) := by
    intro j _
    split_ifs with h
    · exact mul_nonneg (hw i) (hw j)
    · exact le_refl 0
  have h := Finset.single_le_sum (s := (Finset.univ : Finset ι)) hnonneg (Finset.mem_univ i)
  simpa [sub_self, sq] using h

/-- A rigid translation of a point-atom model leaves its Patterson map unchanged. -/
theorem pattersonMap_shift (M : AtomicModel ι E) (t u : E) :
    (M.shift t).pattersonMap u = M.pattersonMap u := by
  classical
  simp only [pattersonMap, shift]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : M.pos j + t - (M.pos i + t) = M.pos j - M.pos i := by abel
  simp only [h]

/-- A rigid translation multiplies the structure factor by a unit-modulus phase;
the phase of `F` is not translation invariant. -/
theorem structureFactor_shift (M : AtomicModel ι E) (t G : E) :
    (M.shift t).structureFactor G
      = cexp (I * (inner ℝ G t : ℂ)) * M.structureFactor G := by
  simp only [structureFactor, shift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_add_right]
  push_cast
  rw [mul_add, Complex.exp_add]
  ring

/-- Translation leaves the measurable intensity `‖F‖` unchanged. -/
theorem norm_structureFactor_shift (M : AtomicModel ι E) (t G : E) :
    ‖(M.shift t).structureFactor G‖ = ‖M.structureFactor G‖ := by
  rw [structureFactor_shift, norm_mul]
  have h1 : ‖cexp (I * (inner ℝ G t : ℂ))‖ = 1 := by
    rw [mul_comm I]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h1, one_mul]

/-- Translation leaves the Fourier coefficients of the Patterson map unchanged. -/
theorem pattersonFourier_shift (M : AtomicModel ι E) (t G : E) :
    (M.shift t).pattersonFourier G = M.pattersonFourier G := by
  classical
  have hfun : (fun p : ι × ι => (M.shift t).pos p.2 - (M.shift t).pos p.1)
      = (fun p : ι × ι => M.pos p.2 - M.pos p.1) := by
    funext p
    simp only [shift]
    abel
  rw [pattersonFourier, pattersonFourier, hfun]
  simp only [pattersonMap_shift]

/-- The Fourier coefficient of the Patterson map, written as a sum over ordered
pairs of atoms.  Each ordered pair `(i, j)` contributes at the difference vector
`pos j - pos i`. -/
theorem pattersonFourier_eq_pairSum (M : AtomicModel ι E) (G : E) :
    M.pattersonFourier G = M.pattersonPairSum G := by
  classical
  rw [pattersonFourier, pattersonPairSum]
  have hterm : ∀ u ∈ (Finset.univ.image (fun p : ι × ι => M.pos p.2 - M.pos p.1)),
      (M.pattersonMap u : ℂ) * cexp (I * (inner ℝ G u : ℂ))
      = ∑ p : ι × ι, (if M.pos p.2 - M.pos p.1 = u then
          ((M.weight p.1 * M.weight p.2 : ℝ) : ℂ) *
            cexp (I * (inner ℝ G u : ℂ)) else 0) := by
    intro u _
    rw [pattersonMap]
    push_cast
    simp only [Finset.sum_mul]
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : M.pos y - M.pos x = u
    · simp [h, Complex.ofReal_mul, mul_assoc]
    · simp [h]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (M.pos p.2 - M.pos p.1)]
  · simp
  · intro u _ hne
    have h : ¬ (M.pos p.2 - M.pos p.1 = u) := fun hc => hne hc.symm
    simp [h]
  · intro hmem
    exact absurd (Finset.mem_image_of_mem (fun p : ι × ι => M.pos p.2 - M.pos p.1)
      (Finset.mem_univ p)) hmem

/-- Individual-pair form of the convolution theorem: the pair contribution at
`pos j - pos j'` is the product of the two atomic phase factors. -/
theorem pair_term_eq (M : AtomicModel ι E) (G : E) (j k : ι) :
    ((M.weight j : ℂ) * cexp (I * (inner ℝ G (M.pos j) : ℂ))) *
      (starRingEnd ℂ) ((M.weight k : ℂ) * cexp (I * (inner ℝ G (M.pos k) : ℂ)))
    = ((M.weight j * M.weight k : ℝ) : ℂ) *
        cexp (I * (inner ℝ G (M.pos j - M.pos k) : ℂ)) := by
  rw [map_mul, Complex.conj_ofReal]
  have hc : (starRingEnd ℂ) (cexp (I * (inner ℝ G (M.pos k) : ℂ)))
      = cexp (-(I * (inner ℝ G (M.pos k) : ℂ))) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I]
  rw [hc]
  rw [Complex.ofReal_mul]
  have hexp : cexp (I * (inner ℝ G (M.pos j) : ℂ)) *
        cexp (-(I * (inner ℝ G (M.pos k) : ℂ)))
      = cexp (I * (inner ℝ G (M.pos j - M.pos k) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    rw [inner_sub_right]
    push_cast
    ring
  calc ((M.weight j : ℂ) * cexp (I * (inner ℝ G (M.pos j) : ℂ))) *
        ((M.weight k : ℂ) * cexp (-(I * (inner ℝ G (M.pos k) : ℂ))))
      = ((M.weight j : ℂ) * (M.weight k : ℂ)) *
        (cexp (I * (inner ℝ G (M.pos j) : ℂ)) *
          cexp (-(I * (inner ℝ G (M.pos k) : ℂ)))) := by ring
    _ = ((M.weight j : ℂ) * (M.weight k : ℂ)) *
        cexp (I * (inner ℝ G (M.pos j - M.pos k) : ℂ)) := by rw [hexp]

/-- The pair sum is the squared modulus of the structure factor:
`Σ_{i,j} w_i w_j exp(i ⟨G, r_j - r_i⟩) = F(G) · conj F(G) = |F(G)|²`. -/
theorem pattersonPairSum_eq_structureFactor_mul_conj (M : AtomicModel ι E) (G : E) :
    M.pattersonPairSum G = M.structureFactor G * (starRingEnd ℂ) (M.structureFactor G) := by
  classical
  have hF : M.structureFactor G * (starRingEnd ℂ) (M.structureFactor G)
      = ∑ j, ∑ k, ((M.weight j * M.weight k : ℝ) : ℂ) *
          cexp (I * (inner ℝ G (M.pos j - M.pos k) : ℂ)) := by
    simp only [structureFactor]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => pair_term_eq M G j k
  rw [hF, pattersonPairSum, ← Finset.univ_product_univ, Finset.sum_product,
    Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
    rw [mul_comm (M.weight k) (M.weight j)]

/-- **Main theorem.**  The Fourier coefficients of the Patterson map are exactly
the squared structure-factor amplitudes: only `|F(G)|²` enters, so the phase of
`F(G)` is absent from the Patterson data. -/
theorem pattersonFourier_eq_absSq (M : AtomicModel ι E) (G : E) :
    M.pattersonFourier G = M.structureFactor G * (starRingEnd ℂ) (M.structureFactor G) :=
  (pattersonFourier_eq_pairSum M G).trans (pattersonPairSum_eq_structureFactor_mul_conj M G)

/-- The Patterson map of a single unit atom is a single peak at the zero vector. -/
theorem pointMass_pattersonMap (p : E) (u : E) :
    (pointMass p).pattersonMap u = if u = 0 then 1 else 0 := by
  classical
  simp only [pattersonMap, pointMass]
  simp [sub_self, eq_comm]

/-- **Phase-information loss.**  For any non-zero translation `t` there are two
distinct point-atom models with the same Patterson map; in particular the
Patterson map never determines the origin of the structure. -/
theorem exists_distinct_models_same_patterson (t : E) (ht : t ≠ 0) :
    ∃ M₁ M₂ : AtomicModel Unit E, M₁ ≠ M₂ ∧ ∀ u, M₁.pattersonMap u = M₂.pattersonMap u := by
  classical
  refine ⟨pointMass 0, pointMass (0 + t), ?_, ?_⟩
  · intro h
    have hpos : (0 : E) = 0 + t := by
      simpa [pointMass] using congrFun (congrArg AtomicModel.pos h) ()
    have h0 : (0 : E) + 0 = 0 + t := by rw [add_zero]; exact hpos
    exact ht (add_left_cancel h0).symm
  · intro u
    rw [pointMass_pattersonMap, pointMass_pattersonMap]

/-- Non-triviality check: the unit atom at the origin produces Patterson weight
`1` at the zero vector. -/
theorem pointMass_pattersonMap_zero : (pointMass (0 : E)).pattersonMap 0 = 1 := by
  rw [pointMass_pattersonMap]
  simp

/-- Non-triviality check: the unit atom at the origin has structure factor `1`. -/
theorem pointMass_structureFactor_zero : (pointMass (0 : E)).structureFactor 0 = 1 := by
  simp [structureFactor, pointMass]

/-- Non-triviality check: the Patterson Fourier coefficient of the unit atom at the
origin is `1 = |F(0)|²`, so the main identity is not vacuous. -/
theorem pointMass_pattersonFourier_zero : (pointMass (0 : E)).pattersonFourier 0 = 1 := by
  classical
  rw [pattersonFourier_eq_absSq, pointMass_structureFactor_zero]
  simp

end AtomicModel

/-! ## Realisation of the stated specifications -/

/-- The continuous inversion-symmetry statement is realised. -/
theorem patterson_neg_realizes : patterson_neg_statement := by
  intro E _ _ _ μ _ ρ u
  exact patterson_neg μ ρ u

/-- The continuous translation-invariance statement is realised. -/
theorem patterson_translate_realizes : patterson_translate_statement := by
  intro E _ _ _ μ _ ρ t u
  exact patterson_translate μ ρ t u

/-- The discrete inversion-symmetry statement is realised. -/
theorem pattersonMap_neg_realizes : pattersonMap_neg_statement := by
  intro E _ _ ι _ M u
  exact AtomicModel.pattersonMap_neg M u

/-- The Fourier-coefficient statement is realised. -/
theorem pattersonFourier_absSq_realizes : pattersonFourier_absSq_statement := by
  intro E _ _ ι _ M G
  exact AtomicModel.pattersonFourier_eq_absSq M G

/-- The non-injectivity statement is realised. -/
theorem patterson_noninjective_realizes : patterson_noninjective_statement := by
  intro E _ _ t ht
  exact AtomicModel.exists_distinct_models_same_patterson t ht

/-- The phase-loss statement is realised. -/
theorem phase_loss_realizes : phase_loss_statement := by
  intro E _ _ ι _ M t G
  exact ⟨fun u => AtomicModel.pattersonMap_shift M t u,
    AtomicModel.structureFactor_shift M t G,
    AtomicModel.norm_structureFactor_shift M t G⟩

end Patterson
