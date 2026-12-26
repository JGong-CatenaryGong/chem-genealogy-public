import Definitions

/-!
# Relation statements — TH-000257 (RDM2) ↔ TH-000259 (PDEN2)

## Candidate space and bridge

The candidate space consists of decoded pairs on the shared model class
`ChemRelation.SharedModel μ n Ψ`: a measurable, normalized, antisymmetric
right-hand `N = n + 2` electron wavefunction on `Fin (n + 2) → X` over a
σ-finite one-particle measure `μ`, read on the left through the dictionary

* `decode n Ψ ((r₁, r₂), z) = Ψ (PDEN2.withPair r₁ r₂ z)`,
* `tailMeasure μ n = Measure.pi (fun _ : Fin n => μ)`,
* left electron number `N := n + 2`.

Under this dictionary both artifacts describe the same 2-RDM kernel and the same
diagonal pair density, and their main normalization theorems give the same value
`N(N - 1)` for the same quantity `∫∫ γ₂`.

## Statements

* `decode_twoRDM` / `decode_pairDensity` — exact object alignment (definitions).
* `decode_twoRDM_diag` — diagonal identification across the two interfaces.
* `decode_pairExchangeAntisymmetric` — right's full transposition antisymmetry
  implies left's pair-exchange fragment on the decoded wavefunction.
* `isNormalized_decode_iff` — the two normalization predicates (left: integrable
  real integral `= 1`; right: extended nonnegative integral `= 1`) agree on the
  decoded measurable wavefunction.
* `trace_from_left` — left's trace theorem `RDM2.pairDensity_trace` yields the
  right-hand main conclusion `PDEN2.pairDensity_integral_eq`.
* `trace_left_of_right` — conversely the right-hand theorem yields the decoded
  left trace identity.
* `decode_pauli_hole`, `decode_twoRDM_hermitian` — left's Pauli-hole and Hermiticity
  theorems transfer to the right-hand pair density / 2-RDM kernel.
* `boundaryPsi`, `antisymmetry_fragment_not_full` — compatibility boundary: the
  converse antisymmetry bridge fails (left's fragment is strictly weaker than
  right's full transposition antisymmetry).
* `constantPsi_boundary` — dropping antisymmetry breaks the Pauli hole while the
  normalization theorem survives; dropping normalization breaks the trace identity.
* `Result` — the assembled main declaration `ChemRelation.Result`.
* `witness_*` — concrete nonempty witnesses on the finite `Fin 4` counting space.
-/

namespace ChemRelation

open MeasureTheory
open scoped ComplexConjugate ENNReal

noncomputable section

/-! ## Object alignment: definitions coincide after decoding -/

/-- **2-RDM kernel alignment.**  On the decoded model class the left and right
2-RDM kernels are pointwise equal:
`γ₂(r₁,r₂,r₁',r₂') = N(N-1) ∫ Ψ*(r₁',r₂',z) Ψ(r₁,r₂,z) dz`. -/
theorem decode_twoRDM {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 r1' r2' : X) :
    RDM2.twoRDM (tailMeasure μ n) (n + 2) (decode n Ψ) (r1, r2) (r1', r2')
      = PDEN2.twoRDM μ n Ψ r1 r2 r1' r2' := by
  simp [RDM2.twoRDM, PDEN2.twoRDM, decode, tailMeasure, PDEN2.withPair,
    PDEN2.orderedPairCount]

/-- **Pair-density alignment.**  On the decoded model class the left pair
density (diagonal of the left 2-RDM) equals the right pair density pointwise:
`γ₂(r₁,r₂) = N(N-1) ∫ |Ψ(r₁,r₂,z)|² dz`. -/
theorem decode_pairDensity {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 : X) :
    RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) (r1, r2)
      = PDEN2.pairDensity μ n Ψ r1 r2 := by
  simp [RDM2.pairDensity, PDEN2.pairDensity, decode, tailMeasure, PDEN2.withPair,
    PDEN2.orderedPairCount, Complex.normSq_eq_norm_sq]

/-- **Diagonal identification across interfaces.**  The common diagonal value of
the aligned 2-RDM kernels is the common pair density. -/
theorem decode_twoRDM_diag {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 : X) :
    RDM2.twoRDM (tailMeasure μ n) (n + 2) (decode n Ψ) (r1, r2) (r1, r2)
      = (PDEN2.pairDensity μ n Ψ r1 r2 : ℂ) := by
  rw [decode_twoRDM, PDEN2.twoRDM_diag_eq_pairDensity]

/-! ## Bridge lemmas between the hypotheses -/

/-- **BR-ANTI-FRAG.**  Right's full transposition antisymmetry
`PDEN2.IsAntisymmetric` implies, on the decoded wavefunction, left's
pair-exchange antisymmetry fragment `RDM2.PairExchangeAntisymmetric`
(transposition of the two distinguished coordinates `0` and `1`). -/
theorem decode_pairExchangeAntisymmetric {X : Type*} (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hAnti : PDEN2.IsAntisymmetric Ψ) :
    RDM2.PairExchangeAntisymmetric (decode n Ψ) := by
  intro x x' y
  have h := hAnti (0 : Fin (n + 2)) 1 (PDEN2.withPair x' x y)
    (Fin.succ_ne_zero (0 : Fin (n + 1))).symm
  have hfun : (fun k : Fin (n + 2) =>
        PDEN2.withPair x' x y (Equiv.swap (0 : Fin (n + 2)) 1 k))
      = PDEN2.withPair x x' y := by
    funext k
    refine Fin.cases ?_ (fun k1 => ?_) k
    · simp [PDEN2.withPair]
    · refine Fin.cases ?_ (fun k2 => ?_) k1
      · simp [PDEN2.withPair]
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero (Fin.succ k2))
          (Fin.succ_succ_ne_one k2)]
        simp [PDEN2.withPair]
  rw [hfun] at h
  have h2 := congrArg Neg.neg h
  simpa [decode] using h2.symm

/-- The norm-squared expression on the decoded product space equals the
right-hand `‖Ψ‖²` composed with the coordinate-splitting equivalence. -/
private lemma normSq_decode_eq {X : Type*} [MeasurableSpace X] (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) :
    (fun p : (X × X) × (Fin n → X) => Complex.normSq (decode n Ψ p))
      = (fun x : Fin (n + 2) → X => ‖Ψ x‖ ^ 2) ∘ PDEN2.pairConfigEquiv X n := by
  funext p
  rcases p with ⟨⟨r1, r2⟩, z⟩
  simp [decode, Complex.normSq_eq_norm_sq, PDEN2.pairConfigEquiv_apply]

/-- **BR-NORM-EQ (forward).**  The right-hand normalization
`∫⁻ |Ψ|² = 1` (with `Ψ` measurable) implies the left-hand normalization
`RDM2.IsNormalized` (`|Ψ|²` integrable with real Bochner integral `= 1`) for the
decoded wavefunction. -/
theorem isNormalized_decode_of_right {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ)
    (hNorm : PDEN2.IsNormalized μ Ψ) :
    RDM2.IsNormalized μ (tailMeasure μ n) (decode n Ψ) := by
  let μN : Measure (Fin (n + 2) → X) := Measure.pi fun _ : Fin (n + 2) => μ
  let F : (Fin (n + 2) → X) → ℝ := fun x => ‖Ψ x‖ ^ 2
  have hFmeas : Measurable F := hMeas.norm.pow_const 2
  have hFnonneg : 0 ≤ᵐ[μN] F := Filter.Eventually.of_forall (fun x => sq_nonneg _)
  have hNorm' : ∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2) ∂μN = 1 := hNorm
  have hFfinite : HasFiniteIntegral F μN := by
    rw [hasFiniteIntegral_iff_ofReal hFnonneg]
    change (∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2) ∂μN) < ∞
    rw [hNorm']
    exact ENNReal.one_lt_top
  have hFInt : Integrable F μN := ⟨hFmeas.aestronglyMeasurable, hFfinite⟩
  have hFint : ∫ x, F x ∂μN = 1 := by
    have hconv : ∫ x, F x ∂μN =
        ENNReal.toReal (∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (F x) ∂μN) :=
      integral_eq_lintegral_of_nonneg_ae hFnonneg hFmeas.aestronglyMeasurable
    rw [hconv]
    change ENNReal.toReal (∫⁻ x : Fin (n + 2) → X, ENNReal.ofReal (‖Ψ x‖ ^ 2) ∂μN) = 1
    rw [hNorm', ENNReal.toReal_one]
  have hmp := PDEN2.pairConfigEquiv_measurePreserving (X := X) μ n
  have hfun := normSq_decode_eq (X := X) n Ψ
  constructor
  · rw [hfun]
    exact hmp.integrable_comp_of_integrable hFInt
  · rw [hfun]
    change ∫ p, F (PDEN2.pairConfigEquiv X n p)
      ∂((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ)) = 1
    rw [hmp.integral_comp' F]
    exact hFint

/-- **BR-NORM-EQ (backward).**  The left-hand normalization `RDM2.IsNormalized`
of the decoded measurable wavefunction implies the right-hand normalization
`PDEN2.IsNormalized`. -/
theorem isNormalized_right_of_decode {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ)
    (hL : RDM2.IsNormalized μ (tailMeasure μ n) (decode n Ψ)) :
    PDEN2.IsNormalized μ Ψ := by
  let μN : Measure (Fin (n + 2) → X) := Measure.pi fun _ : Fin (n + 2) => μ
  let F : (Fin (n + 2) → X) → ℝ := fun x => ‖Ψ x‖ ^ 2
  have hFmeas : Measurable F := hMeas.norm.pow_const 2
  have hFnonneg : 0 ≤ᵐ[μN] F := Filter.Eventually.of_forall (fun x => sq_nonneg _)
  have hmp := PDEN2.pairConfigEquiv_measurePreserving (X := X) μ n
  have hfun := normSq_decode_eq (X := X) n Ψ
  have hcompInt : Integrable (F ∘ PDEN2.pairConfigEquiv X n)
      ((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ)) := by
    rw [← hfun]
    exact hL.1
  have hFInt : Integrable F μN :=
    (hmp.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding (PDEN2.pairConfigEquiv X n))).mp hcompInt
  have hFint : ∫ x, F x ∂μN = 1 := by
    have h1 : ∫ p, (F ∘ PDEN2.pairConfigEquiv X n) p
        ∂((μ.prod μ).prod (Measure.pi fun _ : Fin n => μ)) = 1 := by
      rw [← hfun]
      exact hL.2
    rw [← hmp.integral_comp' F]
    exact h1
  have hof := ofReal_integral_eq_lintegral_ofReal hFInt hFnonneg
  rw [hFint] at hof
  simpa [PDEN2.IsNormalized, F, μN] using hof.symm

/-- **BR-NORM-EQ.**  On the decoded measurable wavefunction the two
normalization predicates are equivalent. -/
theorem isNormalized_decode_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ) :
    RDM2.IsNormalized μ (tailMeasure μ n) (decode n Ψ) ↔ PDEN2.IsNormalized μ Ψ :=
  ⟨isNormalized_right_of_decode n Ψ hMeas, isNormalized_decode_of_right n Ψ hMeas⟩

/-! ## Result transfer in both directions -/

/-- **Trace normalization transferred from left to right.**  Applying left's
main theorem `RDM2.pairDensity_trace` to the decoded wavefunction yields the
right-hand main conclusion `∫∫ γ₂ = N(N-1) = orderedPairCount (n+2)`.  This
direction does not use antisymmetry. -/
theorem trace_from_left {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ)
    (hNorm : PDEN2.IsNormalized μ Ψ) :
    ∫ r1, ∫ r2, PDEN2.pairDensity μ n Ψ r1 r2 ∂μ ∂μ
      = (PDEN2.orderedPairCount (n + 2) : ℝ) := by
  have hN : 2 ≤ n + 2 := Nat.le_add_left 2 n
  haveI : SFinite (tailMeasure μ n) := by
    unfold tailMeasure
    infer_instance
  have hL : RDM2.IsNormalized μ (tailMeasure μ n) (decode n Ψ) :=
    (isNormalized_decode_iff n Ψ hMeas).mpr hNorm
  have htrace := RDM2.pairDensity_trace (μ := μ) (ν := tailMeasure μ n) (N := n + 2)
    hN (decode n Ψ) hL.1 hL.2
  have hInt : Integrable
      (fun a : X × X => RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) a)
      (μ.prod μ) :=
    RDM2.integrable_pairDensity_of_normalized (n + 2) (decode n Ψ) hL.1
  have hiter : (∫ r1, ∫ r2, RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) (r1, r2)
        ∂μ ∂μ)
      = ∫ a : X × X, RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) a
          ∂(μ.prod μ) :=
    (MeasureTheory.integral_prod
      (fun a : X × X => RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) a) hInt).symm
  calc
    ∫ r1, ∫ r2, PDEN2.pairDensity μ n Ψ r1 r2 ∂μ ∂μ
        = ∫ r1, ∫ r2, RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) (r1, r2)
            ∂μ ∂μ := by
          simp only [decode_pairDensity]
    _ = ∫ a : X × X, RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) a
          ∂(μ.prod μ) := hiter
    _ = (((n + 2) * ((n + 2) - 1) : ℕ) : ℝ) := htrace
    _ = (PDEN2.orderedPairCount (n + 2) : ℝ) := by simp [PDEN2.orderedPairCount]

/-- **Trace normalization transferred from right to left.**  Conversely, the
right-hand main theorem `PDEN2.pairDensity_integral_eq_of_normalized` yields the
decoded left trace identity in product-measure form. -/
theorem trace_left_of_right {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ) (hMeas : Measurable Ψ)
    (hNorm : PDEN2.IsNormalized μ Ψ) :
    ∫ a : X × X, RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) a
        ∂(μ.prod μ)
      = (PDEN2.orderedPairCount (n + 2) : ℝ) := by
  have hmain := PDEN2.pairDensity_integral_eq_of_normalized μ n Ψ hMeas hNorm
  have hiter : (∫ r1, ∫ r2, RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) (r1, r2)
        ∂μ ∂μ)
      = (PDEN2.orderedPairCount (n + 2) : ℝ) := by
    simpa only [decode_pairDensity] using hmain
  have hL : RDM2.IsNormalized μ (tailMeasure μ n) (decode n Ψ) :=
    (isNormalized_decode_iff n Ψ hMeas).mpr hNorm
  haveI : SFinite (tailMeasure μ n) := by
    unfold tailMeasure
    infer_instance
  have hInt : Integrable
      (fun a : X × X => RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) a)
      (μ.prod μ) :=
    RDM2.integrable_pairDensity_of_normalized (n + 2) (decode n Ψ) hL.1
  rw [MeasureTheory.integral_prod
    (fun a : X × X => RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) a) hInt]
  exact hiter

/-- **Pauli-hole transfer.**  Right's full antisymmetry gives left's
pair-exchange antisymmetry, so left's Pauli-hole theorem
`RDM2.pairDensity_diag_eq_zero_of_antisymm` transfers to the right-hand pair
density: `γ₂(x,x) = 0`. -/
theorem decode_pauli_hole {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (hAnti : PDEN2.IsAntisymmetric Ψ) (x : X) :
    PDEN2.pairDensity μ n Ψ x x = 0 := by
  have hantiL : RDM2.PairExchangeAntisymmetric (decode n Ψ) :=
    decode_pairExchangeAntisymmetric n Ψ hAnti
  have h := RDM2.pairDensity_diag_eq_zero_of_antisymm (tailMeasure μ n) (n + 2)
    (decode n Ψ) hantiL x
  rwa [decode_pairDensity] at h

/-- **Hermiticity transfer.**  Left's Hermiticity theorem
`RDM2.twoRDM_hermitian` transfers to the right-hand 2-RDM kernel:
`γ₂(r₁',r₂',r₁,r₂)* = γ₂(r₁,r₂,r₁',r₂')`. -/
theorem decode_twoRDM_hermitian {X : Type*} [MeasurableSpace X] (μ : Measure X) (n : ℕ)
    (Ψ : (Fin (n + 2) → X) → ℂ) (r1 r2 r1' r2' : X) :
    star (PDEN2.twoRDM μ n Ψ r1' r2' r1 r2) = PDEN2.twoRDM μ n Ψ r1 r2 r1' r2' := by
  have h := RDM2.twoRDM_hermitian (tailMeasure μ n) (n + 2) (decode n Ψ) (r1, r2) (r1', r2')
  simpa only [decode_twoRDM] using h

/-! ## Compatibility boundary / exclusion points -/

/-- A concrete three-coordinate wavefunction that is antisymmetric under the
exchange of coordinates `0` and `1` (left's pair-exchange fragment) but not
under the exchange of coordinates `0` and `2` (right's full transposition
antisymmetry). -/
def boundaryPsi : (Fin 3 → Fin 3) → ℂ := fun x =>
  if x 0 = 0 ∧ x 1 = 1 ∧ x 2 = 2 then 1
  else if x 0 = 1 ∧ x 1 = 0 ∧ x 2 = 2 then -1
  else 0

/-- For `n = 1` the third coordinate of `Fin.cons x' (Fin.cons x y)` is the tail
coordinate `y 0`.  This evaluates the numeral index `2 : Fin 3` explicitly. -/
private lemma fin_cons_fin3_two (x' x : Fin 3) (y : Fin 1 → Fin 3) :
    (Fin.cons x' (Fin.cons x y) : Fin 3 → Fin 3) 2 = y 0 := by
  simp only [show (2 : Fin 3) = Fin.succ (1 : Fin 2) from rfl, Fin.cons_succ,
    show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl]

/-- The boundary wavefunction satisfies left's pair-exchange antisymmetry
fragment (coordinates `0` and `1`). -/
theorem boundary_pairExchangeAntisymmetric :
    RDM2.PairExchangeAntisymmetric (decode 1 boundaryPsi) := by
  intro x x' y
  have hy : y = fun _ : Fin 1 => y 0 := by
    funext i
    fin_cases i
    rfl
  rw [hy]
  generalize hy0 : y 0 = a
  fin_cases x <;> fin_cases x' <;> fin_cases a <;>
    simp [decode, PDEN2.withPair, boundaryPsi, fin_cons_fin3_two]

/-- The boundary wavefunction is **not** fully transposition-antisymmetric:
swapping coordinates `0` and `2` in the identity tuple gives `0 = -1`. -/
theorem boundary_not_isAntisymmetric : ¬ PDEN2.IsAntisymmetric boundaryPsi := by
  intro h
  have h02 := h (0 : Fin 3) 2 (fun k : Fin 3 => k) (by decide)
  have hσ : (fun k : Fin 3 => (fun k : Fin 3 => k) (Equiv.swap (0 : Fin 3) 2 k))
      = fun k : Fin 3 => if k = 0 then 2 else if k = 1 then 1 else 0 := by
    funext k
    fin_cases k <;> decide
  rw [hσ] at h02
  simp [boundaryPsi] at h02

/-- **Exclusion point for the converse antisymmetry bridge.**  Left's
pair-exchange antisymmetry fragment does not imply right's full transposition
antisymmetry (`n = 1`, `X = Fin 3`), so the converse of
`decode_pairExchangeAntisymmetric` is false and cannot be used as a bridge. -/
theorem antisymmetry_fragment_not_full :
    RDM2.PairExchangeAntisymmetric (decode 1 boundaryPsi) ∧
      ¬ PDEN2.IsAntisymmetric boundaryPsi :=
  ⟨boundary_pairExchangeAntisymmetric, boundary_not_isAntisymmetric⟩

/-- The constant normalized two-electron function on the one-point space
`Fin 1`: measurable, normalized, but not antisymmetric. -/
def constantPsi : (Fin 2 → Fin 1) → ℂ := fun _ => 1

lemma constantPsi_measurable : Measurable constantPsi := measurable_const

lemma constantPsi_normalized :
    PDEN2.IsNormalized (Measure.count : Measure (Fin 1)) constantPsi := by
  unfold PDEN2.IsNormalized
  rw [PDEN2.pi_count]
  simp [constantPsi, lintegral_count]

lemma constantPsi_not_antisymmetric : ¬ PDEN2.IsAntisymmetric constantPsi := by
  intro h
  have h01 := h (0 : Fin 2) 1 (fun _ : Fin 2 => (0 : Fin 1)) (by decide)
  simp [constantPsi] at h01
  norm_num at h01

/-- **Boundary for the Pauli-hole transfer.**  Without antisymmetry the
normalization hypotheses still hold, but the Pauli hole fails:
for the constant normalized witness on `Fin 1`, `γ₂(0,0) = 2 ≠ 0`. -/
theorem constantPsi_pairDensity_diag :
    PDEN2.pairDensity (Measure.count : Measure (Fin 1)) 0 constantPsi 0 0 = 2 := by
  simp [PDEN2.pairDensity, PDEN2.withPair, PDEN2.orderedPairCount, constantPsi,
    Measure.pi_of_empty, Measure.real_def]

lemma constantPsi_pauli_hole_fails :
    PDEN2.pairDensity (Measure.count : Measure (Fin 1)) 0 constantPsi 0 0 ≠ 0 := by
  rw [constantPsi_pairDensity_diag]
  norm_num

/-- **Boundary for the trace-normalization transfer.**  Without normalization
the trace identity fails: scaling the constant witness by `2` gives
`∫∫ γ₂ = 8 ≠ 2 = orderedPairCount 2`. -/
theorem unnormalized_trace_boundary :
    ∫ r1, ∫ r2, PDEN2.pairDensity (Measure.count : Measure (Fin 1)) 0
        (fun _ => (2 : ℂ)) r1 r2
        ∂(Measure.count : Measure (Fin 1)) ∂(Measure.count : Measure (Fin 1))
      = 8 := by
  simp [PDEN2.pairDensity, PDEN2.withPair, PDEN2.orderedPairCount,
    Measure.pi_of_empty, Measure.real_def]
  norm_num

/-! ## Assembled main declaration -/

/-- **`ChemRelation.Result`** — the proved relation between TH-000257 (2-RDM)
and TH-000259 (pair density) on the shared model class `SharedModel μ n Ψ`.

Under the decoding dictionary (`decode`, `tailMeasure`, `N := n + 2`):

1. the two 2-RDM kernels coincide pointwise (`decode_twoRDM`);
2. the two electron pair densities coincide pointwise (`decode_pairDensity`);
3. the trace-normalization theorem `∫∫ γ₂ = N(N-1)` holds for the pair density
   and is obtained from left's `RDM2.pairDensity_trace` (`trace_from_left`);
4. the decoded left product-measure trace identity holds and is conversely
   obtained from right's `PDEN2.pairDensity_integral_eq` (`trace_left_of_right`);
5. the Pauli hole `γ₂(x,x) = 0` transfers from left's antisymmetry theorem
   (`decode_pauli_hole`);
6. Hermiticity of the kernel transfers from left's `RDM2.twoRDM_hermitian`
   (`decode_twoRDM_hermitian`);
7. the two normalization predicates agree on the decoded wavefunction
   (`isNormalized_decode_iff`). -/
theorem Result {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    (n : ℕ) (Ψ : (Fin (n + 2) → X) → ℂ)
    (hAnti : PDEN2.IsAntisymmetric Ψ) (hMeas : Measurable Ψ)
    (hNorm : PDEN2.IsNormalized μ Ψ) :
    (∀ r1 r2 r1' r2', RDM2.twoRDM (tailMeasure μ n) (n + 2) (decode n Ψ)
        (r1, r2) (r1', r2') = PDEN2.twoRDM μ n Ψ r1 r2 r1' r2') ∧
    (∀ r1 r2, RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) (r1, r2)
        = PDEN2.pairDensity μ n Ψ r1 r2) ∧
    (∫ r1, ∫ r2, PDEN2.pairDensity μ n Ψ r1 r2 ∂μ ∂μ
        = (PDEN2.orderedPairCount (n + 2) : ℝ)) ∧
    (∫ a : X × X, RDM2.pairDensity (tailMeasure μ n) (n + 2) (decode n Ψ) a
        ∂(μ.prod μ) = (PDEN2.orderedPairCount (n + 2) : ℝ)) ∧
    (∀ x : X, PDEN2.pairDensity μ n Ψ x x = 0) ∧
    (∀ r1 r2 r1' r2', star (PDEN2.twoRDM μ n Ψ r1' r2' r1 r2)
        = PDEN2.twoRDM μ n Ψ r1 r2 r1' r2') ∧
    (RDM2.IsNormalized μ (tailMeasure μ n) (decode n Ψ) ↔ PDEN2.IsNormalized μ Ψ) :=
  ⟨fun r1 r2 r1' r2' => decode_twoRDM μ n Ψ r1 r2 r1' r2',
   fun r1 r2 => decode_pairDensity μ n Ψ r1 r2,
   trace_from_left n Ψ hMeas hNorm,
   trace_left_of_right n Ψ hMeas hNorm,
   fun x => decode_pauli_hole μ n Ψ hAnti x,
   fun r1 r2 r1' r2' => decode_twoRDM_hermitian μ n Ψ r1 r2 r1' r2',
   isNormalized_decode_iff n Ψ hMeas⟩

/-! ## Concrete nonempty witnesses -/

/-- The finite `Fin 4` counting-measure witness of the right artifact satisfies
the full shared model class at `n = 0`. -/
theorem witness_sharedModel :
    Measurable (PDEN2.witnessPsi) ∧
      PDEN2.IsNormalized (Measure.count : Measure (Fin 4)) PDEN2.witnessPsi ∧
      PDEN2.IsAntisymmetric PDEN2.witnessPsi :=
  ⟨PDEN2.witnessPsi_measurable, PDEN2.witnessPsi_normalized,
    PDEN2.witnessPsi_antisymmetric⟩

/-- **Concrete witness of the relation.**  At `X = Fin 4`, `μ = Measure.count`,
`n = 0`, `Ψ = PDEN2.witnessPsi`: the trace equals `2`, the pair density at
`(0,1)` equals `1/2`, the diagonal value `(0,0)` vanishes by the transferred
Pauli hole, and the decoded left 2-RDM equals the right 2-RDM pointwise. -/
theorem witness_Result :
    (∫ r1, ∫ r2, PDEN2.pairDensity (Measure.count : Measure (Fin 4)) 0
        PDEN2.witnessPsi r1 r2
        ∂(Measure.count : Measure (Fin 4)) ∂(Measure.count : Measure (Fin 4))) = 2 ∧
    PDEN2.pairDensity (Measure.count : Measure (Fin 4)) 0 PDEN2.witnessPsi 0 1 = 1 / 2 ∧
    PDEN2.pairDensity (Measure.count : Measure (Fin 4)) 0 PDEN2.witnessPsi 0 0 = 0 ∧
    (∀ r1 r2 r1' r2',
      RDM2.twoRDM (tailMeasure (Measure.count : Measure (Fin 4)) 0) 2
          (decode 0 PDEN2.witnessPsi) (r1, r2) (r1', r2')
        = PDEN2.twoRDM (Measure.count : Measure (Fin 4)) 0 PDEN2.witnessPsi
            r1 r2 r1' r2') := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := (Result (μ := (Measure.count : Measure (Fin 4))) 0 PDEN2.witnessPsi
      PDEN2.witnessPsi_antisymmetric PDEN2.witnessPsi_measurable
      PDEN2.witnessPsi_normalized).2.2.1
    norm_num [PDEN2.orderedPairCount] at h ⊢
    exact h
  · simp [PDEN2.pairDensity, PDEN2.withPair, PDEN2.orderedPairCount, PDEN2.witnessPsi,
      Measure.pi_of_empty, Measure.real_def]
    norm_num
  · have h := (Result (μ := (Measure.count : Measure (Fin 4))) 0 PDEN2.witnessPsi
      PDEN2.witnessPsi_antisymmetric PDEN2.witnessPsi_measurable
      PDEN2.witnessPsi_normalized).2.2.2.2.1 0
    exact h
  · intro r1 r2 r1' r2'
    exact (Result (μ := (Measure.count : Measure (Fin 4))) 0 PDEN2.witnessPsi
      PDEN2.witnessPsi_antisymmetric PDEN2.witnessPsi_measurable
      PDEN2.witnessPsi_normalized).1 r1 r2 r1' r2'

/-- The decoded left pair density of the concrete witness at the configuration
`(0,1)` equals `1/2`: the left reproduction of the right witness value. -/
theorem witness_decoded_pairDensity_at_01 :
    RDM2.pairDensity (tailMeasure (Measure.count : Measure (Fin 4)) 0) 2
        (decode 0 PDEN2.witnessPsi) (0, 1) = 1 / 2 := by
  rw [decode_pairDensity]
  simp [PDEN2.pairDensity, PDEN2.withPair, PDEN2.orderedPairCount, PDEN2.witnessPsi,
    Measure.pi_of_empty, Measure.real_def]
  norm_num

end

end ChemRelation