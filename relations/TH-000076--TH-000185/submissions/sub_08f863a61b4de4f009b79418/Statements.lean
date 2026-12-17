/-
ChemRelation — statements for the TH-000076 (Hellmann–Feynman Theorem)
↔ TH-000185 (Morse oscillator energy spectrum) relation.

The candidate space is the class of pairs consisting of a Hellmann–Feynman
configuration `M` of the left interface and the right Morse level curve along
the well depth `D_e`, compared through the identification predicate
`IdentifiesMorseGroundCurve` (`BR-ID`).

Main findings formalised below:
* `left_config_uninhabited` — the left configuration type
  `HellmannFeynmanConfiguration` is empty: the field `translationInvariant`
  quantifies over every `Z : ℝ` and every `Vc : ℝ → (H →L[ℝ] H)`, so taking
  `Z = 0` gives `M.A 1 = M.A 0`, while `Z = 1` with `Vc t = t • id` gives
  `M.A 1 − id = M.A 0`, hence `id = 0`, contradicting `‖ψ‖ = 1`.
  Consequently every left main theorem (`hellmann_feynman`, …) holds
  vacuously and can only yield `dE = 0`.
* `morseGroundCurve_…` — the right ground-level curve is genuinely
  non-constant: `MorseGroundCurve (1/2) = 3/8`, `MorseGroundCurve 2 = 7/8`,
  and `HasDerivAt MorseGroundCurve (1/2) (1/2)` at `D_e = 1/2`.
* `no_hf_morse_identification` — no Hellmann–Feynman configuration (on any
  real Hilbert space) identifies the Morse ground-level curve with an
  eigenvalue curve near `D_e = 1/2`; bridge `BR-ID` is refuted.
* `right_witness`, `right_result` — the right theory is non-vacuous: the
  concrete witness of `MORSE.witness` and `MORSE.Result_proof` at
  `D_e = a = μ = r_e = ħ = 1, v = 0`, `D_e = 1/2` for the witness values.
* `witness` — a non-empty concrete numerical witness for the distinction.
* `Claim`, `Result` — the packaged relation statement.
-/
import Definitions

namespace ChemRelation

open ChemLean.Theory.HellmannFeynman
open scoped RealInnerProductSpace

noncomputable section

/-! ## 1. The left configuration class is empty -/

/-- **Left configuration is uninhabited.**

`translationInvariant` is stated with `Z : ℝ` and `Vc` universally
quantified: `∀ Z Vc R R', A R - Z • Vc R = A R' - Z • Vc R'`.  Taking
`R = 1`, `R' = 0`, `Vc t = t • id`:
`Z = 0` yields `A 1 = A 0`, and `Z = 1` yields `A 1 − id = A 0`; therefore
`id = 0`, which contradicts the unit-norm eigenvector `‖ψ n lam‖ = 1`. -/
theorem left_config_uninhabited {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M : HellmannFeynmanConfiguration H) : False := by
  let Vc : ℝ → H →L[ℝ] H := fun t : ℝ => t • ContinuousLinearMap.id ℝ H
  have h0 : M.A 1 = M.A 0 := by
    have h := M.translationInvariant 0 Vc 1 0
    simpa [Vc] using h
  have h1 : M.A 1 - ContinuousLinearMap.id ℝ H = M.A 0 := by
    have h := M.translationInvariant 1 Vc 1 0
    simpa [Vc] using h
  have hEq : M.A 1 - ContinuousLinearMap.id ℝ H = M.A 1 := h1.trans h0.symm
  have hid : (ContinuousLinearMap.id ℝ H : H →L[ℝ] H) = 0 := by
    have h' : M.A 1 + ContinuousLinearMap.id ℝ H = M.A 1 + 0 := by
      rw [add_zero]
      exact (eq_sub_iff_add_eq).mp hEq.symm
    exact add_left_cancel h'
  have hψ := (M.eigen 0 0).2
  have hzero : M.ψ 0 0 = 0 := by
    have h := congrArg (fun T : H →L[ℝ] H => T (M.ψ 0 0)) hid
    simpa using h
  rw [hzero] at hψ
  simp at hψ

/-- The left configuration type has no inhabitant. -/
theorem left_no_config {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ¬ Nonempty (HellmannFeynmanConfiguration H) :=
  fun h => left_config_uninhabited h.some

/-- Every consequence of the left main theorem's hypothesis bundle is vacuous;
in particular its conclusion forces `dE = 0`. -/
theorem left_derivative_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M : HellmannFeynmanConfiguration H) (n : ℕ) (lam : ℝ)
    {dA : H →L[ℝ] H} {dE : ℝ}
    (hdA : IsParameterDerivative M.A dA lam) (hdE : IsEnergyDerivative M.E n lam dE)
    (hbridge : BridgeConditionLocal M n lam) : dE = 0 :=
  (left_config_uninhabited M).elim

/-- The left main theorem `hellmann_feynman` is vacuous: every tuple of its
hypotheses is eliminated by `left_config_uninhabited`. -/
theorem left_main_theorem_vacuous {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (M : HellmannFeynmanConfiguration H) (n : ℕ) (lam : ℝ)
    {dA : H →L[ℝ] H} {dE : ℝ}
    (hdA : IsParameterDerivative M.A dA lam) (hdE : IsEnergyDerivative M.E n lam dE)
    (hbridge : BridgeConditionLocal M n lam) : dE = ⟪M.ψ n lam, dA (M.ψ n lam)⟫ :=
  (left_config_uninhabited M).elim

/-! ## 2. The right Morse ground-level curve -/

/-- Closed form of the Morse ground-level curve along `D_e` for `D_e > 0`:
`√(2 D_e)/2 − 1/8`. -/
theorem morseGroundCurve_eq {D : ℝ} (hD : 0 < D) :
    MorseGroundCurve D = Real.sqrt (2 * D) / 2 - 1 / 8 := by
  unfold MorseGroundCurve MORSE.epsMorse MORSE.omega0
  simp only [Nat.cast_zero, zero_add, div_one, one_mul]
  have hD0 : D ≠ 0 := ne_of_gt hD
  have hs : Real.sqrt (D * 2) ^ 2 = 2 * D := by
    rw [mul_comm D 2]
    exact Real.sq_sqrt (by linarith)
  field_simp [hD0]
  ring_nf
  rw [hs]
  ring

/-- The Morse ground-level curve at `D_e = 1/2` equals `3/8`
(matches `MORSE.witness`). -/
theorem morseGroundCurve_at_half : MorseGroundCurve (1 / 2) = 3 / 8 := by
  unfold MorseGroundCurve MORSE.epsMorse MORSE.omega0
  norm_num [Real.sqrt_one]

/-- The Morse ground-level curve at `D_e = 2` equals `7/8`. -/
theorem morseGroundCurve_at_two : MorseGroundCurve 2 = 7 / 8 := by
  rw [morseGroundCurve_eq (by norm_num : (0 : ℝ) < 2)]
  rw [show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The Morse ground-level curve has derivative `1/2` at `D_e = 1/2`. -/
theorem morseGroundCurve_deriv : HasDerivAt MorseGroundCurve (1 / 2) (1 / 2) := by
  have hlin : HasDerivAt (fun D : ℝ => 2 * D) 2 (1 / 2) := by
    have h := (hasDerivAt_id ((1 : ℝ) / 2)).const_mul (2 : ℝ)
    convert h using 1
    · funext y
      simp
    · norm_num
  have hsq : HasDerivAt (fun D : ℝ => Real.sqrt (2 * D)) (2 / (2 * Real.sqrt (2 * (1 / 2))))
      (1 / 2) := hlin.sqrt (by norm_num)
  have hfun : HasDerivAt (fun D : ℝ => Real.sqrt (2 * D) / 2 - 1 / 8) (1 / 2) (1 / 2) := by
    have := (hsq.div_const 2).sub_const (1 / 8 : ℝ)
    convert this using 1 <;> norm_num [Real.sqrt_one]
  have heq : MorseGroundCurve =ᶠ[nhds (1 / 2)] (fun D : ℝ => Real.sqrt (2 * D) / 2 - 1 / 8) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with D hD
    exact morseGroundCurve_eq hD
  exact hfun.congr_of_eventuallyEq heq

/-- The Morse ground-level curve is not eventually constant near `D_e = 1/2`. -/
theorem morseGroundCurve_not_eventually_const :
    ¬ ∃ c : ℝ, MorseGroundCurve =ᶠ[nhds (1 / 2)] fun _ => c := by
  rintro ⟨c, hc⟩
  have h0 : HasDerivAt MorseGroundCurve 0 (1 / 2) :=
    (Filter.EventuallyEq.hasDerivAt_iff hc).mpr (hasDerivAt_const (1 / 2) c)
  have h := h0.unique morseGroundCurve_deriv
  norm_num at h

/-! ## 3. Non-vacuity of the right side (concrete witness) -/

/-- The right-side witness values of `MORSE.witness`. -/
theorem right_witness :
    MORSE.epsMorse 1 (MORSE.omega0 (1 / 2) 1 1) (1 / 2) 0 = 3 / 8 ∧
    MORSE.lambdaParam 1 (1 / 2) 1 1 = 1 :=
  ⟨MORSE.witness.1, MORSE.witness.2.2.1⟩

/-- `MORSE.Result_proof` instantiated at `D_e = 1/2, a = μ = r_e = ħ = 1, v = 0`. -/
theorem right_result :
    0 < (1 / 2 : ℝ) → 0 < (1 : ℝ) → 0 < (1 : ℝ) → 0 < (1 : ℝ) → 0 < (1 : ℝ) →
    MORSE.curvatureStatement (1 / 2) 1 1 ∧
    MORSE.formsAgreeStatement 1 (MORSE.omega0 (1 / 2) 1 1) (1 / 2) 0 ∧
    MORSE.spacingStatement 1 (MORSE.omega0 (1 / 2) 1 1) (1 / 2) 0 ∧
    MORSE.lambdaStatement 1 (1 / 2) 1 1 (MORSE.omega0 (1 / 2) 1 1) ∧
    MORSE.finitenessStatement (MORSE.lambdaParam 1 (1 / 2) 1 1) :=
  MORSE.Result_proof (1 / 2) 1 1 1 1 0

/-- The right main claim `MORSE.Result` is inhabited at the witness point. -/
theorem right_result_witness :
    MORSE.curvatureStatement (1 / 2) 1 1 ∧
    MORSE.formsAgreeStatement 1 (MORSE.omega0 (1 / 2) 1 1) (1 / 2) 0 ∧
    MORSE.spacingStatement 1 (MORSE.omega0 (1 / 2) 1 1) (1 / 2) 0 ∧
    MORSE.lambdaStatement 1 (1 / 2) 1 1 (MORSE.omega0 (1 / 2) 1 1) ∧
    MORSE.finitenessStatement (MORSE.lambdaParam 1 (1 / 2) 1 1) :=
  right_result (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ## 4. The identification bridge BR-ID is refuted -/

/-- No Hellmann–Feynman configuration on any real Hilbert space can have an
eigenvalue curve equal to the Morse ground-level curve near `D_e = 1/2`. -/
theorem no_hf_morse_identification {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (n : ℕ) :
    ¬ ∃ M : HellmannFeynmanConfiguration H, IdentifiesMorseGroundCurve M n (1 / 2) := by
  rintro ⟨M, _⟩
  exact left_config_uninhabited M

/-! ## 5. Concrete non-empty witness and the packaged claim -/

/-- Non-empty numerical witness for the distinction:
`MorseGroundCurve (1/2) = 3/8`, `MorseGroundCurve 2 = 7/8`, and the values
differ; no HF configuration exists at all. -/
theorem witness :
    MorseGroundCurve (1 / 2) = 3 / 8 ∧
    MorseGroundCurve 2 = 7 / 8 ∧
    MorseGroundCurve (1 / 2) ≠ MorseGroundCurve 2 ∧
    (∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (M : HellmannFeynmanConfiguration H), False) := by
  refine ⟨morseGroundCurve_at_half, morseGroundCurve_at_two, ?_, ?_⟩
  · rw [morseGroundCurve_at_half, morseGroundCurve_at_two]
    norm_num
  · intro H _ _ M
    exact left_config_uninhabited M

/-- The relation claim for TH-000076 ↔ TH-000185. -/
structure Claim : Prop where
  /-- **S1.** The left configuration type `HellmannFeynmanConfiguration` is empty. -/
  left_uninhabited :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (M : HellmannFeynmanConfiguration H), False
  /-- **S2.** The right Morse witness is non-empty (`MORSE.witness`). -/
  right_witness_facts :
    MORSE.epsMorse 1 (MORSE.omega0 (1 / 2) 1 1) (1 / 2) 0 = 3 / 8 ∧
    MORSE.lambdaParam 1 (1 / 2) 1 1 = 1
  /-- **S3.** The right main result holds at the witness point (`MORSE.Result_proof`). -/
  right_result_at_witness :
    MORSE.curvatureStatement (1 / 2) 1 1 ∧
    MORSE.formsAgreeStatement 1 (MORSE.omega0 (1 / 2) 1 1) (1 / 2) 0 ∧
    MORSE.spacingStatement 1 (MORSE.omega0 (1 / 2) 1 1) (1 / 2) 0 ∧
    MORSE.lambdaStatement 1 (1 / 2) 1 1 (MORSE.omega0 (1 / 2) 1 1) ∧
    MORSE.finitenessStatement (MORSE.lambdaParam 1 (1 / 2) 1 1)
  /-- **S4.** The identification bridge `BR-ID` is refuted on every real Hilbert space. -/
  no_identification :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (n : ℕ),
      ¬ ∃ M : HellmannFeynmanConfiguration H, IdentifiesMorseGroundCurve M n (1 / 2)
  /-- **S5.** The Morse ground-level curve is non-constant (`3/8 ≠ 7/8`). -/
  morse_curve_values :
    MorseGroundCurve (1 / 2) = 3 / 8 ∧ MorseGroundCurve 2 = 7 / 8
  /-- **S6.** The Morse ground-level curve has derivative `1/2` at `D_e = 1/2`. -/
  morse_curve_deriv : HasDerivAt MorseGroundCurve (1 / 2) (1 / 2)

/-- Packaged relation result for TH-000076 ↔ TH-000185. -/
theorem Result : Claim where
  left_uninhabited := fun M => left_config_uninhabited M
  right_witness_facts := right_witness
  right_result_at_witness := right_result_witness
  no_identification := fun n => no_hf_morse_identification n
  morse_curve_values := ⟨morseGroundCurve_at_half, morseGroundCurve_at_two⟩
  morse_curve_deriv := morseGroundCurve_deriv

end

end ChemRelation
