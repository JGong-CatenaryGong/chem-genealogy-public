/-
  ChemLean — TH-000143 Structure-Factor Pair Cancellation and Systematic Absences.

  Proofs module: exact cancellation of the pair amplitude, the body-centring and
  face-centring reflections, concrete witnesses, and the instantiation of the shared
  kernel selection-rule interface `ChemLean.Kernel.SelectionRuleInterface`.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace StructureFactor

open Complex

/-! ### Phase arithmetic -/

/-- `e^{iψ} = 1` exactly when `ψ` is an integer multiple of `2π`. -/
theorem exp_mul_I_eq_one_iff (ψ : ℝ) :
    Complex.exp ((ψ : ℂ) * Complex.I) = 1 ↔ ∃ n : ℤ, ψ = 2 * Real.pi * (n : ℝ) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hI := congrArg Complex.im hn
    simp at hI
    calc ψ = (n : ℝ) * (2 * Real.pi) := hI
      _ = 2 * Real.pi * (n : ℝ) := by ring
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    push_cast
    ring

/-- `e^{iφ} = -1` exactly when `φ` is an odd multiple of `π`. -/
theorem exp_mul_I_eq_neg_one_iff (φ : ℝ) :
    Complex.exp ((φ : ℂ) * Complex.I) = -1 ↔ ∃ m : ℤ, φ = (2 * (m : ℝ) + 1) * Real.pi := by
  constructor
  · intro h
    have h2 : Complex.exp (((φ + Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have hsplit : (((φ + Real.pi : ℝ) : ℂ)) * Complex.I
          = (φ : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hsplit, Complex.exp_add, h, Complex.exp_pi_mul_I]
      ring
    obtain ⟨n, hn⟩ := (exp_mul_I_eq_one_iff (φ + Real.pi)).mp h2
    refine ⟨n - 1, ?_⟩
    have : φ + Real.pi = 2 * Real.pi * (n : ℝ) := hn
    push_cast at this ⊢
    linarith
  · rintro ⟨m, rfl⟩
    have hsplit : (((2 * (m : ℝ) + 1) * Real.pi : ℝ) : ℂ) * Complex.I
        = ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, (exp_mul_I_eq_one_iff _).mpr ⟨m, rfl⟩,
      Complex.exp_pi_mul_I]
    ring

/-! ### The pair amplitude -/

/-- For identical atoms with nonzero real scattering factor, the pair amplitude vanishes
exactly when the translation phase is an odd multiple of `π`. -/
theorem pairAmplitude_eq_zero_iff {f : ℝ} (hf : f ≠ 0) (φ : ℝ) :
    pairAmplitude f φ = 0 ↔ ∃ m : ℤ, φ = (2 * (m : ℝ) + 1) * Real.pi := by
  unfold pairAmplitude
  have hfc : (f : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf
  rw [mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h hfc
    · have hz : Complex.exp ((φ : ℂ) * Complex.I) = -1 := by
        have h' : -(1 : ℂ) = Complex.exp ((φ : ℂ) * Complex.I) := by
          rw [neg_eq_iff_add_eq_zero]
          exact h
        exact h'.symm
      exact (exp_mul_I_eq_neg_one_iff φ).mp hz
  · intro h
    right
    have hz : Complex.exp ((φ : ℂ) * Complex.I) = -1 := (exp_mul_I_eq_neg_one_iff φ).mpr h
    rw [hz]
    ring

/-- Vanishing of the pair intensity is equivalent to vanishing of the amplitude. -/
theorem pairIntensity_eq_zero_iff {f : ℝ} (hf : f ≠ 0) (φ : ℝ) :
    pairIntensity f φ = 0 ↔ pairAmplitude f φ = 0 := by
  unfold pairIntensity
  exact Complex.normSq_eq_zero

/-! ### Body centring -/

/-- Body-centred translation `(1/2,1/2,1/2)`: the reflection is absent exactly when
`h + k + l` is odd. -/
theorem body_absence_iff {f : ℝ} (hf : f ≠ 0) (h k l : ℤ) :
    pairAmplitude f (bodyPhase h k l) = 0 ↔ Odd (h + k + l) := by
  rw [pairAmplitude_eq_zero_iff hf]
  constructor
  · rintro ⟨m, hm⟩
    unfold bodyPhase at hm
    have hc := mul_right_cancel₀ Real.pi_ne_zero hm
    exact ⟨m, by exact_mod_cast hc⟩
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    unfold bodyPhase
    have hc : ((h + k + l : ℤ) : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    rw [hc]

/-! ### Face centring -/

/-- A phase `n π` cancels exactly when `n` is even, i.e. the reflection survives the
translation exactly when `n` is even. -/
theorem phase_present_iff {f : ℝ} (hf : f ≠ 0) (n : ℤ) :
    pairAmplitude f ((n : ℝ) * Real.pi) ≠ 0 ↔ Even n := by
  constructor
  · intro h
    by_contra hne
    have hodd : Odd n := Int.not_even_iff_odd.mp hne
    obtain ⟨m, hm⟩ := hodd
    refine h ((pairAmplitude_eq_zero_iff hf _).mpr ⟨m, ?_⟩)
    have hc : ((n : ℤ) : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hm
    rw [hc]
  · intro he hzero
    obtain ⟨m, hm⟩ := (pairAmplitude_eq_zero_iff hf _).mp hzero
    have hc : ((n : ℤ) : ℝ) = 2 * (m : ℝ) + 1 := mul_right_cancel₀ Real.pi_ne_zero hm
    have hodd : Odd n := ⟨m, by exact_mod_cast hc⟩
    exact (Int.not_odd_iff_even.mpr he) hodd

theorem faceA_present_iff {f : ℝ} (hf : f ≠ 0) (h k l : ℤ) :
    pairAmplitude f (facePhaseA h k l) ≠ 0 ↔ Even (k + l) := by
  unfold facePhaseA
  exact phase_present_iff hf (k + l)

theorem faceB_present_iff {f : ℝ} (hf : f ≠ 0) (h k l : ℤ) :
    pairAmplitude f (facePhaseB h k l) ≠ 0 ↔ Even (h + l) := by
  unfold facePhaseB
  exact phase_present_iff hf (h + l)

theorem faceC_present_iff {f : ℝ} (hf : f ≠ 0) (h k l : ℤ) :
    pairAmplitude f (facePhaseC h k l) ≠ 0 ↔ Even (h + k) := by
  unfold facePhaseC
  exact phase_present_iff hf (h + k)

/-- Parity bookkeeping: the three pair sums `k+l`, `h+l`, `h+k` are all even exactly when
`h`, `k`, `l` are all even or all odd. -/
theorem parity_triple_iff (h k l : ℤ) :
    (Even (k + l) ∧ Even (h + l) ∧ Even (h + k)) ↔
      ((Even h ∧ Even k ∧ Even l) ∨ (Odd h ∧ Odd k ∧ Odd l)) := by
  constructor
  · rintro ⟨hkl, hhl, hhk⟩
    rcases Int.even_or_odd h with hh | hh <;>
      rcases Int.even_or_odd k with hk | hk <;>
        rcases Int.even_or_odd l with hl | hl
    · exact Or.inl ⟨hh, hk, hl⟩
    · exact absurd hkl (Int.not_even_iff_odd.mpr (Even.add_odd hk hl))
    · exact absurd hhk (Int.not_even_iff_odd.mpr (Even.add_odd hh hk))
    · exact absurd hhl (Int.not_even_iff_odd.mpr (Even.add_odd hh hl))
    · exact absurd hhl (Int.not_even_iff_odd.mpr (Odd.add_even hh hl))
    · exact absurd hkl (Int.not_even_iff_odd.mpr (Even.add_odd hk hl))
    · exact absurd hkl (Int.not_even_iff_odd.mpr (Odd.add_even hk hl))
    · exact Or.inr ⟨hh, hk, hl⟩
  · rintro (⟨hh, hk, hl⟩ | ⟨hh, hk, hl⟩)
    · exact ⟨Even.add hk hl, Even.add hh hl, Even.add hh hk⟩
    · exact ⟨Odd.add_odd hk hl, Odd.add_odd hh hl, Odd.add_odd hh hk⟩

/-- Face centring with translations `(0,1/2,1/2)`, `(1/2,0,1/2)`, `(1/2,1/2,0)`: the
reflection survives all three translations exactly when `h`, `k`, `l` are all even or all
odd. -/
theorem face_present_iff {f : ℝ} (hf : f ≠ 0) (h k l : ℤ) :
    facePresent f h k l ↔
      ((Even h ∧ Even k ∧ Even l) ∨ (Odd h ∧ Odd k ∧ Odd l)) := by
  unfold facePresent
  rw [faceA_present_iff hf, faceB_present_iff hf, faceC_present_iff hf]
  exact parity_triple_iff h k l

/-! ### Kernel interface instantiation -/

/-- Selection-rule instance for body-centred lattices in the shared kernel interface: the
matrix element is the pair intensity of the reflection, the forbidden predicate is
oddness of `h + k + l`. -/
noncomputable def bodySelectionRule (f : ℝ) (hf : f ≠ 0) :
    ChemLean.Kernel.SelectionRuleInterface (ℤ × ℤ × ℤ) where
  matrixElement := fun _ x => pairIntensity f (bodyPhase x.1 x.2.1 x.2.2)
  forbidden := fun _ x => Odd (x.1 + x.2.1 + x.2.2)
  vanishes_of_forbidden := by
    rintro _ x hx
    exact (pairIntensity_eq_zero_iff hf _).mpr
      ((body_absence_iff hf x.1 x.2.1 x.2.2).mpr hx)

/-! ### Concrete witnesses -/

/-- At phase `π` the two amplitudes cancel exactly. -/
theorem witness_pair_zero : pairAmplitude 1 Real.pi = 0 :=
  (pairAmplitude_eq_zero_iff (by norm_num) Real.pi).mpr ⟨0, by push_cast; ring⟩

/-- At phase `0` the amplitudes add: the intensity is `4`. -/
theorem witness_pair_two : pairAmplitude 1 0 = 2 := by
  unfold pairAmplitude
  simp
  norm_num

/-- Reflection `(1,0,0)` is body-centre absent (`h+k+l = 1` odd). -/
theorem witness_body_absent : pairAmplitude 1 (bodyPhase 1 0 0) = 0 :=
  (body_absence_iff (by norm_num) 1 0 0).mpr ⟨0, by norm_num⟩

/-- Reflection `(1,1,0)` is body-centre allowed (`h+k+l = 2` even). -/
theorem witness_body_present : pairAmplitude 1 (bodyPhase 1 1 0) = 2 := by
  have hp : bodyPhase 1 1 0 = 2 * Real.pi := by
    unfold bodyPhase
    norm_num
  have hexp : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 :=
    (exp_mul_I_eq_one_iff (2 * Real.pi)).mpr ⟨1, by push_cast; ring⟩
  unfold pairAmplitude
  rw [hp, hexp]
  norm_num

/-- Reflection `(2,0,0)` survives the three face-centring translations. -/
theorem witness_face_present : facePresent 1 2 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [faceA_present_iff (by norm_num)]; norm_num
  · rw [faceB_present_iff (by norm_num)]; norm_num
  · rw [faceC_present_iff (by norm_num)]; norm_num

/-- Reflection `(1,1,0)` does not survive face centring. -/
theorem witness_face_absent : ¬ facePresent 1 1 1 0 := by
  intro h
  obtain ⟨hA, -, -⟩ := h
  rw [faceA_present_iff (by norm_num : (1 : ℝ) ≠ 0)] at hA
  norm_num at hA

/-- Intensity witness: the pair intensity at phase `0` is `4 f²`. -/
theorem witness_intensity : pairIntensity 1 0 = 4 := by
  unfold pairIntensity
  rw [witness_pair_two]
  norm_num

end StructureFactor
