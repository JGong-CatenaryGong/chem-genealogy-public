/-
  Concrete non-vacuity witnesses for TH-000193 (QPC).

  We set all kernel `PhysicalConstants` to `1` (so `hbar = 1 / (2 pi) > 0`) and
  take the free Schrödinger solution `Ψ(x,t) = x₀ + i x₁`, which is harmonic
  in space and time-independent. Its density is `x₀² + x₁²` and its probability
  current is nonzero: `j₀ = -(ℏ/m) x₁`, `j₁ = (ℏ/m) x₀`, `j₂ = 0`.
  The same wavefunction is spatially C² and jointly C¹ in density, so it also
  provides a nonempty `SmoothQuantumFlow`.
-/

import Statements
import Mathlib.Tactic.FinCases

noncomputable section
open Complex MeasureTheory
open scoped ComplexConjugate BigOperators

namespace QPC

def witnessConstants : ChemLean.Kernel.PhysicalConstants where
  R := 1
  F := 1
  kB := 1
  NA := 1
  eCharge := 1
  h := 1
  cLight := 1
  R_pos := by norm_num
  F_pos := by norm_num
  kB_pos := by norm_num
  NA_pos := by norm_num
  eCharge_pos := by norm_num
  h_pos := by norm_num
  cLight_pos := by norm_num
  R_eq := by norm_num
  F_eq := by norm_num

noncomputable def witnessLinear : Point →L[ℝ] ℂ :=
  (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (0 : Fin 3))) +
    Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (1 : Fin 3)))

lemma witnessLinear_apply (x : Point) :
    witnessLinear x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := by
  simp [witnessLinear, smul_eq_mul]

lemma witnessWave_fderiv (t : ℝ) (x : Point) :
    fderiv ℝ (fun y => witnessLinear y) x = witnessLinear :=
  witnessLinear.fderiv (x := x)

noncomputable def witnessWave (x : Point) (t : ℝ) : ℂ := witnessLinear x

lemma witnessWave_space_fderiv (t : ℝ) (x : Point) :
    fderiv ℝ (fun y => witnessWave y t) x = witnessLinear := by
  change fderiv ℝ (fun y => witnessLinear y) x = witnessLinear
  exact witnessWave_fderiv t x

lemma witnessWave_coordDeriv (t : ℝ) (i : Fin 3) (x : Point) :
    coordDeriv i (fun y => witnessWave y t) x = witnessLinear (axis i) := by
  unfold coordDeriv
  rw [witnessWave_space_fderiv]

lemma witnessWave_second_zero (t : ℝ) (i : Fin 3) (x : Point) :
    coordDeriv i (fun y => coordDeriv i (fun z => witnessWave z t) y) x = 0 := by
  have hfun : (fun y => (fderiv ℝ (fun z => witnessWave z t) y) (axis i)) =
      fun _ => witnessLinear (axis i) := by
    funext y
    exact witnessWave_coordDeriv t i y
  unfold coordDeriv
  rw [hfun]
  simp [fderiv_const]

lemma witnessLinear_axis0 : witnessLinear (axis 0) = 1 := by
  rw [witnessLinear_apply]
  simp [axis, Pi.single_eq_same, Pi.single_eq_of_ne]

lemma witnessLinear_axis1 : witnessLinear (axis 1) = Complex.I := by
  rw [witnessLinear_apply]
  simp [axis, Pi.single_eq_same, Pi.single_eq_of_ne]

lemma witnessLinear_axis2 : witnessLinear (axis 2) = 0 := by
  rw [witnessLinear_apply]
  simp [axis, Pi.single_eq_same, Pi.single_eq_of_ne]

lemma witness_time_deriv (x : Point) (t : ℝ) :
    deriv (fun s => witnessWave x s) t = 0 := by
  have h : (fun s => witnessWave x s) = fun _ => witnessLinear x := rfl
  rw [h]
  exact deriv_const t (witnessLinear x)

lemma witness_laplacian (x : Point) (t : ℝ) :
    laplacian (fun y => witnessWave y t) x = 0 := by
  unfold laplacian
  simp [witnessWave_second_zero]

noncomputable def witnessFlow : QuantumFlow where
  constants := witnessConstants
  mass := 1
  mass_pos := by norm_num
  wave := witnessWave
  potential := fun _ _ => 0
  time_differentiable := by
    intro x t
    have h : (fun s => witnessWave x s) = fun _ => witnessLinear x := rfl
    rw [h]
    exact differentiableAt_const _
  space_differentiable := by
    intro t x
    change DifferentiableAt ℝ (fun y => witnessLinear y) x
    exact witnessLinear.differentiableAt
  space_twice_differentiable := by
    intro t i x
    have h : (fun y => coordDeriv i (fun z => witnessWave z t) y) =
        fun _ => witnessLinear (axis i) := by
      funext y
      exact witnessWave_coordDeriv t i y
    rw [h]
    exact differentiableAt_const _
  schrodinger := by
    intro x t
    simp [witness_time_deriv, witness_laplacian]

lemma witnessLinear_contDiff (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : Point => witnessLinear x) :=
  witnessLinear.contDiff

lemma witness_density_apply (x : Point) (t : ℝ) :
    density witnessWave x t = (x 0) ^ 2 + (x 1) ^ 2 := by
  unfold density witnessWave
  rw [witnessLinear_apply]
  rw [Complex.normSq_apply]
  simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma witness_density_joint_contDiff :
    ContDiff ℝ 1 (fun p : ℝ × Point => density witnessWave p.2 p.1) := by
  let proj0 : ℝ × Point →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (0 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  let proj1 : ℝ × Point →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (1 : Fin 3)).comp (ContinuousLinearMap.snd ℝ ℝ Point)
  have h0 : ContDiff ℝ 1 (fun p : ℝ × Point => (p.2 0) ^ 2) := by
    have := proj0.contDiff (n := 1)
    simpa [proj0, pow_two] using this.mul this
  have h1 : ContDiff ℝ 1 (fun p : ℝ × Point => (p.2 1) ^ 2) := by
    have := proj1.contDiff (n := 1)
    simpa [proj1, pow_two] using this.mul this
  have hsum : ContDiff ℝ 1 (fun p : ℝ × Point => (p.2 0) ^ 2 + (p.2 1) ^ 2) :=
    h0.add h1
  convert hsum using 1
  funext p
  exact witness_density_apply p.2 p.1

noncomputable def witnessSmoothFlow : SmoothQuantumFlow where
  flow := witnessFlow
  space_smooth := by
    intro t
    change ContDiff ℝ 2 (fun x : Point => witnessWave x t)
    have h : (fun x : Point => witnessWave x t) = fun x => witnessLinear x := rfl
    rw [h]
    exact witnessLinear_contDiff 2
  density_joint_smooth := by
    convert witness_density_joint_contDiff using 1
    ext p
    rfl

lemma witness_current_component_at_unit :
    current witnessFlow.mass (hbar witnessConstants) witnessFlow.wave
      (axis 0) 0 1 = hbar witnessConstants := by
  have hψ : witnessFlow.wave (axis 0) 0 = 1 := by
    change witnessWave (axis 0) 0 = 1
    unfold witnessWave
    rw [witnessLinear_axis0]
  have hd : coordDeriv 1 (fun x => witnessFlow.wave x 0) (axis 0) = Complex.I := by
    change coordDeriv 1 (fun x => witnessWave x 0) (axis 0) = Complex.I
    rw [witnessWave_coordDeriv, witnessLinear_axis1]
  change (hbar witnessConstants / 1) *
    (star (witnessFlow.wave (axis 0) 0) *
      coordDeriv 1 (fun x => witnessFlow.wave x 0) (axis 0)).im = hbar witnessConstants
  rw [hψ, hd]
  simp [Complex.star_def, Complex.I_mul_I]

theorem witness_current_nonzero :
    ∃ (r : Point) (t : ℝ) (i : Fin 3),
      current witnessFlow.mass (hbar witnessConstants) witnessFlow.wave r t i ≠ 0 := by
  refine ⟨axis 0, 0, 1, ?_⟩
  rw [witness_current_component_at_unit]
  have hpos : 0 < hbar witnessConstants := hbar_pos witnessConstants
  exact ne_of_gt hpos

theorem witness_flow_bundle :
    0 < hbar witnessConstants ∧
      (∃ (r : Point) (t : ℝ) (i : Fin 3),
        current witnessFlow.mass (hbar witnessConstants) witnessFlow.wave r t i ≠ 0) ∧
      (∀ (r : Point) (t : ℝ),
        deriv (fun s => density witnessFlow.wave r s) t +
          divergence (fun x => current witnessFlow.mass (hbar witnessConstants)
            witnessFlow.wave x t) r = 0) ∧
      (∀ (x : Point) (t : ℝ),
        density witnessFlow.wave x t = (x 0) ^ 2 + (x 1) ^ 2) := by
  refine ⟨hbar_pos witnessConstants, witness_current_nonzero, ?_, ?_⟩
  · intro r t
    exact continuity_equation witnessFlow r t
  · intro x t
    exact witness_density_apply x t

theorem witness_smooth_flow_nonempty : Nonempty SmoothQuantumFlow :=
  ⟨witnessSmoothFlow⟩

theorem witness_domain_nonempty : Nonempty SmoothDomain := by
  refine ⟨boxDomain (0 : Point) (1 : Point) ?_⟩
  intro i
  norm_num

end QPC
