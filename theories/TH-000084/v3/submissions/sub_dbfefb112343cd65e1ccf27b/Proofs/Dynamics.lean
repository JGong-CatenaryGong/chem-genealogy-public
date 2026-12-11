/-
  ChemLean — Imaginary-Time Ground-State Projection (TH-000084), the Hamiltonian and the imaginary-time evolution equation.

  虚时基态投影：Hamilton 算符与虚时演化方程.

  `ChemLean.ITSP.SpectralSystem.*`: every `Hamiltonian S` satisfies `Ĥ ψ_n = E_n ψ_n`, the
  evolved state is an eigenfunction expansion whose image under `Ĥ` converges (`τ > 0`), and
  the spectral solution solves the evolution equation `∂Ψ/∂τ = -(Ĥ - V_ref) Ψ` for `τ > 0`.

  Theory Card: TH-000084 v3, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.ExpSeries

open Filter Topology
open scoped Classical

namespace ChemLean.ITSP.SpectralSystem

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A single-term expansion converges. -/
theorem summable_ite_smul (S : SpectralSystem H) (z : ℂ) (n : ℕ) :
    Summable fun m => (if m = n then z else 0) • S.eigenfunction m :=
  ((hasSum_ite_eq n (z • S.eigenfunction n)).congr_fun fun m => by
    split_ifs with h <;> simp [h]).summable

omit [CompleteSpace H] in
/-- A single-term expansion sums to its only nonzero term. -/
theorem tsum_ite_smul (S : SpectralSystem H) (z : ℂ) (n : ℕ) :
    ∑' m, (if m = n then z else 0) • S.eigenfunction m = z • S.eigenfunction n :=
  ((hasSum_ite_eq n (z • S.eigenfunction n)).congr_fun fun m => by
    split_ifs with h <;> simp [h]).tsum_eq

omit [CompleteSpace H] in
/-- Every Hamiltonian of a spectral system has the eigenfunctions `Ĥ ψ_n = E_n ψ_n`. -/
theorem Hamiltonian_eigen (S : SpectralSystem H) (Ĥ : Hamiltonian S) (n : ℕ) :
    Ĥ.op (S.eigenfunction n) = S.energy n • S.eigenfunction n := by
  have hsum : Summable fun m =>
      ((S.energy m : ℂ) * (if m = n then (1 : ℂ) else 0)) • S.eigenfunction m :=
    (S.summable_ite_smul (S.energy n) n).congr fun m => by
      split_ifs with h <;> simp [h]
  have h := Ĥ.diag (fun m => if m = n then (1 : ℂ) else 0) (S.summable_ite_smul 1 n) hsum
  rw [S.tsum_ite_smul 1 n, one_smul] at h
  rw [h]
  rw [show (∑' m, ((S.energy m : ℂ) * (if m = n then (1 : ℂ) else 0)) • S.eigenfunction m)
      = ∑' m, (if m = n then (S.energy n : ℂ) else 0) • S.eigenfunction m from
    tsum_congr fun m => by split_ifs with h <;> simp [h]]
  rw [S.tsum_ite_smul (S.energy n) n]
  exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (S.energy n) (S.eigenfunction n)).symm

/-- The evolved state is an eigenfunction expansion whose image under `Ĥ` converges. -/
theorem summable_energy_smul (S : SpectralSystem H) {c : ℕ → ℂ} (V : ℝ) (hc : Normalizable c)
    {τ : ℝ} (hτ : 0 < τ) :
    Summable fun n => (S.energy n * imaginaryTimeAmplitude S c V τ n) • S.eigenfunction n := by
  have hb : ∀ n, ‖S.energy n * imaginaryTimeAmplitude S c V τ n‖ ^ 2
      ≤ 2 * ((2 / (2 * τ)) ^ 2 + (|V - S.energy 0| ^ 2 + V ^ 2)
          * Real.exp (2 * (|V - S.energy 0| * (2 * τ)))) * ‖c n‖ ^ 2 := by
    intro n
    rw [imaginaryTimeAmplitude, Complex.norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, norm_mul_exp_sq']
    have hle := rate_shift_sq_exp_le (x := S.energy n - V) (s := 2 * τ) (v := V)
      (m := |V - S.energy 0|) (abs_nonneg _)
      (by linarith [S.ground_le n, le_abs_self (V - S.energy 0)]) (by positivity)
    have h1 : ‖c n‖ ^ 2 * ((S.energy n - V + V) ^ 2 * Real.exp (-((S.energy n - V) * (2 * τ))))
        ≤ ‖c n‖ ^ 2 * (2 * ((2 / (2 * τ)) ^ 2 + (|V - S.energy 0| ^ 2 + V ^ 2)
            * Real.exp (2 * (|V - S.energy 0| * (2 * τ))))) :=
      mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    rw [show S.energy n ^ 2 * (‖c n‖ ^ 2 * Real.exp (-((S.energy n - V) * (2 * τ))))
        = ‖c n‖ ^ 2 * ((S.energy n - V + V) ^ 2 * Real.exp (-((S.energy n - V) * (2 * τ)))) by ring]
    exact h1.trans_eq (by ring)
  exact S.summable_smul
    (Summable.of_nonneg_of_le (fun n => sq_nonneg _) hb (Summable.mul_left _ hc))

/-- The spectral solution solves the imaginary-time evolution equation
`∂Ψ/∂τ = -(Ĥ - V_ref) Ψ` for `τ > 0`. -/
theorem imaginaryTimeState_hasDerivAt (S : SpectralSystem H) (Ĥ : Hamiltonian S) {c : ℕ → ℂ}
    (V : ℝ) (hc : Normalizable c) {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (imaginaryTimeState S c V)
      (-(Ĥ.op (imaginaryTimeState S c V τ) - V • imaginaryTimeState S c V τ)) τ := by
  have hderiv := hasDerivAt_exp_smul' (E := H) S.orthonormal hc (fun n => S.energy n - V)
    (m := |V - S.energy 0|) (abs_nonneg _)
    (fun n => by linarith [S.ground_le n, le_abs_self (V - S.energy 0)]) hτ
  have hsumE := S.summable_energy_smul V hc hτ
  have hop : Ĥ.op (imaginaryTimeState S c V τ)
      = ∑' n, (S.energy n * imaginaryTimeAmplitude S c V τ n) • S.eigenfunction n :=
    Ĥ.diag (fun n => imaginaryTimeAmplitude S c V τ n)
      (S.summable_imaginaryTimeState V hc hτ.le) hsumE
  have h0 : HasSum (fun n => V • (imaginaryTimeAmplitude S c V τ n • S.eigenfunction n))
      (V • imaginaryTimeState S c V τ) :=
    (S.summable_imaginaryTimeState V hc hτ.le).hasSum.const_smul V
  have h1 := h0.congr_fun fun n => by
    rw [← smul_assoc, Complex.real_smul]
  have hsumV : Summable fun n => (V * imaginaryTimeAmplitude S c V τ n) • S.eigenfunction n :=
    h1.summable
  have hV : V • imaginaryTimeState S c V τ
      = ∑' n, (V * imaginaryTimeAmplitude S c V τ n) • S.eigenfunction n := h1.tsum_eq.symm
  simp only [hop, hV]
  have hEq : ∀ n : ℕ,
      (((-(S.energy n - V) : ℝ) : ℂ) * (c n * Complex.exp (-(S.energy n - V) * τ : ℝ)))
        • S.eigenfunction n
      = -((S.energy n * imaginaryTimeAmplitude S c V τ n) • S.eigenfunction n
        - (V * imaginaryTimeAmplitude S c V τ n) • S.eigenfunction n) := by
    intro n
    rw [imaginaryTimeAmplitude, ← sub_smul, ← neg_smul]
    congr 1
    push_cast
    ring
  refine HasDerivAt.congr_deriv hderiv
    ((((hsumE.hasSum).sub hsumV.hasSum).neg).congr_fun hEq).tsum_eq

end

end ChemLean.ITSP.SpectralSystem
