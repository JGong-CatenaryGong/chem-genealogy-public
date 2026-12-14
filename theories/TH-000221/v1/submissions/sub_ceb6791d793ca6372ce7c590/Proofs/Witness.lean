/-
  Concrete non-vacuity witness for TH-000221.

  Take a one-dimensional electronic space `E = ℂ`, a single nuclear
  configuration/time, a nonzero electronic state `Ψ = 1`, and a concrete
  kernel physical-constant record.  The witness evaluates the exact
  factorization, its partial normalization, the marginal identity, the
  nontrivial phase gauge, and the nodal obstruction at explicit values.
-/

import Statements

namespace EXF

open Complex

noncomputable section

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

theorem witness_hbar_pos : 0 < hbar witnessConstants := hbar_pos witnessConstants

theorem witness_phase_values :
    phaseFactor (hbar witnessConstants) 0 = 1 ∧
      nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ) = 1 ∧
      conditionalAmplitude
          (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [phaseFactor]
  · simp [nuclearAmplitude, marginalDensity, phaseFactor]
  · simp [conditionalAmplitude, nuclearAmplitude, marginalDensity, phaseFactor]

theorem witness_exact_factorization :
    (1 : ℂ) =
        nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ) •
          conditionalAmplitude
            (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ) ∧
      ‖conditionalAmplitude
          (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ)‖ = 1 ∧
      ‖nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)‖ ^ 2 =
        marginalDensity (1 : ℂ) := by
  have h := exact_factorization_at (E := ℂ) (hb := hbar witnessConstants)
    (hbar_ne_zero witnessConstants) (1 : ℂ) (by norm_num) 0
  simpa [chi, phi] using h

theorem witness_gauge :
    (1 : ℂ) =
        (phaseFactor (hbar witnessConstants) (-(Real.pi * hbar witnessConstants)) *
            nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) •
          (phaseFactor (hbar witnessConstants) (Real.pi * hbar witnessConstants) •
            conditionalAmplitude
              (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ)) ∧
      ‖phaseFactor (hbar witnessConstants) (Real.pi * hbar witnessConstants) •
          conditionalAmplitude
            (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ)‖ = 1 ∧
      ‖phaseFactor (hbar witnessConstants) (-(Real.pi * hbar witnessConstants)) *
          nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)‖ ^ 2 =
        marginalDensity (1 : ℂ) := by
  have h := gauge_invariance_phase_at (E := ℂ) (hb := hbar witnessConstants)
    (hbar_ne_zero witnessConstants) (1 : ℂ) (by norm_num) 0
    (Real.pi * hbar witnessConstants)
  simpa [chi, phi] using h

theorem witness_nodal :
    ‖conditionalAmplitude (1 : ℂ) (0 : ℂ)‖ ≠ 1 := by
  have h := nodal_no_normalized_conditional (E := ℂ) (1 : ℂ) (by norm_num)
  simpa using h

theorem witness_bundle :
    0 < hbar witnessConstants ∧
      (1 : ℂ) =
        nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ) •
          conditionalAmplitude
            (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ) ∧
      ‖conditionalAmplitude
          (nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)) (1 : ℂ)‖ = 1 ∧
      ‖nuclearAmplitude (hbar witnessConstants) 0 (1 : ℂ)‖ ^ 2 =
        marginalDensity (1 : ℂ) ∧
      ‖conditionalAmplitude (1 : ℂ) (0 : ℂ)‖ ≠ 1 := by
  exact ⟨witness_hbar_pos, witness_exact_factorization.1,
    witness_exact_factorization.2.1, witness_exact_factorization.2.2,
    witness_nodal⟩

end

end EXF
