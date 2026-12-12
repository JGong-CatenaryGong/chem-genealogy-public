/-
Source / 来源 : TH-000041 "Rehm–Weller Equation", version 4.
Submission `sub_c53e9aa7064f2e79db4b0a6e`, repo commit
`0f855608f2275aafbc63503bda5ff19170267f0d`.

Interface copy: declaration names and signatures are preserved verbatim
(`RehmWeller.freeEnergy`, `RehmWeller.equation`, `RehmWeller.drivingForce`).
-/
import ChemLean.Kernel.Dimensions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace RehmWeller
open ChemLean.Kernel

noncomputable def freeEnergy (e eps0 epsS ox red excitation distance : ℝ) :
    Quantity Dimension.energy :=
  ⟨e * (ox - red) - excitation - e ^ 2 / (4 * Real.pi * eps0 * epsS * distance)⟩

theorem equation (e eps0 epsS ox red x a : ℝ) :
    (freeEnergy e eps0 epsS ox red x a).val =
      e * (ox - red) - x - e ^ 2 / (4 * Real.pi * eps0 * epsS * a) := rfl

theorem drivingForce {e eps0 epsS : ℝ} (he : 0 < e) (h0 : 0 < eps0) (hs : 0 < epsS)
    (ox red x a : ℝ) (_ha : 0 < a) :
    (freeEnergy e eps0 epsS ox red x a).val =
      e * (ox - red) - x - e ^ 2 / (4 * Real.pi * eps0 * epsS * a) ∧
    (∀ y > x, (freeEnergy e eps0 epsS ox red y a).val <
      (freeEnergy e eps0 epsS ox red x a).val) ∧
    (∀ b, 0 < b → b < a → (freeEnergy e eps0 epsS ox red x b).val <
      (freeEnergy e eps0 epsS ox red x a).val) := by
  refine ⟨equation .., ?_, ?_⟩
  · intro y hy
    exact sub_lt_sub_right (sub_lt_sub_left hy _) _
  · intro b hb hba
    have hk : 0 < 4 * Real.pi * eps0 * epsS :=
      mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) h0) hs
    exact sub_lt_sub_left
      (div_lt_div_of_pos_left (pow_pos he 2) (mul_pos hk hb)
        (mul_lt_mul_of_pos_left hba hk)) _

end RehmWeller
