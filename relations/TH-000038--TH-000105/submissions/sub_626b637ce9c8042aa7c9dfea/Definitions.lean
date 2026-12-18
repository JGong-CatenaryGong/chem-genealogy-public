import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# ChemRelation — Stern–Volmer quenching (TH-000038) vs Fano lineshape (TH-000105)

The shared formal object is the kernel interface `ChemLean.Kernel.AffineResponse`.
The Stern–Volmer ratio is affine in the quencher concentration `q`; the Fano
peak value `D²(1+q²)` is affine in the squared asymmetry parameter `x=q²`.
This file packages the Fano peak in the same kernel response interface.
-/

noncomputable section

namespace ChemRelation

open ChemLean.Kernel

/-- The Fano peak value `D²(1+q²)`, viewed as an affine response in the squared
asymmetry parameter `x = q²`: slope and intercept are both `D²`. -/
def fanoPeakResponse (D : ℝ) : AffineResponse where
  slope := D ^ 2
  intercept := D ^ 2
  convention := {
    symbol := "F_q(1/q)"
    unit := "1 (continuum-normalized)"
    reference := "Fano peak at ε = 1/q" }

end ChemRelation
