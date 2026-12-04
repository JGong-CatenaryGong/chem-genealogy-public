/-
  Stokes Shift (TH-000039) — entry module.

  Theory Card statement (zh): 设基态曲面为 S₀(q)=λq²、激发态曲面为
  S₁(q)=λ(q−1)²+e₀₀，且 λ>0。吸收能为 S₁(0)−S₀(0)，发射能为 S₁(1)−S₀(1)，
  二者之差即 Stokes 位移 2λ，与 e₀₀ 无关。

  Primary declaration: `StokesShift.stokes_shift_theorem` (proved in
  `Proofs.lean`).  The formalization is `substantive`: the main theorem combines
  a general offset-invariance result for arbitrary surfaces with the algebraic
  evaluation of the declared equal-curvature harmonic model and a strict
  positivity argument; it is not a definitional unfolding.

  Scope: algebraic identity of the declared two-surface model only.  No solvent
  contribution, no absolute emission energy prediction, no additional
  excited-state reaction, no different force constants, no multi-mode or
  anharmonic surfaces.
-/
import Statements
import Proofs

namespace StokesShift

end StokesShift
