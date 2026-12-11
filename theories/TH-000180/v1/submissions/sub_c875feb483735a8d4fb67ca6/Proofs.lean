/-
  REGSOL — Binary regular-solution free energy and critical mixing point (TH-000180).

  Proof module aggregating the two proof files:

  * `Proofs/Derivative.lean` — continuity and differentiability of the mixing free
                               energy, its first derivative (the slope), and the
                               identification of the second composition derivative
                               with the curvature;
  * `Proofs/Algebra.lean`     — the algebraic core: `x(1-x) ≤ 1/4` with equality only
                               at `x = 1/2`, the curvature minimiser, the exactness of
                               `T_c = W/(2R)`, the spinodal compositions
                               `x_± = (1 ± sqrt(1 - T/T_c))/2`, their symmetry and
                               the non-positive-interaction case.
-/
import Proofs.Derivative
import Proofs.Algebra
