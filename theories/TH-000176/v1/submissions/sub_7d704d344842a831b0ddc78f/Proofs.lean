import Statements

/-!
# Derived corollaries

Elementwise form of the Schur averaging identity (the engine behind the great
orthogonality theorem).
-/

namespace PointGroup
open Matrix

variable {G : Type} [Group G] [Fintype G]

theorem avgOp_self_apply {d : ℕ} {ρ : MatrixRep G d} (hρ : IsIrreducible ρ)
    (hunit : IsUnitaryRep ρ) (A : Matrix (Fin d) (Fin d) ℂ) (k i : Fin d) :
    avgOp ρ ρ A k i
      = ((Nat.card G : ℂ) * A.trace / (d : ℂ)) * (1 : Matrix (Fin d) (Fin d) ℂ) k i := by
  rw [avgOp_self_eq_smul_one hρ hunit A, Matrix.smul_apply, smul_eq_mul]

theorem avgOp_self_diagonal_const {d : ℕ} {ρ : MatrixRep G d} (hρ : IsIrreducible ρ)
    (hunit : IsUnitaryRep ρ) (A : Matrix (Fin d) (Fin d) ℂ) (k i : Fin d) (hki : k ≠ i) :
    avgOp ρ ρ A k i = 0 := by
  rw [avgOp_self_apply hρ hunit A k i]
  simp [Matrix.one_apply, hki]

end PointGroup
