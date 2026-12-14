/-
  ChemLean — Landé spin–orbit interval rule (TH-000211), operator identity.

  朗德自旋–轨道能级间隔规则：算符恒等式。

  The theory card derives the interval rule from the scalar contraction identity
  $$2\,\mathbf L\cdot\mathbf S=J^2-L^2-S^2,\qquad \mathbf J=\mathbf L+\mathbf S.$$
  This file proves that identity in the abstract operator algebra of
  `ChemLean.Lande.OpTriple`: the components of `L` and `S` are elements of an associative
  ring (for example endomorphisms of the atomic state space), the two triples commute
  componentwise (`CoupledTriples`), and the total triple is the componentwise sum.

  Only the three diagonal commutators `Lx Sx = Sx Lx`, `Ly Sy = Sy Ly`, `Lz Sz = Sz Lz`
  enter the contraction identity; the full componentwise commutation is carried by
  `CoupledTriples` because it is the physical assumption of independent orbital and spin
  degrees of freedom. `Proofs/Examples.lean` contains a concrete noncommutative matrix
  witness for the identity and a matrix counter-model showing that some commutation
  hypothesis is necessary.

  Theory Card: TH-000211 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Mathlib.Tactic.NoncommRing

namespace ChemLean.Lande

open ChemLean.Kernel

noncomputable section

namespace OpTriple

variable {R : Type*} [Ring R]

/-- The operator identity behind the Landé interval rule:
    if each component of `L` commutes with the same component of `S`, then
    $$2\,\mathbf L\cdot\mathbf S=(\mathbf L+\mathbf S)^2-L^2-S^2.$$
    The proof expands the Casimir contraction of the sum and uses the three diagonal
    commutators in the noncommutative ring. -/
theorem two_dot_eq (L S : OpTriple R)
    (hxx : L.x * S.x = S.x * L.x)
    (hyy : L.y * S.y = S.y * L.y)
    (hzz : L.z * S.z = S.z * L.z) :
    2 * dot L S = sq (add L S) - sq L - sq S := by
  simp only [dot, sq, add, mul_add, add_mul]
  rw [← hxx, ← hyy, ← hzz]
  noncomm_ring

end OpTriple

namespace CoupledTriples

variable {R : Type*} [Ring R]

/-- For two componentwise commuting angular-momentum triples,
    $$2\,\mathbf L\cdot\mathbf S=J^2-L^2-S^2,\qquad \mathbf J=\mathbf L+\mathbf S.$$ -/
theorem two_dot_eq (C : CoupledTriples R) :
    2 * C.L.dot C.S = (C.total).sq - C.L.sq - C.S.sq :=
  OpTriple.two_dot_eq C.L C.S C.cross_xx C.cross_yy C.cross_zz

end CoupledTriples

end

end ChemLean.Lande
