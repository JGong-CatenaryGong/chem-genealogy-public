/-
  ChemLean — Landé spin–orbit interval rule (TH-000211), definitions.

  朗德自旋–轨道能级间隔规则：定义。

  This file fixes the model of the theory card.

  * `TermData` — one Russell–Saunders term: fixed orbital and spin quantum numbers
    $L,S\ge 0$ (dimensionless real numbers, covering integer and half-integer values).
    The allowed total angular momenta are $J=|L-S|,|L-S|+1,\dots,L+S$; they are represented
    by the ladder `TermData.J n = |L-S|+n`, and `TermData.AllowedLevel n` cuts the ladder
    at $L+S$.
  * `TermData.spinOrbitEnergy` — the first-order spin–orbit energy
    $\frac A2\,[J(J+1)-L(L+1)-S(S+1)]$ without the unperturbed term energy $E_0$, where
    $A$ is the spin–orbit coefficient in joules.
  * `TermData.energyAt`, `TermData.levelEnergy` — the first-order levels
    $E_J=E_0+\frac A2\,[J(J+1)-L(L+1)-S(S+1)]$ as `Energy`, an alias for the shared
    kernel quantity type `ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.energy`;
    every energy therefore carries the SI energy dimension and is measured in joules.
  * `TermData.firstOrderPerturbation` — the same level packaged as the shared kernel
    record `ChemLean.Kernel.PerturbationInterface` with unperturbed $E_0$, first-order
    $E_1$, and $E_2=0$.
  * `OpTriple`, `CoupledTriples` — an abstract angular-momentum operator triple in an
    associative ring (for example operators on the atomic state space) and two
    componentwise commuting triples $\mathbf L$ and $\mathbf S$ with total
    $\mathbf J=\mathbf L+\mathbf S$. This is the operator setting in which the card's
    identity $2\mathbf L\cdot\mathbf S=J^2-L^2-S^2$ is proved in
    `Proofs/Operator.lean` as `ChemLean.Lande.OpTriple.two_dot_eq`.

  Theory Card: TH-000211 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import ChemLean.Kernel.Spectral
import Mathlib.Order.Monotone.Basic

namespace ChemLean.Lande

open ChemLean.Kernel

noncomputable section

/-! ### Energy quantities -/

/-- Energies of the spin–orbit model: real quantities of SI dimension energy (joules).
    The coefficient `A` and the unperturbed term energy `E0` below are real numbers in the
    same unit, so every level energy is a `Quantity Dimension.energy`. -/
abbrev Energy : Type := Quantity Dimension.energy

/-- Values of an energy difference: `(x - y).val = x.val - y.val`. -/
@[simp] theorem Energy.sub_val (x y : Energy) : (x - y).val = x.val - y.val := rfl

/-- Values of an energy sum: `(x + y).val = x.val + y.val`. -/
@[simp] theorem Energy.add_val (x y : Energy) : (x + y).val = x.val + y.val := rfl

/-! ### Angular-momentum operators -/

/-- A triple of angular-momentum components `(Jx, Jy, Jz)` in an associative ring `R`,
    representing the three components of an angular-momentum operator on the atomic state
    space. The ring is noncommutative in general, so component order matters. -/
structure OpTriple (R : Type*) where
  /-- The `x` component `Jx`. -/
  x : R
  /-- The `y` component `Jy`. -/
  y : R
  /-- The `z` component `Jz`. -/
  z : R

namespace OpTriple

variable {R : Type*} [Ring R]

/-- The Casimir contraction $J^2=J_x^2+J_y^2+J_z^2$ of a triple. -/
def sq (J : OpTriple R) : R := J.x * J.x + J.y * J.y + J.z * J.z

/-- The scalar contraction $\mathbf L\cdot\mathbf S=L_xS_x+L_yS_y+L_zS_z$ of two triples. -/
def dot (L S : OpTriple R) : R := L.x * S.x + L.y * S.y + L.z * S.z

/-- Componentwise sum $\mathbf L+\mathbf S$ of two triples. -/
def add (L S : OpTriple R) : OpTriple R :=
  ⟨L.x + S.x, L.y + S.y, L.z + S.z⟩

end OpTriple

/-- Two angular-momentum triples representing orbital ($\mathbf L$) and spin
    ($\mathbf S$) operators on independent degrees of freedom: every component of
    $\mathbf L$ commutes with every component of $\mathbf S$. The total angular momentum
    is $\mathbf J=\mathbf L+\mathbf S$ (`CoupledTriples.total`). -/
structure CoupledTriples (R : Type*) [Ring R] where
  /-- The orbital angular-momentum triple $\mathbf L$. -/
  L : OpTriple R
  /-- The spin angular-momentum triple $\mathbf S$. -/
  S : OpTriple R
  /-- `Lx * Sx = Sx * Lx`. -/
  cross_xx : L.x * S.x = S.x * L.x
  /-- `Lx * Sy = Sy * Lx`. -/
  cross_xy : L.x * S.y = S.y * L.x
  /-- `Lx * Sz = Sz * Lx`. -/
  cross_xz : L.x * S.z = S.z * L.x
  /-- `Ly * Sx = Sx * Ly`. -/
  cross_yx : L.y * S.x = S.x * L.y
  /-- `Ly * Sy = Sy * Ly`. -/
  cross_yy : L.y * S.y = S.y * L.y
  /-- `Ly * Sz = Sz * Ly`. -/
  cross_yz : L.y * S.z = S.z * L.y
  /-- `Lz * Sx = Sx * Lz`. -/
  cross_zx : L.z * S.x = S.x * L.z
  /-- `Lz * Sy = Sy * Lz`. -/
  cross_zy : L.z * S.y = S.y * L.z
  /-- `Lz * Sz = Sz * Lz`. -/
  cross_zz : L.z * S.z = S.z * L.z

namespace CoupledTriples

variable {R : Type*} [Ring R]

/-- The total angular-momentum triple $\mathbf J=\mathbf L+\mathbf S$. -/
def total (C : CoupledTriples R) : OpTriple R := C.L.add C.S

end CoupledTriples

/-! ### One Russell–Saunders term and its first-order levels -/

/-- One Russell–Saunders term with fixed orbital and spin quantum numbers
    $L,S\ge 0$. The numbers are dimensionless real quantum numbers; this covers both
    integer and half-integer values of $L$ and $S$, while `J` advances in unit steps
    from $|L-S|$ to $L+S$. -/
structure TermData where
  /-- Orbital angular-momentum quantum number $L$. -/
  L : ℝ
  /-- Spin angular-momentum quantum number $S$. -/
  S : ℝ
  /-- $L\ge 0$. -/
  hL : 0 ≤ L
  /-- $S\ge 0$. -/
  hS : 0 ≤ S

namespace TermData

/-- The smallest total angular momentum $|L-S|$ of the term. -/
def Jmin (T : TermData) : ℝ := |T.L - T.S|

/-- The largest total angular momentum $L+S$ of the term. -/
def Jmax (T : TermData) : ℝ := T.L + T.S

/-- The `n`-th allowed total angular momentum $J_n=|L-S|+n$. -/
def J (T : TermData) (n : ℕ) : ℝ := T.Jmin + (n : ℝ)

/-- Level `n` lies in the allowed range: `J_n ≤ L+S`. -/
def AllowedLevel (T : TermData) (n : ℕ) : Prop := T.J n ≤ T.Jmax

/-- The first-order spin–orbit energy of a level with total angular momentum `Jj`,
    excluding the unperturbed term energy:
    $$\frac A2\left[J(J+1)-L(L+1)-S(S+1)\right].$$
    Here `A` is the spin–orbit coefficient in joules and `Jj` is dimensionless. -/
def spinOrbitEnergy (T : TermData) (A : ℝ) (Jj : ℝ) : ℝ :=
  A / 2 * (Jj * (Jj + 1) - T.L * (T.L + 1) - T.S * (T.S + 1))

/-- The first-order level with total angular momentum `Jj`:
    $$E_J=E_0+\frac A2\left[J(J+1)-L(L+1)-S(S+1)\right].$$ -/
def energyAt (T : TermData) (A E0 : ℝ) (Jj : ℝ) : Energy :=
  ⟨E0 + T.spinOrbitEnergy A Jj⟩

/-- The `n`-th level of the term, `E_{J_n}`. -/
def levelEnergy (T : TermData) (A E0 : ℝ) (n : ℕ) : Energy :=
  T.energyAt A E0 (T.J n)

/-- The first-order level packaged as the shared kernel record
    `ChemLean.Kernel.PerturbationInterface`: unperturbed energy `E0`, first-order
    correction equal to the spin–orbit energy, and vanishing second-order term. -/
def firstOrderPerturbation (T : TermData) (A E0 : ℝ) (n : ℕ) : PerturbationInterface :=
  { E0 := E0
    E1 := T.spinOrbitEnergy A (T.J n)
    E2 := 0 }

end TermData

end

end ChemLean.Lande
