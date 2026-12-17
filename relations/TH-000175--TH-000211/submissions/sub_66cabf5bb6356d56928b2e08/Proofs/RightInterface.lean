import ChemLean.Kernel.Spectral
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
Interface copy of right theory TH-000211 (version 1, submission sub_0746a97e329164b151844b37).
Declarations and signatures are unchanged.
-/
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

/-
  ChemLean — Landé spin–orbit interval rule (TH-000211), technical lemmas.

  朗德自旋–轨道能级间隔规则：技术引理。

  Elementary properties of the `J` ladder, the scalar spin–orbit formula and the
  first-order levels:

  * ladder monotonicity and positivity: `J_succ`, `J_mono`, `Jmin_le_J`,
    `Jmin_lt_J_succ`, `J_pos`, `J_le_Jmax`;
  * the allowed range is cut at `L+S`: `AllowedLevel.mono`, `allowed_iff`;
  * the scalar form of the operator identity $2\mathbf L\cdot\mathbf S=J^2-L^2-S^2$:
    if `2 * LS = J(J+1) - L(L+1) - S(S+1)` then the spin–orbit energy equals `A * LS`
    (`spinOrbitEnergy_eq_of_two_mul`);
  * adjacent-level identities `spinOrbitEnergy_adjacent_diff` and
    `energyAt_adjacent_diff`; the discrete ladder form `levelEnergy_succ_sub`;
  * the kernel perturbation packaging `levelEnergy_eq_first_order`;
  * the sign criterion `interval_pos_iff` and strict monotonicity/antitonicity of the
    level ladder for positive/negative `A`.

  Theory Card: TH-000211 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace ChemLean.Lande

open ChemLean.Kernel

noncomputable section

namespace TermData

variable (T : TermData)

/-! ### The ladder of allowed total angular momenta -/

/-- The ladder advances by one unit: $J_{n+1}=J_n+1$. -/
theorem J_succ (n : ℕ) : T.J (n + 1) = T.J n + 1 := by
  simp only [J, Nat.cast_add, Nat.cast_one]
  ring

/-- The ladder `J n` is monotone in `n`. -/
theorem J_mono : Monotone T.J := by
  intro n m h
  simp only [J]
  have h' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h
  linarith

/-- $|L-S|\le J_n$. -/
theorem Jmin_le_J (n : ℕ) : T.Jmin ≤ T.J n := by
  simp only [J]
  exact le_add_of_nonneg_right (Nat.cast_nonneg n)

/-- The strict inequality $|L-S|<J_{n+1}$: every adjacent upper level has
    $J>|L-S|$, as required by the card. -/
theorem Jmin_lt_J_succ (n : ℕ) : T.Jmin < T.J (n + 1) := by
  simp only [J, Nat.cast_add, Nat.cast_one]
  linarith

/-- `J_{n+1} > 0`, so every adjacent interval has a nonzero larger quantum number. -/
theorem J_pos (n : ℕ) : 0 < T.J (n + 1) :=
  lt_of_le_of_lt (abs_nonneg _) (T.Jmin_lt_J_succ n)

/-- An allowed level has $J_n\le L+S$. -/
theorem J_le_Jmax {n : ℕ} (h : T.AllowedLevel n) : T.J n ≤ T.Jmax := h

/-- If level `m` is allowed, every lower level `n ≤ m` is allowed. -/
theorem AllowedLevel.mono {n m : ℕ} (h : n ≤ m) (hm : T.AllowedLevel m) :
    T.AllowedLevel n :=
  le_trans (T.J_mono h) hm

/-- The allowed range is exactly $0\le n\le 2\min(L,S)$:
    `J_n ≤ L+S` iff `n ≤ 2 min L S`. -/
theorem allowed_iff (n : ℕ) : T.AllowedLevel n ↔ (n : ℝ) ≤ 2 * min T.L T.S := by
  have h : T.Jmax - T.Jmin = 2 * min T.L T.S := by
    simp only [Jmax, Jmin]
    rcases le_total T.L T.S with h | h
    · rw [abs_of_nonpos (by linarith), min_eq_left h]
      ring
    · rw [abs_of_nonneg (by linarith), min_eq_right h]
      ring
  simp only [AllowedLevel, J]
  constructor
  · intro hn
    linarith
  · intro hn
    linarith

/-! ### From the operator identity to the scalar formula -/

/-- Scalar form of $2\mathbf L\cdot\mathbf S=J^2-L^2-S^2$: if the eigenvalue `LS` of
    $\mathbf L\cdot\mathbf S$ satisfies
    `2 * LS = J(J+1) - L(L+1) - S(S+1)`, then the first-order spin–orbit energy
    $\frac A2[J(J+1)-L(L+1)-S(S+1)]$ equals `A * LS`. -/
theorem spinOrbitEnergy_eq_of_two_mul (A LS Jj : ℝ)
    (h : 2 * LS = Jj * (Jj + 1) - T.L * (T.L + 1) - T.S * (T.S + 1)) :
    T.spinOrbitEnergy A Jj = A * LS := by
  have h' : Jj * (Jj + 1) - T.L * (T.L + 1) - T.S * (T.S + 1) = 2 * LS := by
    linarith
  simp only [spinOrbitEnergy, h']
  ring

/-- The card's adjacent-level identity in scalar form:
    $E_J-E_{J-1}=A\,J$ for the spin–orbit part. -/
theorem spinOrbitEnergy_adjacent_diff (A Jj : ℝ) :
    T.spinOrbitEnergy A Jj - T.spinOrbitEnergy A (Jj - 1) = A * Jj := by
  simp only [spinOrbitEnergy]
  ring

/-- Adjacent-level identity for the full first-order levels, for real `J`:
    $E_J-E_{J-1}=A\,J$. -/
theorem energyAt_adjacent_diff (A E0 Jj : ℝ) :
    T.energyAt A E0 Jj - T.energyAt A E0 (Jj - 1) = ⟨A * Jj⟩ := by
  ext
  simp only [energyAt, spinOrbitEnergy, Energy.sub_val]
  ring

/-- Adjacent-level identity on the discrete ladder:
    $E_{J_{n+1}}-E_{J_n}=A\,J_{n+1}$. -/
theorem levelEnergy_succ_sub (A E0 : ℝ) (n : ℕ) :
    T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n = ⟨A * T.J (n + 1)⟩ := by
  have hJ : T.J (n + 1) - 1 = T.J n := by
    rw [J_succ]
    ring
  calc
    T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n
        = T.energyAt A E0 (T.J (n + 1)) - T.energyAt A E0 (T.J (n + 1) - 1) := by
          rw [levelEnergy, levelEnergy, ← hJ]
    _ = ⟨A * T.J (n + 1)⟩ := T.energyAt_adjacent_diff A E0 (T.J (n + 1))

/-- The first-order level coincides with the kernel perturbation record evaluated at
    coupling parameter `1`, with vanishing second-order term. -/
theorem levelEnergy_eq_first_order (A E0 : ℝ) (n : ℕ) :
    T.levelEnergy A E0 n = ⟨(T.firstOrderPerturbation A E0 n).approxEnergy 1⟩ := by
  simp [levelEnergy, energyAt, spinOrbitEnergy, firstOrderPerturbation,
    PerturbationInterface.approxEnergy]

/-! ### Sign, ordering and monotonicity -/

/-- The sign of an adjacent interval is the sign of `A`, because the larger quantum
    number `J_{n+1}` is positive. -/
theorem interval_pos_iff (A E0 : ℝ) (n : ℕ) :
    0 < (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val ↔ 0 < A := by
  rw [T.levelEnergy_succ_sub]
  change 0 < A * T.J (n + 1) ↔ 0 < A
  constructor
  · intro h
    by_contra hA
    have hA' : A ≤ 0 := le_of_not_gt hA
    nlinarith [T.J_pos n]
  · intro hA
    exact mul_pos hA (T.J_pos n)

/-- For `A > 0` the level ladder is strictly increasing. -/
theorem levelEnergy_strictMono (A E0 : ℝ) (hA : 0 < A) :
    StrictMono fun n => (T.levelEnergy A E0 n).val := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact sub_pos.mp ((T.interval_pos_iff A E0 n).mpr hA)

/-- For `A < 0` the level ladder is strictly decreasing. -/
theorem levelEnergy_strictAnti (A E0 : ℝ) (hA : A < 0) :
    StrictAnti fun n => (T.levelEnergy A E0 n).val := by
  apply strictAnti_nat_of_succ_lt
  intro n
  have h : (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val < 0 := by
    rw [T.levelEnergy_succ_sub]
    change (A * T.J (n + 1) : ℝ) < 0
    exact mul_neg_of_neg_of_pos hA (T.J_pos n)
  exact sub_neg.mp h

end TermData

end

end ChemLean.Lande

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

/-
  ChemLean — Landé spin–orbit interval rule (TH-000211), card-facing results.

  朗德自旋–轨道能级间隔规则：理论卡面向结果。

  The model is fixed in `Definitions.lean`: one Russell–Saunders term `T : TermData`
  with fixed quantum numbers $L,S\ge 0$, allowed total angular momenta
  $J_n=|L-S|+n$ with `T.AllowedLevel n` (i.e. $J_n\le L+S$), spin–orbit coefficient
  $A$ in joules, unperturbed term energy $E_0$ in joules, and first-order levels
  $$E_{J}=E_0+\frac A2\left[J(J+1)-L(L+1)-S(S+1)\right].$$

  Main results:

  * `lande_interval_rule` — primary theorem: for every adjacent allowed pair with
    $J_{n+1}>|L-S|$, $E_{J_{n+1}}-E_{J_n}=A\,J_{n+1}$.
  * `lande_interval_rule_real` — the same identity in the card's real-`J` form
    $E_J-E_{J-1}=A\,J$.
  * `lande_second_difference` — consecutive splittings differ by `A`, so the splittings
    form an arithmetic progression.
  * `lande_interval_ratio`, `lande_intervals_proportional` — adjacent splittings are
    proportional to the larger $J$: their ratio is `J_{n+2}/J_{n+1}`.
  * `lande_splitting_recovers_A` — any adjacent splitting determines `A` as
    $(E_{J_{n+1}}-E_{J_n})/J_{n+1}$.
  * `lande_interval_pos_iff`, `lande_monotone_of_pos`, `lande_antitone_of_neg`,
    `lande_order_reversal` — the sign of `A` fixes the sign of every splitting; changing
    the sign of `A` reverses the level order.
  * `lande_level_difference` — level differences are independent of $L,S$ and $E_0$ and
    depend only on $A$ and the two $J$ values.
  * `lande_E0_shift`, `lande_interval_linear_in_A` — common shift of all levels by `E0`
    and linear scaling of splittings by `A`.
  * `lande_allowed_iff` — the allowed ladder is exactly $0\le n\le 2\min(L,S)$.
  * `lande_spin_orbit_energy_from_operator` — if the eigenvalue `LS` of
    $\mathbf L\cdot\mathbf S$ satisfies
    $2\,LS=J(J+1)-L(L+1)-S(S+1)$, then the first-order energy is `A * LS`; this is the
    scalar bridge from the operator identity proved in `Proofs/Operator.lean`.
  * `lande_levelEnergy_eq_first_order` — the level is the shared kernel perturbation
    record with $E_2=0$.

  Theory Card: TH-000211 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace ChemLean.Lande

open ChemLean.Kernel

noncomputable section

/-! ### The interval rule -/

/-- Primary theorem: within one Russell–Saunders term, for every adjacent allowed pair
    with larger quantum number $J_{n+1}>|L-S|$,
    $$E_{J_{n+1}}-E_{J_n}=A\,J_{n+1}.$$
    The hypothesis `hallow` records that the upper level belongs to the allowed range
    $J=|L-S|,\dots,L+S$; the lower level is then allowed as well. -/
theorem lande_interval_rule (T : TermData) (A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 1)) :
    T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n = ⟨A * T.J (n + 1)⟩ := by
  have _hprev : T.AllowedLevel n := TermData.AllowedLevel.mono T (Nat.le_succ n) hallow
  exact T.levelEnergy_succ_sub A E0 n

/-- The card's real-`J` form of the interval rule:
    $E_J-E_{J-1}=A\,J$. -/
theorem lande_interval_rule_real (T : TermData) (A E0 Jj : ℝ) :
    T.energyAt A E0 Jj - T.energyAt A E0 (Jj - 1) = ⟨A * Jj⟩ :=
  T.energyAt_adjacent_diff A E0 Jj

/-- Consecutive splittings differ by `A`:
    $(E_{J_{n+2}}-E_{J_{n+1}})-(E_{J_{n+1}}-E_{J_n})=A.$ -/
theorem lande_second_difference (T : TermData) (A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 2)) :
    (T.levelEnergy A E0 (n + 2) - T.levelEnergy A E0 (n + 1)) -
        (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n) = ⟨A⟩ := by
  have h1 : T.AllowedLevel (n + 1) := TermData.AllowedLevel.mono T (Nat.le_succ (n + 1)) hallow
  have _h0 : T.AllowedLevel n := TermData.AllowedLevel.mono T (Nat.le_succ n) h1
  rw [lande_interval_rule T A E0 (n + 1) hallow, lande_interval_rule T A E0 n h1]
  ext
  simp only [TermData.J, Nat.cast_add, Nat.cast_one, Energy.sub_val]
  ring

/-- Adjacent splittings are proportional to the larger $J$: for `A ≠ 0`,
    $$\frac{E_{J_{n+1}}-E_{J_n}}{E_{J_{m+1}}-E_{J_m}}
      =\frac{J_{n+1}}{J_{m+1}}.$$ -/
theorem lande_interval_ratio (T : TermData) (A E0 : ℝ) (n m : ℕ)
    (hallow_n : T.AllowedLevel (n + 1)) (hallow_m : T.AllowedLevel (m + 1))
    (hA : A ≠ 0) :
    (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val /
        (T.levelEnergy A E0 (m + 1) - T.levelEnergy A E0 m).val =
      T.J (n + 1) / T.J (m + 1) := by
  have _hn : T.AllowedLevel (n + 1) := hallow_n
  have _hm : T.AllowedLevel (m + 1) := hallow_m
  rw [T.levelEnergy_succ_sub, T.levelEnergy_succ_sub]
  change (A * T.J (n + 1)) / (A * T.J (m + 1)) =
    T.J (n + 1) / T.J (m + 1)
  field_simp [hA]

/-- Cross-multiplied form of the interval rule:
    $J_{n+1}\,(E_{J_{n+2}}-E_{J_{n+1}})=J_{n+2}\,(E_{J_{n+1}}-E_{J_n}).$ -/
theorem lande_intervals_proportional (T : TermData) (A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 2)) :
    T.J (n + 1) * (T.levelEnergy A E0 (n + 2) - T.levelEnergy A E0 (n + 1)).val =
      T.J (n + 2) * (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val := by
  have h1 : T.AllowedLevel (n + 1) := TermData.AllowedLevel.mono T (Nat.le_succ (n + 1)) hallow
  have _h0 : T.AllowedLevel n := TermData.AllowedLevel.mono T (Nat.le_succ n) h1
  rw [T.levelEnergy_succ_sub, T.levelEnergy_succ_sub]
  change T.J (n + 1) * (A * T.J (n + 2)) =
    T.J (n + 2) * (A * T.J (n + 1))
  ring

/-- Any adjacent splitting determines the coefficient:
    $A=(E_{J_{n+1}}-E_{J_n})/J_{n+1}$. -/
theorem lande_splitting_recovers_A (T : TermData) (A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 1)) :
    (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val / T.J (n + 1) = A := by
  have _h : T.AllowedLevel (n + 1) := hallow
  rw [T.levelEnergy_succ_sub]
  change (A * T.J (n + 1)) / T.J (n + 1) = A
  field_simp [(T.J_pos n).ne']

/-! ### Sign and ordering -/

/-- The sign of an adjacent splitting equals the sign of `A`. -/
theorem lande_interval_pos_iff (T : TermData) (A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 1)) :
    0 < (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val ↔ 0 < A := by
  have _h : T.AllowedLevel (n + 1) := hallow
  exact T.interval_pos_iff A E0 n

/-- For `A > 0` the level ladder is strictly increasing on the allowed range. -/
theorem lande_monotone_of_pos (T : TermData) (A E0 : ℝ) (hA : 0 < A) :
    StrictMonoOn (fun n => (T.levelEnergy A E0 n).val) {n | T.AllowedLevel n} :=
  (T.levelEnergy_strictMono A E0 hA).strictMonoOn _

/-- For `A < 0` the level ladder is strictly decreasing on the allowed range. -/
theorem lande_antitone_of_neg (T : TermData) (A E0 : ℝ) (hA : A < 0) :
    StrictAntiOn (fun n => (T.levelEnergy A E0 n).val) {n | T.AllowedLevel n} :=
  (T.levelEnergy_strictAnti A E0 hA).strictAntiOn _

/-- Changing the sign of `A` reverses the order of an adjacent pair: if `A > 0 > B`,
    then the `B`-levels decrease while the `A`-levels increase. -/
theorem lande_order_reversal (T : TermData) (A B E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 1)) (hA : 0 < A) (hB : B < 0) :
    (T.levelEnergy B E0 (n + 1)).val < (T.levelEnergy B E0 n).val ∧
      (T.levelEnergy A E0 n).val < (T.levelEnergy A E0 (n + 1)).val := by
  have _h : T.AllowedLevel (n + 1) := hallow
  constructor
  · have h : (T.levelEnergy B E0 (n + 1) - T.levelEnergy B E0 n).val < 0 := by
      rw [T.levelEnergy_succ_sub]
      change (B * T.J (n + 1) : ℝ) < 0
      exact mul_neg_of_neg_of_pos hB (T.J_pos n)
    exact sub_neg.mp h
  · exact sub_pos.mp ((T.interval_pos_iff A E0 n).mpr hA)

/-! ### Independence of the term quantum numbers and the unperturbed energy -/

/-- Level differences depend only on `A` and the two total angular momenta; the term
    quantum numbers $L,S$ cancel:
    $$E_{J_n}-E_{J_m}=\frac A2\left[J_n(J_n+1)-J_m(J_m+1)\right].$$ -/
theorem lande_level_difference (T : TermData) (A E0 : ℝ) (n m : ℕ)
    (hallow_n : T.AllowedLevel n) (hallow_m : T.AllowedLevel m) :
    (T.levelEnergy A E0 n - T.levelEnergy A E0 m).val =
      A / 2 * (T.J n * (T.J n + 1) - T.J m * (T.J m + 1)) := by
  have _hn : T.AllowedLevel n := hallow_n
  have _hm : T.AllowedLevel m := hallow_m
  simp only [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy,
    Energy.sub_val]
  ring

/-- Shifting the unperturbed term energy shifts every level by the same amount:
    all splittings are unchanged. -/
theorem lande_E0_shift (T : TermData) (A E0 E0' : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel n) :
    (T.levelEnergy A E0' n - T.levelEnergy A E0 n).val = E0' - E0 := by
  have _h : T.AllowedLevel n := hallow
  simp [TermData.levelEnergy, TermData.energyAt, Energy.sub_val]

/-- Splittings scale linearly with the spin–orbit coefficient; the unperturbed term
    energy cancels. -/
theorem lande_interval_linear_in_A (T : TermData) (c A E0 : ℝ) (n : ℕ)
    (hallow : T.AllowedLevel (n + 1)) :
    (T.levelEnergy (c * A) E0 (n + 1) - T.levelEnergy (c * A) E0 n).val =
      c * (T.levelEnergy A E0 (n + 1) - T.levelEnergy A E0 n).val := by
  have _h : T.AllowedLevel (n + 1) := hallow
  rw [T.levelEnergy_succ_sub, T.levelEnergy_succ_sub]
  change (c * A) * T.J (n + 1) = c * (A * T.J (n + 1))
  ring

/-! ### Allowed range and the scalar bridge from the operator identity -/

/-- The allowed total angular momenta are exactly $J_n=|L-S|+n$ with
    $0\le n\le 2\min(L,S)$, i.e. $J=|L-S|,\dots,L+S$. -/
theorem lande_allowed_iff (T : TermData) (n : ℕ) :
    T.AllowedLevel n ↔ (n : ℝ) ≤ 2 * min T.L T.S :=
  T.allowed_iff n

/-- Scalar bridge from $2\mathbf L\cdot\mathbf S=J^2-L^2-S^2$: if the eigenvalue `LS`
    of $\mathbf L\cdot\mathbf S$ satisfies
    $2\,LS=J(J+1)-L(L+1)-S(S+1)$, then the first-order spin–orbit energy is `A * LS`. -/
theorem lande_spin_orbit_energy_from_operator (T : TermData) (A LS Jj : ℝ)
    (h : 2 * LS = Jj * (Jj + 1) - T.L * (T.L + 1) - T.S * (T.S + 1)) :
    T.spinOrbitEnergy A Jj = A * LS :=
  T.spinOrbitEnergy_eq_of_two_mul A LS Jj h

/-- The first-order level is the shared kernel perturbation record evaluated at coupling
    parameter `1`, with vanishing second-order term. -/
theorem lande_levelEnergy_eq_first_order (T : TermData) (A E0 : ℝ) (n : ℕ) :
    T.levelEnergy A E0 n = ⟨(T.firstOrderPerturbation A E0 n).approxEnergy 1⟩ :=
  T.levelEnergy_eq_first_order A E0 n

end

end ChemLean.Lande

/-
  ChemLean — Landé spin–orbit interval rule (TH-000211), concrete checks.

  朗德自旋–轨道能级间隔规则：具体非平凡性检查。

  The checks are deliberately concrete and independent of the general proofs:

  * carbon $^3P$ ($L=1$, $S=1$, allowed $J=0,1,2$): with $A=1$ J and $E_0=0$ the levels
    are $-2,-1,1$ J, so the splittings are $1$ J and $2$ J, i.e. $A\,J$ with
    $J=1,2$; their ratio is $2=J_2/J_1$;
  * a half-integer term $L=2$, $S=1/2$ with $A=-3/2$ J: the allowed $J$ values are
    $3/2,5/2,\dots$ and the first splitting is $-15/4$ J $=A\cdot 5/2$;
  * negative coupling $A=-1$ J reverses the order of the carbon levels;
  * vanishing coupling $A=0$ makes all levels degenerate;
  * an added $C J^2$ term (standing in for corrections beyond first order) destroys the
    proportionality of adjacent splittings, so the interval law is not a formal tautology;
  * the operator identity is instantiated on non-diagonal, non-commuting $2\times2$
    rational matrices that commute with one another, and a second matrix pair shows that
    dropping the commutation hypothesis makes the identity fail.

  Theory Card: TH-000211 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

namespace ChemLean.Lande.Examples

open ChemLean.Kernel

noncomputable section

/-! ### Carbon $^3P$: $L=1$, $S=1$, $J=0,1,2$ -/

/-- The carbon $^3P$ term with $L=1$ and $S=1$. -/
def carbon3P : TermData := ⟨1, 1, by norm_num, by norm_num⟩

/-- The three allowed levels of $^3P$ with $A=1$ J and $E_0=0$: $-2,-1,1$ J. -/
theorem carbon3P_levels :
    (carbon3P.levelEnergy 1 0 0).val = -2 ∧
      (carbon3P.levelEnergy 1 0 1).val = -1 ∧
        (carbon3P.levelEnergy 1 0 2).val = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy,
      TermData.J, TermData.Jmin, carbon3P]

/-- The adjacent splittings of $^3P$ are $1$ J and $2$ J, proportional to $J=1,2$. -/
theorem carbon3P_interval :
    (carbon3P.levelEnergy 1 0 1 - carbon3P.levelEnergy 1 0 0).val = 1 ∧
      (carbon3P.levelEnergy 1 0 2 - carbon3P.levelEnergy 1 0 1).val = 2 := by
  constructor <;>
    norm_num [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy,
      TermData.J, TermData.Jmin, carbon3P, Energy.sub_val]

/-- The ratio of the two carbon splittings is $2=J_2/J_1$. -/
theorem carbon3P_ratio :
    (carbon3P.levelEnergy 1 0 2 - carbon3P.levelEnergy 1 0 1).val /
        (carbon3P.levelEnergy 1 0 1 - carbon3P.levelEnergy 1 0 0).val =
      carbon3P.J 2 / carbon3P.J 1 := by
  norm_num [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy,
    TermData.J, TermData.Jmin, carbon3P, Energy.sub_val]

/-- The allowed levels of $^3P$ are exactly $n=0,1,2$; level $n=3$ is outside $L+S=2$. -/
theorem carbon3P_allowed :
    carbon3P.AllowedLevel 0 ∧ carbon3P.AllowedLevel 1 ∧ carbon3P.AllowedLevel 2 ∧
      ¬ carbon3P.AllowedLevel 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [TermData.AllowedLevel, TermData.J, TermData.Jmin, TermData.Jmax, carbon3P]

/-- With $A=-1$ J the order of the carbon levels is reversed. -/
theorem carbon3P_negative :
    (carbon3P.levelEnergy (-1) 0 1).val < (carbon3P.levelEnergy (-1) 0 0).val ∧
      (carbon3P.levelEnergy (-1) 0 2).val < (carbon3P.levelEnergy (-1) 0 1).val := by
  constructor <;>
    norm_num [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy,
      TermData.J, TermData.Jmin, carbon3P]

/-! ### A half-integer spin term: $L=2$, $S=1/2$ -/

/-- A term with $L=2$ and $S=1/2$; the allowed $J$ values start at $3/2$. -/
def halfIntegerTerm : TermData := ⟨2, 1/2, by norm_num, by norm_num⟩

/-- The first half-integer splitting with $A=-3/2$ J is $-15/4$ J $=A\cdot(5/2)$. -/
theorem halfInteger_interval :
    halfIntegerTerm.Jmin = 3 / 2 ∧ halfIntegerTerm.J 0 = 3 / 2 ∧
      halfIntegerTerm.J 1 = 5 / 2 ∧
        (halfIntegerTerm.levelEnergy (-3 / 2) 0 1 -
            halfIntegerTerm.levelEnergy (-3 / 2) 0 0).val = -15 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [TermData.Jmin, TermData.J, TermData.levelEnergy, TermData.energyAt,
      TermData.spinOrbitEnergy, halfIntegerTerm, Energy.sub_val]

/-- Zero coupling makes all levels of a term degenerate. -/
theorem zero_coupling_degenerate (T : TermData) (_E0 : ℝ) (n : ℕ) :
    T.levelEnergy 0 _E0 n = T.levelEnergy 0 _E0 0 := by
  ext
  simp [TermData.levelEnergy, TermData.energyAt, TermData.spinOrbitEnergy]

/-! ### A higher-order correction breaks the proportionality -/

/-- An energy model with an added quadratic term $C J^2$, standing in for corrections
    beyond the first-order spin–orbit model. -/
def quadraticEnergy (T : TermData) (A _E0 C Jj : ℝ) : ℝ :=
  T.spinOrbitEnergy A Jj + C * Jj ^ 2

/-- For carbon $^3P$ with $A=1$ J, $E_0=0$ and $C=1$ J the splittings are $2$ J and
    $5$ J; their ratio $5/2$ differs from $J_2/J_1=2$, so the added quadratic term
    breaks the interval rule. -/
theorem quadratic_breaks_rule :
    let f : ℕ → ℝ := fun n => quadraticEnergy carbon3P 1 0 1 (carbon3P.J n)
    f 1 - f 0 = 2 ∧ f 2 - f 1 = 5 ∧
      (f 2 - f 1) / (f 1 - f 0) ≠ carbon3P.J 2 / carbon3P.J 1 := by
  norm_num [quadraticEnergy, TermData.spinOrbitEnergy, TermData.J, TermData.Jmin,
    carbon3P]

/-! ### Operator identity on concrete matrices -/

/-- A unipotent upper-triangular matrix used to build a commuting family of non-diagonal
    matrices. -/
def matB : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1; 0, 1]

/-- `matB ^ 2`. -/
def matB2 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 2; 0, 1]

/-- `matB ^ 3`. -/
def matB3 : Matrix (Fin 2) (Fin 2) ℚ := !![1, 3; 0, 1]

/-- An orbital triple made of powers of `matB`. -/
def Lwitness : OpTriple (Matrix (Fin 2) (Fin 2) ℚ) := ⟨matB, matB2, matB3⟩

/-- A spin triple made of powers of `matB`; all components commute with those of
    `Lwitness`. -/
def Switness : OpTriple (Matrix (Fin 2) (Fin 2) ℚ) := ⟨matB3, matB, matB2⟩

theorem Lwitness_cross_xx : Lwitness.x * Switness.x = Switness.x * Lwitness.x := by
  simp only [Lwitness, Switness, matB, matB3]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem Lwitness_cross_yy : Lwitness.y * Switness.y = Switness.y * Lwitness.y := by
  simp only [Lwitness, Switness, matB, matB2]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem Lwitness_cross_zz : Lwitness.z * Switness.z = Switness.z * Lwitness.z := by
  simp only [Lwitness, Switness, matB2, matB3]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The abstract identity $2\mathbf L\cdot\mathbf S=J^2-L^2-S^2$ holds for the concrete
    non-diagonal commuting matrix triples. -/
theorem matrix_witness :
    2 * OpTriple.dot Lwitness Switness =
      OpTriple.sq (OpTriple.add Lwitness Switness) - OpTriple.sq Lwitness -
        OpTriple.sq Switness :=
  OpTriple.two_dot_eq Lwitness Switness Lwitness_cross_xx Lwitness_cross_yy
    Lwitness_cross_zz

/-- The elementary matrix $E_{01}$. -/
def matA0 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 1; 0, 0]

/-- The elementary matrix $E_{10}$. -/
def matB0 : Matrix (Fin 2) (Fin 2) ℚ := !![0, 0; 1, 0]

/-- A triple with only the `x` component nonzero. -/
def Lbad : OpTriple (Matrix (Fin 2) (Fin 2) ℚ) := ⟨matA0, 0, 0⟩

/-- A triple with only the `x` component nonzero, chosen not to commute with `Lbad`. -/
def Sbad : OpTriple (Matrix (Fin 2) (Fin 2) ℚ) := ⟨matB0, 0, 0⟩

/-- Without the componentwise commutation hypothesis the identity fails: for
    $E_{01}$ and $E_{10}$ the left side is $2E_{00}$ while the right side is the
    identity matrix. -/
theorem cross_comm_needed :
    2 * OpTriple.dot Lbad Sbad ≠
      OpTriple.sq (OpTriple.add Lbad Sbad) - OpTriple.sq Lbad - OpTriple.sq Sbad := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M 1 1) h
  norm_num [OpTriple.dot, OpTriple.sq, OpTriple.add, Lbad, Sbad, matA0, matB0,
    Matrix.mul_apply] at h11

end

end ChemLean.Lande.Examples

/-
  ChemLean — Landé spin–orbit interval rule (TH-000211), proof modules.

  朗德自旋–轨道能级间隔规则：证明模块汇总。

  `Proofs.Basic` contains the ladder and interval lemmas over the definitions;
  `Proofs.Operator` proves the abstract operator identity
  $2\mathbf L\cdot\mathbf S=J^2-L^2-S^2$; `Proofs.Examples` contains concrete
  numeric and matrix checks.

  Theory Card: TH-000211 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

/-
  ChemLean — Landé spin–orbit interval rule (TH-000211).

  朗德自旋–轨道能级间隔规则。

  Landé's interval rule states that within one Russell–Saunders term the separation of
  adjacent fine-structure levels is proportional to the larger total angular momentum:

      E_{J} - E_{J-1} = A J.

  The card derives it from the first-order spin–orbit perturbation
  $H_{SO}=A\,\mathbf L\cdot\mathbf S$ in the coupled angular-momentum basis
  $\mathbf J=\mathbf L+\mathbf S$, using
  $2\,\mathbf L\cdot\mathbf S=J^2-L^2-S^2$, which yields
  $$E_J=E_0+\frac A2\left[J(J+1)-L(L+1)-S(S+1)\right].$$

  Model (`Definitions.lean`): a `ChemLean.Lande.TermData` is one Russell–Saunders term
  with fixed $L,S\ge 0$; the allowed total angular momenta are
  $J_n=|L-S|+n$ with `AllowedLevel` ($J_n\le L+S$). The spin–orbit coefficient `A` and
  the unperturbed term energy `E0` are real numbers in joules, and levels are
  `ChemLean.Kernel.Quantity ChemLean.Kernel.Dimension.energy`, so all energies carry the
  SI energy dimension. The first-order level is also packaged as the shared kernel
  record `ChemLean.Kernel.PerturbationInterface` with vanishing second-order term.

  Main results (`Statements.lean`):

  * `ChemLean.Lande.lande_interval_rule` — primary theorem: for every adjacent allowed
    pair with $J_{n+1}>|L-S|$, $E_{J_{n+1}}-E_{J_n}=A\,J_{n+1}$; the real-`J` form
    $E_J-E_{J-1}=A\,J$ is `lande_interval_rule_real`;
  * `lande_second_difference` — consecutive splittings differ by `A`;
  * `lande_interval_ratio`, `lande_intervals_proportional` — splittings are proportional
    to the larger $J$;
  * `lande_splitting_recovers_A` — an adjacent splitting determines `A`;
  * `lande_interval_pos_iff`, `lande_monotone_of_pos`, `lande_antitone_of_neg`,
    `lande_order_reversal` — the sign of `A` fixes the sign of the splittings and
    reverses the level order when `A` changes sign;
  * `lande_level_difference` — level differences are independent of $L,S,E_0$;
  * `lande_E0_shift`, `lande_interval_linear_in_A` — shift and scaling behaviour;
  * `lande_allowed_iff` — the allowed ladder is $J=|L-S|,\dots,L+S$;
  * `lande_spin_orbit_energy_from_operator` — scalar bridge from
    $2\,\mathbf L\cdot\mathbf S=J^2-L^2-S^2$ to the energy formula;
  * `lande_levelEnergy_eq_first_order` — agreement with the kernel perturbation record.

  Operator identity (`Proofs/Operator.lean`): `ChemLean.Lande.OpTriple.two_dot_eq` and
  `ChemLean.Lande.CoupledTriples.two_dot_eq` prove
  $2\,\mathbf L\cdot\mathbf S=J^2-L^2-S^2$ in an associative ring for two componentwise
  commuting angular-momentum triples.

  Concrete non-triviality checks (`Proofs/Examples.lean`): carbon $^3P$ levels and
  splittings; a half-integer-spin term; negative and zero coupling; a quadratic
  correction that breaks proportionality; a non-diagonal commuting matrix witness for
  the operator identity and a non-commuting matrix counter-model showing that the
  commutation hypothesis is necessary.

  Theory Card: TH-000211 v1, discipline v2.
  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/

/-! ### Audit of the main declarations -/

#print axioms ChemLean.Lande.lande_interval_rule
#print axioms ChemLean.Lande.lande_interval_rule_real
#print axioms ChemLean.Lande.lande_second_difference
#print axioms ChemLean.Lande.lande_interval_ratio
#print axioms ChemLean.Lande.lande_intervals_proportional
#print axioms ChemLean.Lande.lande_splitting_recovers_A
#print axioms ChemLean.Lande.lande_order_reversal
#print axioms ChemLean.Lande.lande_level_difference
#print axioms ChemLean.Lande.lande_spin_orbit_energy_from_operator
#print axioms ChemLean.Lande.OpTriple.two_dot_eq
#print axioms ChemLean.Lande.CoupledTriples.two_dot_eq
#print axioms ChemLean.Lande.Examples.matrix_witness
#print axioms ChemLean.Lande.Examples.cross_comm_needed
