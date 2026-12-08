/-
  TH-000159 — Pauli Exclusion Principle
  Definitions module.

  This module fixes the formal model of the theory card.

  * `Spin` is the two-valued electron spin (`up`, `down`); `Spin.opposite`
    exchanges the two values.
  * `SpinOrbital α = α × Spin` is a complete single-particle state: a spatial
    orbital together with a spin.  The four quantum numbers `(n, l, m_l, m_s)`
    are exactly the data of `SpinOrbital` for `α` the set of spatial orbitals
    `(n, l, m_l)`.
  * `SubshellSpatial l = Fin (2*l+1)` indexes the `2*l+1` values
    `m_l = -l, -l+1, ..., l` of a subshell with angular-momentum quantum number
    `l`; `mlOf` is the map to the integer magnetic quantum number
    `m_l = i - l`.
  * `ShellSpatial n = Σ l : Fin n, Fin (2*l+1)` is the set of spatial orbitals
    `(l, m_l)` of the shell with principal quantum number `n`, and
    `ShellSpinOrbital n = ShellSpatial n × Spin` is the set of its complete
    single-particle states.
  * `FourQuantumNumbers` collects `(n, l, m_l, m_s)`, and
    `shellQuantumNumbers` extracts them from a shell spin-orbital.  It is
    injective (`shellQuantumNumbers_injective`), so "two electrons have the
    same four quantum numbers" is literally "two electrons occupy the same
    spin-orbital".  `AllSpinOrbital = Σ n, ShellSpinOrbital n` is the union
    over all shells, with `allQuantumNumbers` and its injectivity
    (`allQuantumNumbers_injective`) for the card's "in an atom or molecule"
    statement.
  * `IsFermionic Ψ` is fermionic antisymmetry: exchanging the spin-orbitals of
    two distinct electrons flips the sign of the amplitude.  A Slater
    determinant is such an amplitude (`slaterDet_isFermionic` in `Proofs.lean`).
  * `electronsIn v a` is the set of electrons occupying the spatial orbital
    `a` in the configuration `v`, and `occupancy v a` its cardinality.
  * `slaterDet ψ v` is the Slater determinant of the one-particle states `ψ`
    evaluated at the configuration `v`.

  There is no dimensional quantity in this theory: the quantum numbers are
  dimensionless integers and the capacities are pure counts.  The amplitude is
  taken real-valued here (`ℝ`); the vanishing theorem is proved for an
  arbitrary field of characteristic zero, so complex amplitudes are covered by
  the same argument.

  理论卡 TH-000159 —— Pauli 不相容原理，定义模块。

  本模块固定理论卡的形式化模型。

  * `Spin` 是二值电子自旋（`up`、`down`）；`Spin.opposite` 交换两个取值。
  * `SpinOrbital α = α × Spin` 是完全单粒子态：空间轨道加自旋。四个量子数
    `(n, l, m_l, m_s)` 恰好是 `SpinOrbital` 的数据，其中 `α` 是空间轨道
    `(n, l, m_l)` 的集合。
  * `SubshellSpatial l = Fin (2*l+1)` 标号角动量量子数为 `l` 的亚层中
    `m_l = -l, -l+1, ..., l` 这 `2*l+1` 个取值；`mlOf` 给出整数磁量子数
    `m_l = i - l`。
  * `ShellSpatial n = Σ l : Fin n, Fin (2*l+1)` 是主量子数为 `n` 的壳层的
    空间轨道 `(l, m_l)` 的集合，`ShellSpinOrbital n = ShellSpatial n × Spin`
    是其完全单粒子态的集合。
  * `FourQuantumNumbers` 汇集 `(n, l, m_l, m_s)`，`shellQuantumNumbers` 从壳层
    自旋轨道中取出这四个量子数。它是单射（`shellQuantumNumbers_injective`），
    因此“两个电子具有完全相同的四个量子数”就是“两个电子占据同一个自旋轨道”。
    `AllSpinOrbital = Σ n, ShellSpinOrbital n` 是全部壳层的并，配合
    `allQuantumNumbers` 及其单射性（`allQuantumNumbers_injective`）对应卡片
    “原子或分子中”的表述。
  * `IsFermionic Ψ` 是费米子反对称性：交换两个不同电子的自旋轨道使振幅变号。
    Slater 行列式就是这样的振幅（见 `Proofs.lean` 中的
    `slaterDet_isFermionic`）。
  * `electronsIn v a` 是组态 `v` 中占据空间轨道 `a` 的电子集合，
    `occupancy v a` 是它的基数。
  * `slaterDet ψ v` 是单粒子态族 `ψ` 在组态 `v` 处的 Slater 行列式。

  本理论不含量纲量：量子数是无量纲整数，容量是纯计数。此处振幅取实值（`ℝ`）；
  消失定理对任意特征零域证明，故复振幅由同一论证覆盖。
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Pauli

/-! ## Spin -/

/-- Electron spin: two values. -/
inductive Spin : Type
  | up
  | down
  deriving DecidableEq, Repr

instance : Fintype Spin :=
  ⟨{Spin.up, Spin.down}, by
    intro x
    cases x <;> simp⟩

/-- There are exactly two spin states. -/
theorem card_spin : Fintype.card Spin = 2 := by decide

/-- The opposite spin. -/
def Spin.opposite : Spin → Spin
  | up => down
  | down => up

/-- No spin equals its opposite. -/
theorem Spin.opposite_ne_self (s : Spin) : s.opposite ≠ s := by
  cases s <;> simp [Spin.opposite]

/-- Two spins that differ are opposite: `Spin` has exactly two values. -/
theorem Spin.eq_opposite_of_ne {s t : Spin} (h : s ≠ t) : t = s.opposite := by
  cases s <;> cases t <;> simp_all [Spin.opposite]

/-! ## Spatial orbitals, spin-orbitals and the four quantum numbers -/

/-- A complete single-particle state: a spatial orbital together with a spin. -/
abbrev SpinOrbital (α : Type*) := α × Spin

/-- The magnetic quantum number `m_l = i - l` of the `i`-th orbital of a
subshell with angular-momentum quantum number `l`. -/
def mlOf {l : ℕ} (i : Fin (2 * l + 1)) : ℤ := ((i : ℕ) : ℤ) - (l : ℤ)

/-- The magnetic quantum number is injective on the `2*l+1` orbital slots. -/
theorem mlOf_injective {l : ℕ} : Function.Injective (@mlOf l) := by
  intro i j h
  have h' : (i : ℕ) = (j : ℕ) := by
    have := h
    simp only [mlOf] at this
    omega
  exact Fin.ext h'

/-- The magnetic quantum number lies between `-l` and `l`. -/
theorem mlOf_bounds {l : ℕ} (i : Fin (2 * l + 1)) :
    -((l : ℤ)) ≤ mlOf i ∧ mlOf i ≤ (l : ℤ) := by
  have hi : (i : ℕ) ≤ 2 * l := by
    have := i.isLt
    omega
  constructor <;> simp only [mlOf] <;> omega

/-- Spatial orbitals of a subshell with angular-momentum quantum number `l`:
the `2*l+1` values of `m_l`. -/
abbrev SubshellSpatial (l : ℕ) := Fin (2 * l + 1)

/-- Spin-orbitals of a subshell `l`. -/
abbrev SubshellSpinOrbital (l : ℕ) := SpinOrbital (SubshellSpatial l)

/-- Spatial orbitals of the shell with principal quantum number `n`: the pairs
`(l, m_l)` with `0 ≤ l < n` and `-l ≤ m_l ≤ l`. -/
abbrev ShellSpatial (n : ℕ) := Σ l : Fin n, SubshellSpatial l.val

/-- Spin-orbitals of the shell with principal quantum number `n`. -/
abbrev ShellSpinOrbital (n : ℕ) := SpinOrbital (ShellSpatial n)

/-- The four quantum numbers `(n, l, m_l, m_s)`. -/
structure FourQuantumNumbers where
  /-- principal quantum number -/
  n : ℕ
  /-- angular-momentum quantum number -/
  l : ℕ
  /-- magnetic quantum number -/
  ml : ℤ
  /-- spin (magnetic spin) quantum number -/
  ms : Spin

/-- The four quantum numbers of a spin-orbital of the shell `n`. -/
def shellQuantumNumbers {n : ℕ} (s : ShellSpinOrbital n) : FourQuantumNumbers :=
  ⟨n, s.1.1.val, mlOf s.1.2, s.2⟩

/-- Two spin-orbitals of a shell have the same four quantum numbers exactly when
they are the same spin-orbital.  This licenses reading the injectivity of an
occupation assignment as "no two electrons share all four quantum numbers". -/
theorem shellQuantumNumbers_injective {n : ℕ} :
    Function.Injective (@shellQuantumNumbers n) := by
  intro s t h
  obtain ⟨⟨l, i⟩, sp⟩ := s
  obtain ⟨⟨l', i'⟩, sp'⟩ := t
  simp only [shellQuantumNumbers, FourQuantumNumbers.mk.injEq] at h
  obtain ⟨-, hl, hml, hs⟩ := h
  have hl' : l = l' := Fin.ext hl
  subst hl'
  have hi : i = i' := mlOf_injective hml
  subst hi
  subst hs
  rfl

/-- The four quantum numbers of a spin-orbital of a subshell. -/
def subshellQuantumNumbers {l : ℕ} (s : SubshellSpinOrbital l) : ℤ × Spin :=
  ⟨mlOf s.1, s.2⟩

/-- The `(m_l, m_s)` pair determines a subshell spin-orbital. -/
theorem subshellQuantumNumbers_injective {l : ℕ} :
    Function.Injective (@subshellQuantumNumbers l) := by
  intro s t h
  obtain ⟨i, sp⟩ := s
  obtain ⟨i', sp'⟩ := t
  simp only [subshellQuantumNumbers, Prod.mk.injEq] at h
  obtain ⟨hml, hs⟩ := h
  have hi : i = i' := mlOf_injective hml
  subst hi
  subst hs
  rfl

/-! ## Fermionic amplitudes -/

/-- Fermionic antisymmetry of a many-electron amplitude: exchanging the
spin-orbitals of two distinct electrons changes the sign of the amplitude. -/
def IsFermionic {ι α : Type*} [DecidableEq ι] {R : Type*} [Neg R]
    (Ψ : (ι → α) → R) : Prop :=
  ∀ (i j : ι), i ≠ j → ∀ v : ι → α, Ψ (v ∘ Equiv.swap i j) = - Ψ v

/-! ## Occupation data -/

/-- The spatial orbital occupied by electron `e`. -/
def spatialOf {ι α : Type*} (v : ι → SpinOrbital α) (e : ι) : α := (v e).1

/-- The spin of electron `e`. -/
def spinOf {ι α : Type*} (v : ι → SpinOrbital α) (e : ι) : Spin := (v e).2

/-- The electrons occupying the spatial orbital `a`. -/
def electronsIn {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (v : ι → SpinOrbital α) (a : α) : Finset ι :=
  Finset.univ.filter (fun e => spatialOf v e = a)

/-- The occupation number of the spatial orbital `a`. -/
def occupancy {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (v : ι → SpinOrbital α) (a : α) : ℕ :=
  (electronsIn v a).card

/-- The Slater determinant of the one-particle states `ψ` evaluated at the
configuration `v`, i.e. `det[ψ_j(v i)]`. -/
noncomputable def slaterDet {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → α → ℝ) (v : ι → α) : ℝ :=
  Matrix.det (Matrix.of fun i j : ι => ψ j (v i))

/-- All spin-orbitals of an atom or molecule: a shell index together with a
spin-orbital of that shell.  This is the ambient type for the card's "no two
electrons in an atom or molecule" statement. -/
abbrev AllSpinOrbital := Σ n : ℕ, ShellSpinOrbital n

/-- The four quantum numbers of an arbitrary spin-orbital of an atom or
molecule. -/
def allQuantumNumbers (s : AllSpinOrbital) : FourQuantumNumbers :=
  ⟨s.1, s.2.1.1.val, mlOf s.2.1.2, s.2.2⟩

/-- Two spin-orbitals anywhere in the atom have the same four quantum numbers
exactly when they are the same spin-orbital. -/
theorem allQuantumNumbers_injective : Function.Injective allQuantumNumbers := by
  intro s t h
  obtain ⟨n, ⟨⟨l, i⟩, sp⟩⟩ := s
  obtain ⟨n', ⟨⟨l', i'⟩, sp'⟩⟩ := t
  simp only [allQuantumNumbers, FourQuantumNumbers.mk.injEq] at h
  obtain ⟨hn, hl, hml, hs⟩ := h
  subst hn
  have hl' : l = l' := Fin.ext hl
  subst hl'
  have hi : i = i' := mlOf_injective hml
  subst hi
  subst hs
  rfl

end Pauli
