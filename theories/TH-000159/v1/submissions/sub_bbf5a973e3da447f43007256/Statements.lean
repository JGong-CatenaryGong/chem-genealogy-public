/-
  TH-000159 — Pauli Exclusion Principle
  Statements module.

  This module states the results in the orientation of the theory card and
  provides the concrete witnesses that show the hypotheses are satisfiable and
  that the capacity bounds are sharp.

  * `pauli_occupation` is the general Pauli statement for an arbitrary set `α`
    of spatial orbitals: a nonzero fermionic amplitude forces an injective
    assignment of spin-orbitals (no two electrons share all four quantum
    numbers), at most two electrons per spatial orbital with opposite spins,
    and at most `2 * card α` electrons in total.
  * `pauli_main` specialises it to the shell with principal quantum number `n`
    (`2*n²` electrons), `pauli_subshell` to a subshell with angular-momentum
    quantum number `l` (`2*(2*l+1)` electrons).
  * `pauli_no_repeated_quantum_numbers` is the card's first sentence in the
    card's own terms: two electrons with the same `(n, l, m_l, m_s)` force the
    amplitude to vanish.
  * `pauli_determinant` is the Slater-determinant form: a nonvanishing
    determinant has pairwise distinct spin-orbitals, hence obeys the capacity
    bounds.
  * `witnessPsi`, `witnessConfig` and the `witness_*` theorems are a concrete
    two-electron K-shell Slater determinant: its value is `1` on the
    configuration `(up, down)`, `-1` after exchanging the two electrons, and
    `0` when both electrons are put in the same spin-orbital, saturating the
    capacity `2 = 2*(2*0+1)` of the `l = 0` subshell.
  * `capacity_K`, `capacity_L`, `capacity_M`, `capacity_shell_1`,
    `capacity_shell_2`, `capacity_shell_3` evaluate the capacities at concrete
    quantum numbers (`2`, `6`, `10`, `2`, `8`, `18`).

  理论卡 TH-000159 —— Pauli 不相容原理，陈述模块。

  本模块按理论卡自身的方向陈述结论，并给出具体见证，说明假设可满足且容量界限是
  紧的。

  * `pauli_occupation` 是任意空间轨道集合 `α` 上的一般 Pauli 陈述：非零费米子
    振幅迫使自旋轨道指派为单射（没有两个电子具有完全相同的四个量子数），每个
    空间轨道至多两个电子且自旋相反，总电子数至多 `2 * card α`。
  * `pauli_main` 把它特化到主量子数为 `n` 的壳层（`2*n²` 个电子），
    `pauli_subshell` 特化到角动量量子数为 `l` 的亚层（`2*(2*l+1)` 个电子）。
  * `pauli_no_repeated_quantum_numbers` 用理论卡自己的语言陈述其第一句：两个
    电子具有相同的 `(n, l, m_l, m_s)` 迫使振幅为零。
  * `pauli_determinant` 是 Slater 行列式形式：非零行列式的自旋轨道两两不同，
    故满足容量界限。
  * `witnessPsi`、`witnessConfig` 与 `witness_*` 定理是具体的两电子 K 壳层
    Slater 行列式：在组态 `(up, down)` 上取值 `1`，交换两个电子后取值 `-1`，
    两个电子放进同一自旋轨道时取值 `0`，恰好达到 `l = 0` 亚层的容量
    `2 = 2*(2*0+1)`。
  * `capacity_K`、`capacity_L`、`capacity_M`、`capacity_shell_1`、
    `capacity_shell_2`、`capacity_shell_3` 在具体量子数处求出容量
    （`2`、`6`、`10`、`2`、`8`、`18`）。
-/
import Proofs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace Pauli

/-! ## The general occupation statement -/

/-- **Pauli exclusion, general form.**  If a fermionic amplitude does not vanish
on the configuration `v` of the spatial-orbital set `α`, then

* the electrons occupy pairwise distinct spin-orbitals, i.e. no two electrons
  have the same four quantum numbers;
* the total number of electrons is at most `2 * card α`;
* every spatial orbital carries at most two electrons, and two distinct
  electrons in the same spatial orbital have opposite spins.

The capacity bound is a consequence of fermionic antisymmetry: a repeated
spin-orbital would make the amplitude vanish (`fermionic_eq_zero_of_repeated`).
-/
theorem pauli_occupation {ι α R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Field R] [CharZero R]
    (Ψ : (ι → SpinOrbital α) → R) (hΨ : IsFermionic Ψ)
    (v : ι → SpinOrbital α) (hv : Ψ v ≠ 0) :
    Function.Injective v ∧
    Fintype.card ι ≤ 2 * Fintype.card α ∧
    (∀ a : α, occupancy v a ≤ 2) ∧
    (∀ e₁ e₂ : ι, e₁ ≠ e₂ → spatialOf v e₁ = spatialOf v e₂ →
      spinOf v e₂ = (spinOf v e₁).opposite) := by
  have hv' : Function.Injective v := injective_of_ne_zero Ψ hΨ v hv
  exact ⟨hv', capacity_of_injective v hv', fun a => occupancy_le_two v hv' a,
    fun e₁ e₂ hne hsp => spin_eq_opposite_of_spatial_eq v hv' hsp hne⟩

/-! ## The shell and the subshell -/

/-- **Pauli exclusion in a shell.**  In the shell with principal quantum number
`n` there are `n²` spatial orbitals and `2*n²` spin-orbitals, so a nonvanishing
fermionic amplitude allows at most `2*n²` electrons; every spatial orbital of
the shell carries at most two electrons, with opposite spins. -/
theorem pauli_main {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (Ψ : (ι → ShellSpinOrbital n) → ℝ) (hΨ : IsFermionic Ψ)
    (v : ι → ShellSpinOrbital n) (hv : Ψ v ≠ 0) :
    Function.Injective v ∧
    Fintype.card ι ≤ 2 * n ^ 2 ∧
    (∀ a : ShellSpatial n, occupancy v a ≤ 2) ∧
    (∀ e₁ e₂ : ι, e₁ ≠ e₂ → spatialOf v e₁ = spatialOf v e₂ →
      spinOf v e₂ = (spinOf v e₁).opposite) := by
  have h := pauli_occupation Ψ hΨ v hv
  exact ⟨h.1, by rw [card_shellSpatial] at h; exact h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Pauli exclusion in a subshell.**  The subshell with angular-momentum
quantum number `l` has `2*l+1` spatial orbitals and `2*(2*l+1)` spin-orbitals,
so it holds at most `2*(2*l+1)` electrons. -/
theorem pauli_subshell {ι : Type*} [Fintype ι] [DecidableEq ι] (l : ℕ)
    (Ψ : (ι → SubshellSpinOrbital l) → ℝ) (hΨ : IsFermionic Ψ)
    (v : ι → SubshellSpinOrbital l) (hv : Ψ v ≠ 0) :
    Function.Injective v ∧
    Fintype.card ι ≤ 2 * (2 * l + 1) ∧
    (∀ a : SubshellSpatial l, occupancy v a ≤ 2) ∧
    (∀ e₁ e₂ : ι, e₁ ≠ e₂ → spatialOf v e₁ = spatialOf v e₂ →
      spinOf v e₂ = (spinOf v e₁).opposite) := by
  have h := pauli_occupation Ψ hΨ v hv
  exact ⟨h.1, by rw [card_subshellSpatial] at h; exact h.2.1, h.2.2.1, h.2.2.2⟩

/-- **Pauli exclusion in the card's wording.**  Two distinct electrons with the
same set of four quantum numbers `(n, l, m_l, m_s)` force every fermionic
amplitude to vanish on the configuration. -/
theorem pauli_no_repeated_quantum_numbers {ι : Type*} [DecidableEq ι] (n : ℕ)
    (Ψ : (ι → ShellSpinOrbital n) → ℝ) (hΨ : IsFermionic Ψ)
    (v : ι → ShellSpinOrbital n) {i j : ι} (hij : i ≠ j)
    (hsame : shellQuantumNumbers (v i) = shellQuantumNumbers (v j)) :
    Ψ v = 0 :=
  fermionic_eq_zero_of_repeated Ψ hΨ v hij (shellQuantumNumbers_injective hsame)

/-- **Pauli exclusion for a Slater determinant.**  A nonvanishing Slater
determinant assigns pairwise distinct spin-orbitals to the electrons and
therefore obeys the shell capacity `2*n²`; every spatial orbital carries at
most two electrons with opposite spins. -/
theorem pauli_determinant {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (ψ : ι → ShellSpinOrbital n → ℝ) (v : ι → ShellSpinOrbital n)
    (h : slaterDet ψ v ≠ 0) :
    Function.Injective v ∧
    Fintype.card ι ≤ 2 * n ^ 2 ∧
    (∀ a : ShellSpatial n, occupancy v a ≤ 2) := by
  have hmain := pauli_main n (slaterDet ψ) (slaterDet_isFermionic ψ) v h
  exact ⟨hmain.1, hmain.2.1, hmain.2.2.1⟩

/-! ## Sharpness of the capacities -/

/-- The subshell capacity `2*(2*l+1)` is attained: using all spin-orbitals is
an injective assignment. -/
theorem subshell_capacity_attained (l : ℕ) :
    ∃ v : SubshellSpinOrbital l → SubshellSpinOrbital l,
      Function.Injective v ∧ Fintype.card (SubshellSpinOrbital l) = 2 * (2 * l + 1) :=
  ⟨id, fun _ _ h => h, card_subshellSpinOrbital l⟩

/-- The shell capacity `2*n²` is attained: using all spin-orbitals is an
injective assignment. -/
theorem shell_capacity_attained (n : ℕ) :
    ∃ v : ShellSpinOrbital n → ShellSpinOrbital n,
      Function.Injective v ∧ Fintype.card (ShellSpinOrbital n) = 2 * n ^ 2 :=
  ⟨id, fun _ _ h => h, card_shellSpinOrbital n⟩

/-- The shell capacity is the sum of the capacities of its subshells. -/
theorem shell_capacity_eq_sum_subshells (n : ℕ) :
    Fintype.card (ShellSpinOrbital n) = ∑ l : Fin n, 2 * (2 * (l : ℕ) + 1) := by
  rw [card_shellSpinOrbital, sum_subshell_capacities]

/-! ## Concrete capacities -/

/-- The `l = 0` (s) subshell holds two electrons. -/
theorem capacity_K : Fintype.card (SubshellSpinOrbital 0) = 2 := by
  rw [card_subshellSpinOrbital]

/-- The `l = 1` (p) subshell holds six electrons. -/
theorem capacity_L : Fintype.card (SubshellSpinOrbital 1) = 6 := by
  rw [card_subshellSpinOrbital]

/-- The `l = 2` (d) subshell holds ten electrons. -/
theorem capacity_M : Fintype.card (SubshellSpinOrbital 2) = 10 := by
  rw [card_subshellSpinOrbital]

/-- The `n = 1` shell holds two electrons. -/
theorem capacity_shell_1 : Fintype.card (ShellSpinOrbital 1) = 2 := by
  rw [card_shellSpinOrbital]
  norm_num

/-- The `n = 2` shell holds eight electrons. -/
theorem capacity_shell_2 : Fintype.card (ShellSpinOrbital 2) = 8 := by
  rw [card_shellSpinOrbital]
  norm_num

/-- The `n = 3` shell holds eighteen electrons. -/
theorem capacity_shell_3 : Fintype.card (ShellSpinOrbital 3) = 18 := by
  rw [card_shellSpinOrbital]
  norm_num

/-! ## A concrete two-electron Slater determinant -/

/-- The up spin-orbital of the `1s` spatial orbital. -/
def kUp : SubshellSpinOrbital 0 := (⟨0, by norm_num⟩, Spin.up)

/-- The down spin-orbital of the `1s` spatial orbital. -/
def kDown : SubshellSpinOrbital 0 := (⟨0, by norm_num⟩, Spin.down)

/-- The two one-particle states of the witness: `ψ 0` is the up spin-orbital,
`ψ 1` the down spin-orbital. -/
def witnessPsi (i : Fin 2) (s : SubshellSpinOrbital 0) : ℝ :=
  if i = 0 then (if s = kUp then 1 else 0) else (if s = kDown then 1 else 0)

/-- The configuration with electron `0` up and electron `1` down. -/
def witnessConfig : Fin 2 → SubshellSpinOrbital 0 :=
  fun i => if i = 0 then kUp else kDown

/-- The forbidden configuration in which both electrons occupy the up
spin-orbital. -/
def witnessConfigRepeated : Fin 2 → SubshellSpinOrbital 0 := fun _ => kUp

/-- The Slater determinant of the witness is `1` on `(up, down)`. -/
theorem witness_det : slaterDet witnessPsi witnessConfig = 1 := by
  rw [slaterDet, Matrix.det_fin_two]
  norm_num [witnessPsi, witnessConfig, kUp, kDown]

/-- The Slater determinant changes sign when the two electrons are exchanged. -/
theorem witness_det_swap :
    slaterDet witnessPsi (witnessConfig ∘ Equiv.swap 0 1) = -1 := by
  rw [slaterDet_isFermionic witnessPsi 0 1 (by norm_num) witnessConfig, witness_det]

/-- The Slater determinant vanishes when both electrons occupy the same
spin-orbital: the Pauli-forbidden configuration has zero amplitude. -/
theorem witness_det_repeated : slaterDet witnessPsi witnessConfigRepeated = 0 :=
  slaterDet_eq_zero_of_row_eq (v := witnessConfigRepeated) witnessPsi
    (i := 0) (j := 1) (by norm_num) rfl

/-- The witness configuration assigns distinct spin-orbitals to the two
electrons. -/
theorem witness_injective : Function.Injective witnessConfig := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [witnessConfig, kUp, kDown]

/-- The Pauli-forbidden configuration is not injective. -/
theorem witness_not_injective : ¬ Function.Injective witnessConfigRepeated := by
  intro h
  have h01 : (0 : Fin 2) = 1 := h rfl
  exact absurd h01 (by norm_num)

/-- Two electrons in the `1s` orbital have opposite spins. -/
theorem witness_spin_opposite :
    spinOf witnessConfig 1 = (spinOf witnessConfig 0).opposite := by
  norm_num [witnessConfig, spinOf, kUp, kDown, Spin.opposite]

/-- The witness Slater determinant is nonzero, so the Pauli capacity theorem
applies to it. -/
theorem witness_det_ne_zero : slaterDet witnessPsi witnessConfig ≠ 0 := by
  rw [witness_det]
  norm_num

/-- **The K shell is exactly full.**  For the concrete two-electron Slater
determinant the occupation is injective, the subshell capacity
`2*(2*0+1) = 2` is saturated, and each spatial orbital carries at most two
electrons. -/
theorem witness_main :
    Function.Injective witnessConfig ∧
    Fintype.card (Fin 2) = 2 * (2 * 0 + 1) ∧
    (∀ a : SubshellSpatial 0, occupancy witnessConfig a ≤ 2) := by
  have h := pauli_subshell 0 (slaterDet witnessPsi) (slaterDet_isFermionic witnessPsi)
    witnessConfig witness_det_ne_zero
  exact ⟨h.1, by norm_num, h.2.2.1⟩

/-- **Pauli exclusion in an atom or molecule.**  Two electrons anywhere in the
atom — in any shell — that carry the same four quantum numbers `(n, l, m_l,
m_s)` force every fermionic amplitude to vanish on the configuration. -/
theorem pauli_no_repeated_quantum_numbers_atom {ι : Type*} [DecidableEq ι]
    (Ψ : (ι → AllSpinOrbital) → ℝ) (hΨ : IsFermionic Ψ) (v : ι → AllSpinOrbital)
    {i j : ι} (hij : i ≠ j) (hsame : allQuantumNumbers (v i) = allQuantumNumbers (v j)) :
    Ψ v = 0 :=
  fermionic_eq_zero_of_repeated Ψ hΨ v hij (allQuantumNumbers_injective hsame)

end Pauli
