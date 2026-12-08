/-
  TH-000159 — Pauli Exclusion Principle
  Proofs module.

  This module contains the mathematical content of the formalization.

  * `comp_swap_eq_self_of_eq` and `fermionic_eq_zero_of_repeated`: if two
    distinct electrons occupy the same spin-orbital, then a fermionic amplitude
    vanishes on that configuration.  The proof is the exchange argument
    `Ψ v = Ψ (v ∘ swap i j) = - Ψ v`, hence `2 Ψ v = 0` in characteristic zero.
  * `injective_of_ne_zero`: a configuration with nonzero amplitude assigns
    pairwise distinct spin-orbitals to the electrons, i.e. no two electrons
    share all four quantum numbers.
  * `sum_odd`, `card_shellSpatial`, `card_shellSpinOrbital`: the counting.
    A subshell `l` has `2*(2*l+1)` spin-orbitals; the first `n` odd numbers sum
    to `n²`, so shell `n` has `n²` spatial orbitals and `2*n²` spin-orbitals.
    The identity `sum_subshell_capacities` exhibits the shell capacity as the
    sum of the subshell capacities.
  * `capacity_of_injective`, `subshell_capacity`, `shell_capacity`: an
    injective occupation assignment into spin-orbitals is bounded by the number
    of spin-orbitals, giving `2*(2*l+1)` and `2*n²`.
  * `electronsIn_card_le_two`, `spin_ne_of_spatial_eq`,
    `spin_eq_opposite_of_spatial_eq`: a spatial orbital carries at most two
    electrons, and if it carries two, their spins are opposite.
  * `slaterDet_isFermionic`, `slaterDet_eq_zero_of_row_eq`,
    `slaterDet_eq_zero_of_column_eq`, `slaterDet_ne_zero_imp_injective`: the
    Slater determinant is a fermionic amplitude, so a determinant with two
    equal spin-orbitals (two equal rows, or two equal one-particle states)
    vanishes identically, and a nonvanishing determinant has pairwise distinct
    spin-orbitals.

  理论卡 TH-000159 —— Pauli 不相容原理，证明模块。

  本模块包含形式化的数学内容。

  * `comp_swap_eq_self_of_eq` 与 `fermionic_eq_zero_of_repeated`：若两个不同电子
    占据同一个自旋轨道，则费米子振幅在该组态上为零。证明是交换论证
    `Ψ v = Ψ (v ∘ swap i j) = - Ψ v`，从而在特征零域中 `2 Ψ v = 0`。
  * `injective_of_ne_zero`：振幅非零的组态为电子指派两两不同的自旋轨道，即没有
    两个电子具有完全相同的四个量子数。
  * `sum_odd`、`card_shellSpatial`、`card_shellSpinOrbital`：计数。亚层 `l` 有
    `2*(2*l+1)` 个自旋轨道；前 `n` 个奇数之和为 `n²`，故壳层 `n` 有 `n²` 个
    空间轨道与 `2*n²` 个自旋轨道。恒等式 `sum_subshell_capacities` 把壳层容量
    写成各亚层容量之和。
  * `capacity_of_injective`、`subshell_capacity`、`shell_capacity`：入射的自旋轨道
    占据指派不超过自旋轨道数，给出 `2*(2l+1)` 与 `2n²`。
  * `electronsIn_card_le_two`、`spin_ne_of_spatial_eq`、
    `spin_eq_opposite_of_spatial_eq`：一个空间轨道至多容纳两个电子；若容纳两个，
    则自旋相反。
  * `slaterDet_isFermionic`、`slaterDet_eq_zero_of_row_eq`、
    `slaterDet_eq_zero_of_column_eq`、`slaterDet_ne_zero_imp_injective`：Slater
    行列式是费米子振幅，故含两个相同自旋轨道（两行相同，或两个单粒子态相同）的
    行列式恒为零；非零行列式的自旋轨道两两不同。
-/
import Definitions
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace Pauli

/-! ## Fermionic antisymmetry and the exclusion of repeated spin-orbitals -/

/-- If two electrons carry the same spin-orbital, then exchanging them leaves
the configuration unchanged. -/
theorem comp_swap_eq_self_of_eq {ι α : Type*} [DecidableEq ι]
    {v : ι → α} {i j : ι} (hij : i ≠ j) (h : v i = v j) :
    v ∘ Equiv.swap i j = v := by
  funext k
  by_cases hk : k = i
  · subst hk
    simp [Equiv.swap_apply_left, h]
  · by_cases hk' : k = j
    · subst hk'
      simp [Equiv.swap_apply_right, h]
    · simp [Equiv.swap_apply_of_ne_of_ne hk hk']

/-- A fermionic amplitude vanishes on a configuration in which two distinct
electrons occupy the same spin-orbital. -/
theorem fermionic_eq_zero_of_repeated {ι α R : Type*} [DecidableEq ι]
    [Field R] [CharZero R] (Ψ : (ι → α) → R) (hΨ : IsFermionic Ψ)
    (v : ι → α) {i j : ι} (hij : i ≠ j) (h : v i = v j) : Ψ v = 0 := by
  have hflip := hΨ i j hij v
  rw [comp_swap_eq_self_of_eq hij h] at hflip
  have hsum : Ψ v + Ψ v = 0 := neg_eq_iff_add_eq_zero.mp hflip.symm
  have h2 : (2 : R) * Ψ v = 0 := by
    rw [two_mul]
    exact hsum
  have h2ne : (2 : R) ≠ 0 := Nat.cast_ne_zero.mpr (by norm_num)
  exact (mul_eq_zero.mp h2).resolve_left h2ne

/-- If a configuration has nonzero amplitude, then no two electrons share all
four quantum numbers: the assignment of spin-orbitals is injective. -/
theorem injective_of_ne_zero {ι α R : Type*} [DecidableEq ι]
    [Field R] [CharZero R] (Ψ : (ι → α) → R) (hΨ : IsFermionic Ψ)
    (v : ι → α) (h : Ψ v ≠ 0) : Function.Injective v := by
  intro i j hij
  by_contra hne
  exact h (fermionic_eq_zero_of_repeated Ψ hΨ v hne hij)

/-- A fermionic amplitude vanishes on every configuration in which two
electrons would have to share all four quantum numbers. -/
theorem fermionic_eq_zero_of_not_injective {ι α R : Type*} [DecidableEq ι]
    [Field R] [CharZero R] (Ψ : (ι → α) → R) (hΨ : IsFermionic Ψ)
    (v : ι → α) (h : ¬ Function.Injective v) : Ψ v = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp h
  exact fermionic_eq_zero_of_repeated Ψ hΨ v hne hij

/-! ## Counting spin-orbitals -/

/-- A subshell `l` has `2*l+1` spatial orbitals. -/
theorem card_subshellSpatial (l : ℕ) :
    Fintype.card (SubshellSpatial l) = 2 * l + 1 :=
  Fintype.card_fin _

/-- A subshell `l` has `2*(2*l+1)` spin-orbitals. -/
theorem card_subshellSpinOrbital (l : ℕ) :
    Fintype.card (SubshellSpinOrbital l) = 2 * (2 * l + 1) := by
  rw [Fintype.card_prod, card_subshellSpatial, card_spin]
  ring

/-- The sum of the first `n` odd numbers is `n²`, the number of spatial
orbitals of the shell `n`. -/
theorem sum_odd (n : ℕ) : ∑ l ∈ Finset.range n, (2 * l + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- A shell `n` has `n²` spatial orbitals, the sum of the `2*l+1` orbitals of
the subshells `l = 0, ..., n-1`. -/
theorem card_shellSpatial (n : ℕ) : Fintype.card (ShellSpatial n) = n ^ 2 := by
  rw [Fintype.card_sigma]
  simp only [card_subshellSpatial]
  rw [Fin.sum_univ_eq_sum_range (fun l => 2 * l + 1) n, sum_odd]

/-- A shell `n` has `2*n²` spin-orbitals: `n²` spatial orbitals with two spin
states each. -/
theorem card_shellSpinOrbital (n : ℕ) :
    Fintype.card (ShellSpinOrbital n) = 2 * n ^ 2 := by
  rw [Fintype.card_prod, card_shellSpatial, card_spin]
  ring

/-- The shell capacity is the sum of the subshell capacities. -/
theorem sum_subshell_capacities (n : ℕ) :
    ∑ l : Fin n, 2 * (2 * (l : ℕ) + 1) = 2 * n ^ 2 := by
  rw [show (∑ l : Fin n, 2 * (2 * (l : ℕ) + 1))
        = 2 * ∑ l : Fin n, (2 * (l : ℕ) + 1) from
      (Finset.mul_sum (Finset.univ : Finset (Fin n)) (fun l => 2 * (l : ℕ) + 1) 2).symm]
  rw [Fin.sum_univ_eq_sum_range (fun l => 2 * l + 1) n, sum_odd]

/-! ## Electron capacities -/

/-- An injective occupation assignment into the spin-orbitals of a set `α` of
spatial orbitals uses at most `2 * card α` spin-orbitals. -/
theorem capacity_of_injective {ι α : Type*} [Fintype ι] [Fintype α]
    (v : ι → SpinOrbital α) (hv : Function.Injective v) :
    Fintype.card ι ≤ 2 * Fintype.card α := by
  have h : Fintype.card ι ≤ Fintype.card α * 2 := by
    simpa [Fintype.card_prod, card_spin] using Fintype.card_le_of_injective v hv
  omega

/-- A subshell with angular-momentum quantum number `l` holds at most
`2*(2*l+1)` electrons. -/
theorem subshell_capacity (l : ℕ) {ι : Type*} [Fintype ι]
    (v : ι → SubshellSpinOrbital l) (hv : Function.Injective v) :
    Fintype.card ι ≤ 2 * (2 * l + 1) := by
  have h := capacity_of_injective v hv
  rwa [card_subshellSpatial] at h

/-- A shell with principal quantum number `n` holds at most `2*n²` electrons. -/
theorem shell_capacity (n : ℕ) {ι : Type*} [Fintype ι]
    (v : ι → ShellSpinOrbital n) (hv : Function.Injective v) :
    Fintype.card ι ≤ 2 * n ^ 2 := by
  have h := capacity_of_injective v hv
  rwa [card_shellSpatial] at h

/-! ## The two-electron capacity of a spatial orbital -/

/-- A spatial orbital carries at most two electrons. -/
theorem electronsIn_card_le_two {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (v : ι → SpinOrbital α) (hv : Function.Injective v) (a : α) :
    (electronsIn v a).card ≤ 2 := by
  have hmap : Set.MapsTo (spinOf v) ↑(electronsIn v a) ↑(Finset.univ : Finset Spin) :=
    fun e _ => Finset.mem_univ _
  have hinj : Set.InjOn (spinOf v) ↑(electronsIn v a) := by
    intro e₁ h₁ e₂ h₂ hsp
    apply hv
    apply Prod.ext _ hsp
    have h₁' : (v e₁).1 = a := by
      have hh := h₁
      simp only [Finset.mem_coe, electronsIn, Finset.mem_filter, Finset.mem_univ,
        true_and] at hh
      exact hh
    have h₂' : (v e₂).1 = a := by
      have hh := h₂
      simp only [Finset.mem_coe, electronsIn, Finset.mem_filter, Finset.mem_univ,
        true_and] at hh
      exact hh
    rw [h₁', h₂']
  have h := Finset.card_le_card_of_injOn (spinOf v) hmap hinj
  rwa [Finset.card_univ, card_spin] at h

/-- The occupation number of a spatial orbital is at most two. -/
theorem occupancy_le_two {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (v : ι → SpinOrbital α) (hv : Function.Injective v) (a : α) :
    occupancy v a ≤ 2 :=
  electronsIn_card_le_two v hv a

/-- Two distinct electrons in the same spatial orbital have different spins. -/
theorem spin_ne_of_spatial_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (v : ι → SpinOrbital α) (hv : Function.Injective v)
    {e₁ e₂ : ι} (h : spatialOf v e₁ = spatialOf v e₂) (hne : e₁ ≠ e₂) :
    spinOf v e₁ ≠ spinOf v e₂ := by
  intro hsp
  exact hne (hv (Prod.ext h hsp))

/-- Two distinct electrons in the same spatial orbital have opposite spins. -/
theorem spin_eq_opposite_of_spatial_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (v : ι → SpinOrbital α) (hv : Function.Injective v)
    {e₁ e₂ : ι} (h : spatialOf v e₁ = spatialOf v e₂) (hne : e₁ ≠ e₂) :
    spinOf v e₂ = (spinOf v e₁).opposite :=
  Spin.eq_opposite_of_ne (spin_ne_of_spatial_eq v hv h hne)

/-- A doubly occupied spatial orbital is exactly full: two electrons in it
saturate the capacity two. -/
theorem electronsIn_card_eq_two {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (v : ι → SpinOrbital α) (hv : Function.Injective v)
    {a : α} {e₁ e₂ : ι} (h₁ : spatialOf v e₁ = a) (h₂ : spatialOf v e₂ = a)
    (hne : e₁ ≠ e₂) : (electronsIn v a).card = 2 := by
  have hle := electronsIn_card_le_two v hv a
  have hge : 2 ≤ (electronsIn v a).card := by
    have hsub : ({e₁, e₂} : Finset ι) ⊆ electronsIn v a := by
      intro e he
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · simpa [electronsIn] using h₁
      · simpa [electronsIn] using h₂
    have hc : ({e₁, e₂} : Finset ι).card = 2 := Finset.card_pair hne
    calc 2 = ({e₁, e₂} : Finset ι).card := hc.symm
      _ ≤ (electronsIn v a).card := Finset.card_le_card hsub
  omega

/-! ## The Slater determinant -/

/-- The Slater determinant is a fermionic amplitude: exchanging the
spin-orbitals of two electrons changes its sign. -/
theorem slaterDet_isFermionic {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → α → ℝ) : IsFermionic (slaterDet ψ) := by
  intro i j hij v
  have hmat : slaterDet ψ (v ∘ Equiv.swap i j)
      = Matrix.det ((Matrix.of (fun a b : ι => ψ b (v a))).submatrix
          (Equiv.swap i j) id) := rfl
  rw [hmat, Matrix.det_permute]
  have hsign : ((↑↑(Equiv.Perm.sign (Equiv.swap i j)) : ℝ)) = -1 := by
    rw [Equiv.Perm.sign_swap hij]
    norm_num
  rw [hsign]
  simp only [slaterDet, neg_one_mul]

/-- A Slater determinant vanishes identically when two electrons occupy the
same spin-orbital (two equal rows). -/
theorem slaterDet_eq_zero_of_row_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → α → ℝ) {v : ι → α} {i j : ι} (hij : i ≠ j) (h : v i = v j) :
    slaterDet ψ v = 0 := by
  apply Matrix.det_zero_of_row_eq hij
  funext b
  simp [h]

/-- A Slater determinant vanishes identically when two of its one-particle
states coincide (two equal columns): the determinant contains two identical
spin-orbitals. -/
theorem slaterDet_eq_zero_of_column_eq {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → α → ℝ) (v : ι → α) {i j : ι} (hij : i ≠ j) (hψ : ψ i = ψ j) :
    slaterDet ψ v = 0 := by
  apply Matrix.det_zero_of_column_eq hij
  intro k
  simp [hψ]

/-- A configuration on which the Slater determinant does not vanish assigns
pairwise distinct spin-orbitals to the electrons. -/
theorem slaterDet_ne_zero_imp_injective {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (ψ : ι → α → ℝ) {v : ι → α} (h : slaterDet ψ v ≠ 0) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  exact h (slaterDet_eq_zero_of_row_eq ψ hne hij)

end Pauli
