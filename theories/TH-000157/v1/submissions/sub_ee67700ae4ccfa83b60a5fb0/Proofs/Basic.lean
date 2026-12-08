/-
  PIB — basic lemmas for the particle in an infinite square well.

  This module proves the analytic and arithmetic facts behind the card's
  one-dimensional spectrum:

  * positivity, strict monotonicity and injectivity of `E_n = h² n² / (8 m L²)`;
  * the boundary conditions `ψ_n(0) = ψ_n(L) = 0`;
  * the exact interior-node characterization
    `ψ_n(x) = 0 ↔ x = k L / n` for `1 ≤ k < n`, and the node count `n - 1`;
  * normalization `∫₀^L |ψ_n|² dx = 1`;
  * the time-independent Schrödinger eigenvalue relation
    `-(ħ²/2m) ψ_n'' = E_n ψ_n` inside the well;
  * the exclusion of the `n = 0` mode because `ψ_0 ≡ 0` has zero norm;
  * positivity of the three-dimensional box energy and a concrete degenerate
    triple in a cube.

  本文件证明卡片一维能谱背后的分析与算术事实：`E_n` 的正性、严格单调性与
  单射性；边界条件 `ψ_n(0) = ψ_n(L) = 0`；内部节点的精确刻画
  `ψ_n(x) = 0 ↔ x = k L / n`（`1 ≤ k < n`）与节点数 `n - 1`；归一化
  `∫₀^L |ψ_n|² dx = 1`；阱内定态薛定谔本征关系
  `-(ħ²/2m) ψ_n'' = E_n ψ_n`；因 `ψ_0 ≡ 0` 而排除 `n = 0` 模；以及三维箱
  能量的正性与立方箱中的具体简并三元组。
-/
import Definitions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace PIB

/-! ### One-dimensional energy levels / 一维能级 -/

/-- The card's levels are strictly positive for every positive quantum number.

卡片能级在每个正量子数处严格为正。 -/
theorem wellEnergy_pos {h m L : ℝ} (hh : 0 < h) (hm : 0 < m) (hL : 0 < L)
    {n : ℕ} (hn : 1 ≤ n) : 0 < wellEnergy h m L n := by
  unfold wellEnergy
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity

/-- `E_n` is strictly increasing in `n`, hence the one-dimensional spectrum has
no accidental degeneracy.

`E_n` 关于 `n` 严格递增，因此一维谱没有偶然简并。 -/
theorem wellEnergy_strictMono {h m L : ℝ} (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    StrictMono (wellEnergy h m L) := by
  intro n k hnk
  unfold wellEnergy
  have hc : 0 < h ^ 2 / (8 * m * L ^ 2) := by positivity
  have hnk' : (n : ℝ) < (k : ℝ) := by exact_mod_cast hnk
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  have hsq : (n : ℝ) ^ 2 < (k : ℝ) ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left hsq hc

/-- The energy map is injective on all natural numbers.

能量映射在所有自然数上单射。 -/
theorem wellEnergy_injective {h m L : ℝ} (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    Function.Injective (wellEnergy h m L) :=
  (wellEnergy_strictMono hh hm hL).injective

/-- Equal energies of positive levels are equal quantum numbers.

正能级能量相等当且仅当量子数相等。 -/
theorem wellEnergy_eq_iff {h m L : ℝ} (hh : 0 < h) (hm : 0 < m) (hL : 0 < L)
    {n k : ℕ} (_hn : 1 ≤ n) (_hk : 1 ≤ k) :
    wellEnergy h m L n = wellEnergy h m L k ↔ n = k := by
  constructor
  · intro h
    exact wellEnergy_injective hh hm hL h
  · intro h
    rw [h]

/-- The ground level is `E_1 = h² / (8 m L²)`.

基态能级为 `E_1 = h² / (8 m L²)`。 -/
theorem wellEnergy_one (h m L : ℝ) : wellEnergy h m L 1 = h ^ 2 / (8 * m * L ^ 2) := by
  unfold wellEnergy
  norm_num

/-- The ground energy is strictly positive.

基态能量严格为正。 -/
theorem wellEnergy_ground_pos {h m L : ℝ} (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    0 < wellEnergy h m L 1 := by
  rw [wellEnergy_one]
  positivity

/-- The ground energy is the minimum of the one-dimensional spectrum.

基态能量是一维谱的最小值。 -/
theorem wellEnergy_ground_le {h m L : ℝ} (hh : 0 < h) (hm : 0 < m) (hL : 0 < L)
    {n : ℕ} (hn : 1 ≤ n) : wellEnergy h m L 1 ≤ wellEnergy h m L n := by
  unfold wellEnergy
  have hc : 0 ≤ h ^ 2 / (8 * m * L ^ 2) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hsq : (1 : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith
  simpa using mul_le_mul_of_nonneg_left hsq hc

/-- Concrete quantization check: `E_2 = 4 E_1`.

具体量子化检查：`E_2 = 4 E_1`。 -/
theorem wellEnergy_two_eq_four_mul_one (h m L : ℝ) :
    wellEnergy h m L 2 = 4 * wellEnergy h m L 1 := by
  unfold wellEnergy
  norm_num
  ring

/-- The first excited level differs from the ground level when the parameters
are positive, so the one-dimensional spectrum is not constant.

参数为正时第一激发态与基态不同，因此一维谱不是常数。 -/
theorem wellEnergy_two_ne_one {h m L : ℝ} (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    wellEnergy h m L 2 ≠ wellEnergy h m L 1 := by
  have hlt : wellEnergy h m L 1 < wellEnergy h m L 2 :=
    wellEnergy_strictMono hh hm hL (by norm_num : (1 : ℕ) < 2)
  linarith

/-- The level formula in terms of the kinetic coefficient and the wave number
`nπ/L`: `E_n = (ħ²/2m) (nπ/L)²`.

用动力学系数与波数 `nπ/L` 表示的能级公式：
`E_n = (ħ²/2m) (nπ/L)²`。 -/
theorem wellEnergy_eq_kineticCoefficient_mul_sq (h m L : ℝ) (hh : 0 < h) (hm : 0 < m)
    (hL : 0 < L) (n : ℕ) :
    wellEnergy h m L n = kineticCoefficient h m * ((n : ℝ) * Real.pi / L) ^ 2 := by
  unfold wellEnergy kineticCoefficient
  field_simp
  ring

/-! ### Boundary conditions and nodes / 边界条件与节点 -/

/-- `ψ_n(0) = 0`.

`ψ_n(0) = 0`。 -/
theorem wavefunction_zero_at_zero (L : ℝ) (n : ℕ) : wellWavefunction L n 0 = 0 := by
  simp [wellWavefunction]

/-- `ψ_n(L) = 0` for a nonzero width `L`.

当宽度 `L ≠ 0` 时 `ψ_n(L) = 0`。 -/
theorem wavefunction_zero_at_L (L : ℝ) (n : ℕ) (hL : L ≠ 0) :
    wellWavefunction L n L = 0 := by
  unfold wellWavefunction
  have harg : (n : ℝ) * Real.pi * L / L = (n : ℝ) * Real.pi := by
    field_simp
  rw [harg, Real.sin_nat_mul_pi, mul_zero]

/-- Exact interior-node characterization: for `0 < x < L`, `ψ_n(x) = 0` iff
`x = k L / n` with `1 ≤ k < n`.

内部节点的精确刻画：对 `0 < x < L`，`ψ_n(x) = 0` 当且仅当存在整数
`1 ≤ k < n` 使 `x = k L / n`。 -/
theorem wavefunction_eq_zero_iff_node {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    wellWavefunction L n x = 0 ↔ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ x = (k : ℝ) * L / n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hL0 : L ≠ 0 := ne_of_gt hL
  constructor
  · intro h
    unfold wellWavefunction at h
    have h2L : 0 < 2 / L := by positivity
    have hsqrt : Real.sqrt (2 / L) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h2L)
    have hsin : Real.sin ((n : ℝ) * Real.pi * x / L) = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hsqrt
      · exact h'
    rw [Real.sin_eq_zero_iff] at hsin
    obtain ⟨k, hk⟩ := hsin
    have hk_eq : (k : ℝ) = (n : ℝ) * x / L := by
      have hk' : (k : ℝ) * Real.pi = ((n : ℝ) * x / L) * Real.pi := by
        rw [hk]
        field_simp
      exact mul_right_cancel₀ Real.pi_ne_zero hk'
    have hx_eq : x = (k : ℝ) * L / n := by
      rw [hk_eq]
      field_simp
    have hkpos : 0 < (k : ℝ) := by
      rw [hk_eq]
      positivity
    have hklt : (k : ℝ) < (n : ℝ) := by
      rw [hk_eq]
      rw [div_lt_iff₀ hL]
      exact mul_lt_mul_of_pos_left hxL (by positivity)
    have hkposZ : 0 < k := by exact_mod_cast hkpos
    have hkltZ : k < (n : ℤ) := by exact_mod_cast hklt
    refine ⟨k.toNat, ?_, ?_, ?_⟩
    · have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hkposZ)
      omega
    · have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hkposZ)
      omega
    · have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        have hz : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (le_of_lt hkposZ)
        exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) hz
      rw [hcast, hx_eq]
  · rintro ⟨k, hk1, hkn, rfl⟩
    unfold wellWavefunction
    have harg : (n : ℝ) * Real.pi * ((k : ℝ) * L / n) / L = (k : ℝ) * Real.pi := by
      field_simp
    rw [harg, Real.sin_nat_mul_pi, mul_zero]

/-- Membership in the node set `{k L / n | 1 ≤ k < n}`.

节点集合 `{k L / n | 1 ≤ k < n}` 的成员刻画。 -/
theorem mem_interiorNodeSet {L : ℝ} {n : ℕ} {x : ℝ} :
    x ∈ interiorNodeSet L n ↔ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ x = (k : ℝ) * L / n := by
  unfold interiorNodeSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    exact ⟨k, hk.1, by omega, rfl⟩
  · rintro ⟨k, hk1, hkn, rfl⟩
    exact ⟨k, by rw [Finset.mem_Icc]; omega, rfl⟩

/-- Inside the well the zeros of `ψ_n` are exactly the node set.

阱内 `ψ_n` 的零点恰好是节点集合。 -/
theorem wavefunction_zero_iff_mem_interiorNodeSet (L : ℝ) (hL : 0 < L) {n : ℕ}
    (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    wellWavefunction L n x = 0 ↔ x ∈ interiorNodeSet L n := by
  rw [wavefunction_eq_zero_iff_node hL hn hx0 hxL, mem_interiorNodeSet]

/-- The node set has exactly `n - 1` elements.

节点集合恰有 `n - 1` 个元素。 -/
theorem interiorNodeSet_card (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 1 ≤ n) :
    (interiorNodeSet L n).card = n - 1 := by
  unfold interiorNodeSet
  rw [Finset.card_image_of_injOn]
  · rw [Nat.card_Icc]
    omega
  · intro a ha b hb hab
    have hL0 : L ≠ 0 := ne_of_gt hL
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hab' : (a : ℝ) * L = (b : ℝ) * L := by
      have h := hab
      field_simp at h
      rw [h]
    have : (a : ℝ) = (b : ℝ) := mul_right_cancel₀ hL0 hab'
    exact_mod_cast this

/-! ### Normalization / 归一化 -/

open scoped Interval

/-- `∫₀^L sin(nπx/L)² dx = L/2`.

`∫₀^L sin(nπx/L)² dx = L/2`。 -/
theorem integral_sin_sq_well (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..L, Real.sin ((n : ℝ) * Real.pi * x / L) ^ 2 = L / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hL0 : L ≠ 0 := ne_of_gt hL
  have hc : ((n : ℝ) * Real.pi / L) ≠ 0 := by positivity
  have hrewrite : ∀ x, (n : ℝ) * Real.pi * x / L = ((n : ℝ) * Real.pi / L) * x := by
    intro x; ring
  simp_rw [hrewrite]
  rw [intervalIntegral.integral_comp_mul_left (f := fun u => Real.sin u ^ 2) (a := (0 : ℝ))
    (b := L) hc]
  simp only [smul_eq_mul, mul_zero]
  have hcL : (n : ℝ) * Real.pi / L * L = (n : ℝ) * Real.pi := by field_simp
  rw [hcL, integral_sin_sq]
  rw [Real.sin_nat_mul_pi]
  simp
  field_simp

/-- The card's wavefunctions are normalized: `∫₀^L |ψ_n|² dx = 1`.

卡片波函数已归一化：`∫₀^L |ψ_n|² dx = 1`。 -/
theorem wavefunction_normalized (L : ℝ) (hL : 0 < L) (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..L, (wellWavefunction L n x) ^ 2 = 1 := by
  have h2L : 0 < 2 / L := by positivity
  have hsq : ∀ x, (wellWavefunction L n x) ^ 2 =
      (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L) ^ 2 := by
    intro x
    unfold wellWavefunction
    rw [mul_pow, Real.sq_sqrt (le_of_lt h2L)]
  simp_rw [hsq]
  rw [intervalIntegral.integral_const_mul, integral_sin_sq_well L hL n hn]
  field_simp

/-! ### Schrödinger eigenvalue relation / 薛定谔本征关系 -/

/-- Derivative of the inner phase `x ↦ nπx/L`.

内相位 `x ↦ nπx/L` 的导数。 -/
theorem hasDerivAt_inner (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (n : ℝ) * Real.pi * y / L)
      ((n : ℝ) * Real.pi / L) x := by
  have h1 : HasDerivAt (fun y : ℝ => (n : ℝ) * Real.pi * y) ((n : ℝ) * Real.pi) x := by
    have h := (hasDerivAt_const (x := x) ((n : ℝ) * Real.pi)).mul (hasDerivAt_id x)
    convert h using 1
    · funext y
      simp [mul_comm]
    · ring
  simpa [div_eq_mul_inv] using h1.div_const L

/-- First derivative of `ψ_n`.

`ψ_n` 的一阶导数。 -/
theorem hasDerivAt_wavefunction (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (wellWavefunction L n)
      (Real.sqrt (2 / L) * (((n : ℝ) * Real.pi / L) *
        Real.cos ((n : ℝ) * Real.pi * x / L))) x := by
  have hsin : HasDerivAt (fun y : ℝ => Real.sin ((n : ℝ) * Real.pi * y / L))
      (Real.cos ((n : ℝ) * Real.pi * x / L) * ((n : ℝ) * Real.pi / L)) x := by
    have h := (Real.hasDerivAt_sin ((n : ℝ) * Real.pi * x / L)).comp x (hasDerivAt_inner L n x)
    simpa [Function.comp_def] using h
  have h := hsin.const_mul (Real.sqrt (2 / L))
  convert h using 1
  · rfl
  · ring

/-- Value of the first derivative of `ψ_n`.

`ψ_n` 一阶导数的取值。 -/
theorem deriv_wavefunction (L : ℝ) (n : ℕ) (x : ℝ) :
    deriv (wellWavefunction L n) x =
      Real.sqrt (2 / L) * (((n : ℝ) * Real.pi / L) *
        Real.cos ((n : ℝ) * Real.pi * x / L)) :=
  (hasDerivAt_wavefunction L n x).deriv

/-- Second derivative of `ψ_n`.

`ψ_n` 的二阶导数。 -/
theorem hasDerivAt_deriv_wavefunction (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => deriv (wellWavefunction L n) y)
      (-(Real.sqrt (2 / L) * ((n : ℝ) * Real.pi / L) ^ 2) *
        Real.sin ((n : ℝ) * Real.pi * x / L)) x := by
  have hfun : (fun y => deriv (wellWavefunction L n) y) =
      fun y => Real.sqrt (2 / L) * (((n : ℝ) * Real.pi / L) *
        Real.cos ((n : ℝ) * Real.pi * y / L)) := by
    funext y
    exact deriv_wavefunction L n y
  rw [hfun]
  have hcos : HasDerivAt (fun y : ℝ => Real.cos ((n : ℝ) * Real.pi * y / L))
      (-Real.sin ((n : ℝ) * Real.pi * x / L) * ((n : ℝ) * Real.pi / L)) x := by
    have h := (Real.hasDerivAt_cos ((n : ℝ) * Real.pi * x / L)).comp x (hasDerivAt_inner L n x)
    simpa [Function.comp_def] using h
  have h := hcos.const_mul (Real.sqrt (2 / L) * ((n : ℝ) * Real.pi / L))
  convert h using 1
  · funext y
    ring
  · ring

/-- `ψ_n''(x) = -(nπ/L)² ψ_n(x)`.

`ψ_n''(x) = -(nπ/L)² ψ_n(x)`。 -/
theorem deriv_deriv_wavefunction (L : ℝ) (n : ℕ) (x : ℝ) :
    deriv (deriv (wellWavefunction L n)) x =
      -(Real.sqrt (2 / L) * ((n : ℝ) * Real.pi / L) ^ 2) *
        Real.sin ((n : ℝ) * Real.pi * x / L) :=
  (hasDerivAt_deriv_wavefunction L n x).deriv

/-- Inside the well, `ψ_n` satisfies the time-independent Schrödinger equation
with the card's energy `E_n`.

在阱内，`ψ_n` 以卡片能量 `E_n` 满足定态薛定谔方程。 -/
theorem satisfies_schrodinger (h m L : ℝ) (hh : 0 < h) (hm : 0 < m) (hL : 0 < L)
    (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (_hx0 : 0 < x) (_hxL : x < L) :
    -(kineticCoefficient h m) * deriv (deriv (wellWavefunction L n)) x
      = wellEnergy h m L n * wellWavefunction L n x := by
  rw [deriv_deriv_wavefunction]
  have hcoef : (h / (2 * Real.pi)) ^ 2 / (2 * m) * ((n : ℝ) * Real.pi / L) ^ 2
      = wellEnergy h m L n := by
    unfold wellEnergy
    field_simp
    ring
  unfold kineticCoefficient
  calc
    -((h / (2 * Real.pi)) ^ 2 / (2 * m)) *
        (-(Real.sqrt (2 / L) * ((n : ℝ) * Real.pi / L) ^ 2) *
          Real.sin ((n : ℝ) * Real.pi * x / L))
        = ((h / (2 * Real.pi)) ^ 2 / (2 * m) * ((n : ℝ) * Real.pi / L) ^ 2) *
          (Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L)) := by ring
    _ = wellEnergy h m L n *
          (Real.sqrt (2 / L) * Real.sin ((n : ℝ) * Real.pi * x / L)) := by rw [hcoef]
    _ = wellEnergy h m L n * wellWavefunction L n x := by
          unfold wellWavefunction
          ring

/-! ### The zero mode / 零模 -/

/-- The `n = 0` wavefunction is identically zero.

`n = 0` 的波函数恒为零。 -/
theorem zero_mode_identically_zero (L : ℝ) : ∀ x, wellWavefunction L 0 x = 0 := by
  intro x
  simp [wellWavefunction]

/-- The `n = 0` energy is zero.

`n = 0` 的能量为零。 -/
theorem zero_mode_energy (h m L : ℝ) : wellEnergy h m L 0 = 0 := by
  simp [wellEnergy]

/-- The `n = 0` mode has zero norm and therefore is not a normalized state.

`n = 0` 模的范数为零，因此不是归一化态。 -/
theorem zero_mode_not_normalized (L : ℝ) (_hL : 0 < L) :
    ∫ x in (0 : ℝ)..L, (wellWavefunction L 0 x) ^ 2 = 0 ∧
      ¬ (∫ x in (0 : ℝ)..L, (wellWavefunction L 0 x) ^ 2 = 1) := by
  have hzero : ∀ x, (wellWavefunction L 0 x) ^ 2 = 0 := by
    intro x
    rw [zero_mode_identically_zero L x]
    ring
  have hint : (∫ x in (0 : ℝ)..L, (wellWavefunction L 0 x) ^ 2) = 0 := by
    simp [hzero]
  exact ⟨hint, by rw [hint]; norm_num⟩

/-! ### Three-dimensional box / 三维箱 -/

/-- The three-dimensional box energy is positive for positive edge lengths and
positive quantum numbers.

对正边长与正量子数，三维箱能量为正。 -/
theorem boxEnergy_pos {h m a b c : ℝ} (hh : 0 < h) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) {v : BoxIndex}
    (h1 : 1 ≤ v.1) (h2 : 1 ≤ v.2.1) (h3 : 1 ≤ v.2.2) :
    0 < boxEnergy h m a b c v := by
  have hv1 : (0 : ℝ) < (v.1 : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)
  have hv2 : (0 : ℝ) < (v.2.1 : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h2)
  have hv3 : (0 : ℝ) < (v.2.2 : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one h3)
  unfold boxEnergy
  positivity

/-- Three-dimensional positivity stated for named quantum numbers.

用命名量子数陈述的三维正性。 -/
theorem three_dimensional_energy_pos (h m a b c : ℝ) (hh : 0 < h) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (nx ny nz : ℕ)
    (hx : 1 ≤ nx) (hy : 1 ≤ ny) (hz : 1 ≤ nz) :
    0 < boxEnergy h m a b c (nx, ny, nz) :=
  boxEnergy_pos hh hm ha hb hc hx hy hz

/-- In a cube, the distinct triples `(1,1,2)` and `(1,2,1)` have equal energy;
this is a concrete degeneracy.

在立方箱中，不同三元组 `(1,1,2)` 与 `(1,2,1)` 能量相同，构成具体简并。 -/
theorem cube_degeneracy (h m a : ℝ) (_hh : 0 < h) (_hm : 0 < m) (_ha : 0 < a) :
    IsDegenerate3D h m a a a (boxEnergy h m a a a (1, 1, 2)) := by
  have hne : (1, 1, 2) ≠ (1, 2, 1) := by
    intro h
    exact absurd (congrArg (fun v : BoxIndex => v.2.1) h) (by norm_num)
  refine ⟨(1, 1, 2), (1, 2, 1), hne, rfl, ?_⟩
  unfold boxEnergy
  ring

/-! ### Kernel spectral interface / Kernel 谱接口 -/

/-- The shared `SpectralModel` energy at index `n` is the card's `E_{n+1}`.

共享 `SpectralModel` 在索引 `n` 处的能量就是卡片的 `E_{n+1}`。 -/
theorem spectralModel_energy (h m L : ℝ) (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) (n : ℕ) :
    (spectralModel h m L hh hm hL).energy n = wellEnergy h m L (n + 1) := rfl

/-- The shared `SpectralModel` ground level is the card's `E_1`.

共享 `SpectralModel` 的基态能级就是卡片的 `E_1`。 -/
theorem spectralModel_ground (h m L : ℝ) (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    (spectralModel h m L hh hm hL).energy 0 = wellEnergy h m L 1 := rfl

end PIB
