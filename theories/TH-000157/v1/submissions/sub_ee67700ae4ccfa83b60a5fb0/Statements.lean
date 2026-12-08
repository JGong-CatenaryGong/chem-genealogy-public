/-
  PIB — main statements for the particle in an infinite square well.

  The primary theorem `PIB.spectrum_and_nodes` bundles the card's
  one-dimensional content for `h, m, L > 0`:

  * every positive level is strictly positive: `E_n > 0` for `n ≥ 1`;
  * the spectrum is nondegenerate: `E_n = E_k ↔ n = k` for positive `n, k`;
  * the impenetrable walls impose `ψ_n(0) = ψ_n(L) = 0`;
  * the interior zeros of `ψ_n` are exactly `x = k L / n`, `1 ≤ k < n`;
  * there are exactly `n - 1` interior nodes;
  * the eigenfunctions are normalized: `∫₀^L |ψ_n|² dx = 1`.

  `PIB.ground_state` records `E_1 = h²/(8mL²) > 0` and minimality.
  `PIB.schrodinger_eigenvalue` records the pointwise eigenvalue relation
  `-(ħ²/2m) ψ_n'' = E_n ψ_n` inside the well.  `PIB.zero_mode_excluded`
  records that `n = 0` gives the zero function with zero norm.
  `PIB.three_dimensional_box` records positivity of the box energy and the
  concrete degenerate cube triples `(1,1,2)` and `(1,2,1)`.

  主定理 `PIB.spectrum_and_nodes` 在 `h, m, L > 0` 下汇总卡片的一维内容：
  每个正能级严格为正；正能级之间 `E_n = E_k ↔ n = k`（无简并）；不可穿透壁
  给出 `ψ_n(0) = ψ_n(L) = 0`；内部零点恰为 `x = k L / n`（`1 ≤ k < n`）；
  内部节点恰有 `n - 1` 个；本征函数归一化 `∫₀^L |ψ_n|² dx = 1`。
  `PIB.ground_state` 记录 `E_1 = h²/(8mL²) > 0` 及其最小性；
  `PIB.schrodinger_eigenvalue` 记录阱内逐点本征关系
  `-(ħ²/2m) ψ_n'' = E_n ψ_n`；`PIB.zero_mode_excluded` 记录 `n = 0`
  给出零函数、零范数；`PIB.three_dimensional_box` 记录三维箱能量正性与
  立方箱中 `(1,1,2)`、`(1,2,1)` 的具体简并。
-/
import Proofs

namespace PIB

open scoped Interval

/-- **Primary result**: the one-dimensional infinite-well spectrum, boundary
conditions, nodal structure and normalization.

For `h, m, L > 0` and every `n ≥ 1`, `E_n > 0`; positive levels are
nondegenerate; `ψ_n(0) = ψ_n(L) = 0`; the interior zeros of `ψ_n` are exactly
the set `{k L / n | 1 ≤ k < n}` of cardinality `n - 1`; and
`∫₀^L |ψ_n|² dx = 1`.

**主结果**：一维无限深势阱的能谱、边界条件、节点结构与归一化。
对 `h, m, L > 0` 与每个 `n ≥ 1`，`E_n > 0`；正能级无简并；
`ψ_n(0) = ψ_n(L) = 0`；`ψ_n` 的内部零点恰为基数 `n - 1` 的集合
`{k L / n | 1 ≤ k < n}`；且 `∫₀^L |ψ_n|² dx = 1`。 -/
theorem spectrum_and_nodes (h m L : ℝ) (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    (∀ n : ℕ, 1 ≤ n → 0 < wellEnergy h m L n) ∧
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k →
      (wellEnergy h m L n = wellEnergy h m L k ↔ n = k)) ∧
    (∀ n : ℕ, 1 ≤ n → wellWavefunction L n 0 = 0 ∧ wellWavefunction L n L = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, 0 < x → x < L →
      (wellWavefunction L n x = 0 ↔ x ∈ interiorNodeSet L n)) ∧
    (∀ n : ℕ, 1 ≤ n → (interiorNodeSet L n).card = n - 1) ∧
    (∀ n : ℕ, 1 ≤ n → ∫ x in (0 : ℝ)..L, (wellWavefunction L n x) ^ 2 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    exact wellEnergy_pos hh hm hL hn
  · intro n k hn hk
    exact wellEnergy_eq_iff hh hm hL hn hk
  · intro n hn
    exact ⟨wavefunction_zero_at_zero L n, wavefunction_zero_at_L L n (ne_of_gt hL)⟩
  · intro n hn x hx0 hxL
    exact wavefunction_zero_iff_mem_interiorNodeSet L hL hn hx0 hxL
  · intro n hn
    exact interiorNodeSet_card L hL n hn
  · intro n hn
    exact wavefunction_normalized L hL n hn

/-- **Ground state**: `E_1 = h²/(8mL²)`, it is strictly positive, and it is
the least level of the one-dimensional spectrum.

**基态**：`E_1 = h²/(8mL²)`，严格为正，并且是一维谱中的最低能级。 -/
theorem ground_state (h m L : ℝ) (hh : 0 < h) (hm : 0 < m) (hL : 0 < L) :
    wellEnergy h m L 1 = h ^ 2 / (8 * m * L ^ 2) ∧
      0 < wellEnergy h m L 1 ∧
      ∀ n : ℕ, 1 ≤ n → wellEnergy h m L 1 ≤ wellEnergy h m L n :=
  ⟨wellEnergy_one h m L, wellEnergy_ground_pos hh hm hL,
    fun _n hn => wellEnergy_ground_le hh hm hL hn⟩

/-- **Schrödinger eigenvalue relation**: inside the well,
`-(ħ²/2m) ψ_n''(x) = E_n ψ_n(x)` for every `n ≥ 1` and `0 < x < L`.

**薛定谔本征关系**：在阱内，对每个 `n ≥ 1` 与 `0 < x < L`，
`-(ħ²/2m) ψ_n''(x) = E_n ψ_n(x)`。 -/
theorem schrodinger_eigenvalue (h m L : ℝ) (hh : 0 < h) (hm : 0 < m) (hL : 0 < L)
    (n : ℕ) (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hxL : x < L) :
    -(kineticCoefficient h m) * deriv (deriv (wellWavefunction L n)) x
      = wellEnergy h m L n * wellWavefunction L n x :=
  satisfies_schrodinger h m L hh hm hL n hn hx0 hxL

/-- **Exclusion of `n = 0`**: the zero mode is identically zero, has energy
zero, has zero norm, and is therefore not a normalized state.

**排除 `n = 0`**：零模恒为零、能量为零、范数为零，因此不是归一化态。 -/
theorem zero_mode_excluded (h m L : ℝ) (hL : 0 < L) :
    (∀ x, wellWavefunction L 0 x = 0) ∧
    wellEnergy h m L 0 = 0 ∧
    (∫ x in (0 : ℝ)..L, (wellWavefunction L 0 x) ^ 2 = 0) ∧
    ¬ (∫ x in (0 : ℝ)..L, (wellWavefunction L 0 x) ^ 2 = 1) := by
  refine ⟨zero_mode_identically_zero L, zero_mode_energy h m L, ?_, ?_⟩
  · exact (zero_mode_not_normalized L hL).1
  · exact (zero_mode_not_normalized L hL).2

/-- **Three-dimensional box**: the box energy is positive for all positive
quantum-number triples, and in a cube the distinct triples `(1,1,2)` and
`(1,2,1)` are degenerate.

**三维箱**：对所有正量子数三元组，箱能量为正；在立方箱中，不同三元组
`(1,1,2)` 与 `(1,2,1)` 简并。 -/
theorem three_dimensional_box (h m a b c : ℝ) (hh : 0 < h) (hm : 0 < m)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (∀ nx ny nz : ℕ, 1 ≤ nx → 1 ≤ ny → 1 ≤ nz →
      0 < boxEnergy h m a b c (nx, ny, nz)) ∧
    IsDegenerate3D h m a a a (boxEnergy h m a a a (1, 1, 2)) := by
  refine ⟨?_, ?_⟩
  · intro nx ny nz hx hy hz
    exact three_dimensional_energy_pos h m a b c hh hm ha hb hc nx ny nz hx hy hz
  · exact cube_degeneracy h m a hh hm ha

/-! ### Concrete non-vacuity witnesses / 具体非空性见证 -/

/-- Concrete ground-state witness at `h = m = L = 1`: `E_1 = 1/8 > 0` and
`E_1 ≤ E_2`.

具体基态见证：`h = m = L = 1` 时 `E_1 = 1/8 > 0` 且 `E_1 ≤ E_2`。 -/
theorem ground_state_witness :
    wellEnergy 1 1 1 1 = 1 / 8 ∧ 0 < wellEnergy 1 1 1 1 ∧
      wellEnergy 1 1 1 1 ≤ wellEnergy 1 1 1 2 := by
  norm_num [wellEnergy]

/-- Concrete Schrödinger witness at `h = m = L = 1`, `n = 1`, `x = 1/2`.

具体薛定谔见证：`h = m = L = 1`、`n = 1`、`x = 1/2`。 -/
theorem schrodinger_witness :
    -(kineticCoefficient 1 1) * deriv (deriv (wellWavefunction 1 1)) (1 / 2)
      = wellEnergy 1 1 1 1 * wellWavefunction 1 1 (1 / 2) :=
  satisfies_schrodinger 1 1 1 (by norm_num) (by norm_num) (by norm_num) 1 (by norm_num)
    (by norm_num) (by norm_num)

/-- Concrete zero-mode witness at `h = m = L = 1`.

具体零模见证：`h = m = L = 1`。 -/
theorem zero_mode_witness :
    wellWavefunction 1 0 (1 / 2) = 0 ∧
      wellEnergy 1 1 1 0 = 0 ∧
      (∫ x in (0 : ℝ)..1, (wellWavefunction 1 0 x) ^ 2 = 0) ∧
      ¬ (∫ x in (0 : ℝ)..1, (wellWavefunction 1 0 x) ^ 2 = 1) := by
  have h := zero_mode_excluded 1 1 1 (by norm_num)
  exact ⟨h.1 (1 / 2), h.2.1, h.2.2.1, h.2.2.2⟩

/-- Concrete three-dimensional witness in the unit cube: positivity at
`(1,1,1)` and degeneracy of `(1,1,2)` with `(1,2,1)`.

单位立方箱中的具体三维见证：`(1,1,1)` 的能量为正，且 `(1,1,2)` 与
`(1,2,1)` 简并。 -/
theorem three_dimensional_witness :
    0 < boxEnergy 1 1 1 1 1 (1, 1, 1) ∧
      IsDegenerate3D 1 1 1 1 1 (boxEnergy 1 1 1 1 1 (1, 1, 2)) := by
  constructor
  · norm_num [boxEnergy]
  · exact cube_degeneracy 1 1 1 (by norm_num) (by norm_num) (by norm_num)

end PIB
