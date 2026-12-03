import Proofs.Derivation

/-!
# 性质：覆盖度的界与严格单调性 / Properties: bounds and strict monotonicity of the coverage

【中文】卡片结论 `0 ≤ θ(P) < 1`（`P ≥ 0`）与“`θ` 在 `P ≥ 0` 上严格递增”。两条结论对每个
`K > 0` 成立，证明只用到有序域的代数性质（`div_nonneg`、`div_lt_one₀`、`div_lt_div_iff₀`），
不是定义展开。

[English] The card conclusions `0 ≤ θ(P) < 1` (`P ≥ 0`) and “`θ` is strictly increasing on `P ≥ 0`”.
Both hold for every `K > 0`; the proofs use only ordered-field algebra (`div_nonneg`,
`div_lt_one₀`, `div_lt_div_iff₀`) and are not definitional unfoldings.
-/

namespace Langmuir

/-- 【中文】覆盖度非负：`0 ≤ θ(P)`（`K > 0`，`P ≥ 0`）。
[English] The coverage is nonnegative: `0 ≤ θ(P)` for `K > 0` and `P ≥ 0`. -/
theorem theta_nonneg {K P : ℝ} (hK : 0 < K) (hP : 0 ≤ P) : 0 ≤ theta K P :=
  div_nonneg (mul_nonneg hK.le hP) (one_add_mul_pos_of_nonneg hK hP).le

/-- 【中文】覆盖度小于 1（单分子层饱和值）：`θ(P) < 1`（`K > 0`，`P ≥ 0`）。
[English] The coverage stays below the monolayer saturation value: `θ(P) < 1` for `K > 0`, `P ≥ 0`. -/
theorem theta_lt_one {K P : ℝ} (hK : 0 < K) (hP : 0 ≤ P) : theta K P < 1 := by
  unfold theta
  rw [div_lt_one₀ (one_add_mul_pos_of_nonneg hK hP)]
  have hKP : 0 ≤ K * P := mul_nonneg hK.le hP
  linarith

/--
【中文】`θ` 在 `[0, ∞)` 上严格递增：对 `0 ≤ x < y` 有 `θ(x) < θ(y)`。
[English] `θ` is strictly increasing on `[0, ∞)`: `θ(x) < θ(y)` whenever `0 ≤ x < y`.
-/
theorem theta_strictMonoOn {K : ℝ} (hK : 0 < K) : StrictMonoOn (theta K) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hKx := one_add_mul_pos_of_nonneg hK hx
  have hKy := one_add_mul_pos_of_nonneg hK hy
  have hlt : K * x < K * y := mul_lt_mul_of_pos_left hxy hK
  unfold theta
  rw [div_lt_div_iff₀ hKx hKy]
  -- `K·x·(1 + K·y) < K·y·(1 + K·x)`，因为两边的 `K²·x·y` 相消。
  nlinarith [hlt]

end Langmuir
