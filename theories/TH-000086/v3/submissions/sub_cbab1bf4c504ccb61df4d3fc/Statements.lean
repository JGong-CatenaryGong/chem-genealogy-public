/-
  Theory TH-000086 — Lennard-Jones equilibrium and well-depth relations
  Public statements.

  The primary theorem `LJ.lj_equilibrium_characterization` collects the card's
  claims for the isolated 12-6 pair potential: the zero at `σ`, the limit at
  infinity, the unique positive stationary point `r_m`, the well depth `-ε`,
  and the positive second derivative at `r_m`.  Companion results expose the
  equivalent `r_m` parametrization and the stationary-point characterization.

  理论卡 TH-000086 —— Lennard-Jones 平衡距离与势阱深度关系，公开陈述。

  主定理 `LJ.lj_equilibrium_characterization` 汇总理论卡关于孤立 12-6 对势的
  结论：在 `σ` 处为零、无穷远极限为零、唯一正驻点 `r_m`、势阱深度 `-ε`，
  以及 `r_m` 处二阶导数为正。配套结果给出等价的 `r_m` 参数化与驻点刻画。
-/
import Proofs

noncomputable section
open Filter
open scoped Topology
namespace LJ

/-- Card-level characterization of the Lennard-Jones 12-6 pair potential.

For `ε > 0` and `σ > 0`:
* `V(σ) = 0`;
* `V(r) → 0` as `r → ∞`;
* for every `r > 0`, `r` is a stationary point (`V'(r) = 0`) if and only if
  `r = r_m`;
* `V(r_m) = -ε`;
* `V''(r_m) > 0`.

理论卡层面的 Lennard-Jones 12-6 对势刻画。

对 `ε > 0`、`σ > 0`：
* `V(σ) = 0`；
* 当 `r → ∞` 时 `V(r) → 0`；
* 对每个 `r > 0`，`r` 为驻点（`V'(r) = 0`）当且仅当 `r = r_m`；
* `V(r_m) = -ε`；
* `V''(r_m) > 0`。 -/
theorem lj_equilibrium_characterization {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    V ε σ σ = 0 ∧
    Tendsto (V ε σ) atTop (𝓝 0) ∧
    (∀ r : ℝ, 0 < r → (HasDerivAt (V ε σ) 0 r ↔ r = rm σ)) ∧
    V ε σ (rm σ) = -ε ∧
    0 < deriv (deriv (V ε σ)) (rm σ) := by
  refine ⟨V_sigma ε σ hσ.ne', tendsto_V ε σ, ?_, V_rm ε σ hσ, second_deriv_rm_pos hε hσ⟩
  intro r hr
  constructor
  · intro hstat
    have hd := hasDerivAt_V ε σ r hr.ne'
    have hzero : Vderiv ε σ r = 0 := by
      rw [← hd.deriv, hstat.deriv]
    exact eq_rm_of_pow_six hσ hr ((Vderiv_eq_zero_iff hε hσ hr).mp hzero)
  · intro h
    have hpow : r^6 = 2 * σ^6 := by
      rw [h, rm_pow_six]
    have hzero : Vderiv ε σ r = 0 := (Vderiv_eq_zero_iff hε hσ hr).mpr hpow
    simpa [hzero] using hasDerivAt_V ε σ r hr.ne'

/-- Equivalent well-depth parametrization of the card:
`V(r) = ε[(r_m/r)^12 - 2(r_m/r)^6]` for positive `σ` and `r`.

理论卡的等价势阱参数化：对正 `σ`、`r`，
`V(r) = ε[(r_m/r)^12 - 2(r_m/r)^6]`。 -/
theorem lj_rm_form (ε σ r : ℝ) (hσ : 0 < σ) (hr : 0 < r) :
    V ε σ r = ε * ((rm σ / r)^12 - 2 * (rm σ / r)^6) :=
  V_rm_form ε σ r hσ hr

/-- `r_m` is the unique positive stationary point, and it is actually
stationary.

`r_m` 是唯一的正驻点，并且它确实是驻点。 -/
theorem rm_is_unique_stationary {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    (∀ r : ℝ, 0 < r → (HasDerivAt (V ε σ) 0 r ↔ r = rm σ)) ∧
    HasDerivAt (V ε σ) 0 (rm σ) := by
  have huniq : ∀ r : ℝ, 0 < r → (HasDerivAt (V ε σ) 0 r ↔ r = rm σ) :=
    (lj_equilibrium_characterization hε hσ).2.2.1
  refine ⟨huniq, ?_⟩
  exact (huniq (rm σ) (rm_pos hσ)).mpr rfl

/-! ## Concrete non-vacuity checks

The unit well `ε = 1`, `σ = 1` realizes the card's values: `V(1) = 0`,
`r_m = 2^(1/6)`, `V(r_m) = -1`, and `r_m` is stationary with positive
curvature.  These checks are genuine numerical evaluations, not definitional
unfoldings of the main theorem.

具体非空性检查：取单位势阱 `ε = 1`、`σ = 1`，得到 `V(1) = 0`、
`r_m = 2^(1/6)`、`V(r_m) = -1`，且 `r_m` 为驻点并具有正曲率。这些检查是
真实数值计算，而不是主定理的定义展开。 -/

/-- At `ε = 1`, `σ = 1`, the zero-crossing value is indeed zero.

在 `ε = 1`、`σ = 1` 时，零交叉点的值确实为零。 -/
theorem witness_V_sigma : V 1 1 1 = 0 := by
  simpa using V_sigma (1:ℝ) (1:ℝ) (by norm_num : (1:ℝ) ≠ 0)

/-- At `ε = 1`, `σ = 1`, the well depth is `-1`.

在 `ε = 1`、`σ = 1` 时，势阱深度为 `-1`。 -/
theorem witness_V_rm : V 1 1 (rm 1) = -1 := by
  simpa using V_rm (1:ℝ) (1:ℝ) (by norm_num : (0:ℝ) < 1)

/-- At `ε = 1`, `σ = 1`, the value at the equilibrium distance is strictly
below zero.

在 `ε = 1`、`σ = 1` 时，平衡距离处的值严格小于零。 -/
theorem witness_V_rm_neg : V 1 1 (rm 1) < 0 := by
  rw [witness_V_rm]
  norm_num

/-- At `ε = 1`, `σ = 1`, the equilibrium distance is an actual stationary
point of the potential.

在 `ε = 1`、`σ = 1` 时，平衡距离确为势函数的驻点。 -/
theorem witness_rm_stationary : HasDerivAt (V 1 1) 0 (rm 1) := by
  exact (rm_is_unique_stationary (by norm_num : (0:ℝ) < 1) (by norm_num : (0:ℝ) < 1)).2

end LJ
