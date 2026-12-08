/-
  ADIABAT — proofs of the general adiabatic invariants.

  The derivation proceeds exactly as in the card.  Differentiating
  `U = n C_V T` and using the reversible adiabatic condition `dU = -p dV`,
  together with the ideal-gas law `p V = n R T`, gives

      C_V * T' = -(R * T / V) * V',

  hence `(log T + (R/C_V) log V)' = 0`.  The mean-value theorem then makes
  `log T + (R/C_V) log V` constant, and exponentiating yields
  `T V^(γ-1) = constant` because `γ - 1 = R/C_V`.  The `p V^γ` and
  `T^γ p^(1-γ)` forms follow algebraically from the ideal-gas law, and the
  finite ratio `T₂/T₁ = (V₁/V₂)^(γ-1)` follows by division.

  本文件给出一般绝热不变量的证明。推导与卡片一致：对 `U = n C_V T` 求导，
  结合可逆绝热条件 `dU = -p dV` 与理想气体状态方程 `p V = n R T`，得到
  `C_V * T' = -(R * T / V) * V'`，从而
  `(log T + (R/C_V) log V)' = 0`。由中值定理，`log T + (R/C_V) log V` 为常数；
  取指数并利用 `γ - 1 = R/C_V` 得 `T V^(γ-1) = 常数`。再由理想气体状态方程
  代数地得到 `p V^γ` 与 `T^γ p^(1-γ)` 形式，并由除法得到有限比值
  `T₂/T₁ = (V₁/V₂)^(γ-1)`。
-/
import Definitions
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace ADIABAT

open ChemLean.Kernel

namespace ReversibleAdiabaticIdealGas

variable (M : ReversibleAdiabaticIdealGas)

/-- The heat-capacity ratio satisfies `γ - 1 = R/C_V`, the card's identity
`γ = C_p/C_V = 1 + R/C_V`.

热容比满足 `γ - 1 = R/C_V`，即卡片的 `γ = C_p/C_V = 1 + R/C_V`。 -/
theorem gamma_sub_one : M.gamma - 1 = M.constants.R / M.C_V := by
  rw [M.gamma_eq]
  ring

/-- The ideal-gas law solved for pressure: `p = n R T / V` at every state.

由理想气体状态方程解出压力：在每个状态 `p = n R T / V`。 -/
theorem pressure_eq (t : ℝ) :
    (M.state t).P = M.n * M.constants.R * (M.state t).T / (M.state t).V := by
  have hV : (M.state t).V ≠ 0 := ne_of_gt (M.state t).V_pos
  have h := M.ideal_gas t
  field_simp [hV] at h ⊢
  linarith

/-- The derivative of internal energy along the process is `n C_V T'`.

沿过程内能的导数为 `n C_V T'`。 -/
theorem U_deriv (t : ℝ) :
    deriv (fun s => (M.state s).U) t =
      M.n * M.C_V * deriv (fun s => (M.state s).T) t := by
  have hcongr : (fun s => (M.state s).U) =ᶠ[nhds t]
      (fun s => M.n * M.C_V * (M.state s).T) :=
    Filter.Eventually.of_forall (fun s => M.internal_energy s)
  rw [hcongr.deriv_eq]
  rw [deriv_const_mul (M.n * M.C_V) (M.T_diff t)]

/-- The differential adiabatic relation in temperature-volume form:
`C_V T' = -(R T / V) V'`.

Given `dU = -p dV`, `U = n C_V T` and `p V = n R T`, dividing by the fixed
amount `n` yields `C_V T' = -(R T / V) V'`.

微分绝热关系的温度—体积形式：`C_V T' = -(R T / V) V'`。由 `dU = -p dV`、
`U = n C_V T` 与 `p V = n R T` 消去固定量 `n` 得到。 -/
theorem adiabatic_ODE (t : ℝ) :
    M.C_V * deriv (fun s => (M.state s).T) t =
      - (M.constants.R * (M.state t).T / (M.state t).V) *
        deriv (fun s => (M.state s).V) t := by
  have hU := M.U_deriv t
  have hRA := M.reversible_adiabatic t
  have hP := M.pressure_eq t
  have hn : M.n ≠ 0 := ne_of_gt M.n_pos
  have hCV : M.C_V ≠ 0 := ne_of_gt M.C_V_pos
  have hV : (M.state t).V ≠ 0 := ne_of_gt (M.state t).V_pos
  rw [hU, hP] at hRA
  field_simp [hn, hCV, hV] at hRA ⊢
  linarith

/-- The logarithmic combination `log T + (R/C_V) log V` has zero derivative.

This is the integrability step: the adiabatic differential relation is
equivalent to the vanishing derivative of the logarithmic invariant.

对数组合 `log T + (R/C_V) log V` 的导数为零。这是可积性步骤：绝热微分关系
等价于该对数不变量的导数为零。 -/
theorem log_deriv_zero (t : ℝ) :
    deriv (fun s => Real.log ((M.state s).T) +
        (M.constants.R / M.C_V) * Real.log ((M.state s).V)) t = 0 := by
  have hTne : (M.state t).T ≠ 0 := ne_of_gt (M.state t).T_pos
  have hVne : (M.state t).V ≠ 0 := ne_of_gt (M.state t).V_pos
  have hCV : M.C_V ≠ 0 := ne_of_gt M.C_V_pos
  have hlogT : HasDerivAt (fun s => Real.log ((M.state s).T))
      (deriv (fun s => (M.state s).T) t / (M.state t).T) t :=
    (M.T_diff t).hasDerivAt.log hTne
  have hlogV : HasDerivAt (fun s => Real.log ((M.state s).V))
      (deriv (fun s => (M.state s).V) t / (M.state t).V) t :=
    (M.V_diff t).hasDerivAt.log hVne
  have hlog : HasDerivAt
      (fun s => Real.log ((M.state s).T) +
        (M.constants.R / M.C_V) * Real.log ((M.state s).V))
      (deriv (fun s => (M.state s).T) t / (M.state t).T +
        (M.constants.R / M.C_V) *
          (deriv (fun s => (M.state s).V) t / (M.state t).V)) t :=
    hlogT.add (hlogV.const_mul (M.constants.R / M.C_V))
  rw [hlog.deriv]
  have hODE := M.adiabatic_ODE t
  have hODE' : M.C_V * deriv (fun s => (M.state s).T) t * (M.state t).V +
      M.constants.R * (M.state t).T * deriv (fun s => (M.state s).V) t = 0 := by
    field_simp [hVne] at hODE
    linarith
  field_simp [hTne, hVne, hCV]
  linarith

/-- The primary differential invariant: `T V^(R/C_V)` is constant along the
process.

主微分不变量：沿过程 `T V^(R/C_V)` 为常数。 -/
theorem TV_invariant (t₀ t : ℝ) :
    (M.state t).T * (M.state t).V ^ (M.constants.R / M.C_V) =
      (M.state t₀).T * (M.state t₀).V ^ (M.constants.R / M.C_V) := by
  have hdiff : Differentiable ℝ (fun s => Real.log ((M.state s).T) +
      (M.constants.R / M.C_V) * Real.log ((M.state s).V)) := by
    exact ((M.T_diff.log (fun s => ne_of_gt (M.state s).T_pos)).add
      ((M.V_diff.log (fun s => ne_of_gt (M.state s).V_pos)).const_mul
        (M.constants.R / M.C_V)))
  have hconst := is_const_of_deriv_eq_zero hdiff (fun s => M.log_deriv_zero s) t₀ t
  have hT0 : 0 < (M.state t₀).T := (M.state t₀).T_pos
  have hV0 : 0 < (M.state t₀).V := (M.state t₀).V_pos
  have hT : 0 < (M.state t).T := (M.state t).T_pos
  have hV : 0 < (M.state t).V := (M.state t).V_pos
  have h_exp_t : Real.exp (Real.log ((M.state t).T) +
      (M.constants.R / M.C_V) * Real.log ((M.state t).V)) =
      (M.state t).T * (M.state t).V ^ (M.constants.R / M.C_V) := by
    rw [Real.exp_add, Real.exp_log hT]
    congr 1
    rw [mul_comm, ← Real.rpow_def_of_pos hV (M.constants.R / M.C_V)]
  have h_exp_0 : Real.exp (Real.log ((M.state t₀).T) +
      (M.constants.R / M.C_V) * Real.log ((M.state t₀).V)) =
      (M.state t₀).T * (M.state t₀).V ^ (M.constants.R / M.C_V) := by
    rw [Real.exp_add, Real.exp_log hT0]
    congr 1
    rw [mul_comm, ← Real.rpow_def_of_pos hV0 (M.constants.R / M.C_V)]
  calc
    (M.state t).T * (M.state t).V ^ (M.constants.R / M.C_V)
        = Real.exp (Real.log ((M.state t).T) +
            (M.constants.R / M.C_V) * Real.log ((M.state t).V)) := h_exp_t.symm
    _ = Real.exp (Real.log ((M.state t₀).T) +
            (M.constants.R / M.C_V) * Real.log ((M.state t₀).V)) := by rw [hconst]
    _ = (M.state t₀).T * (M.state t₀).V ^ (M.constants.R / M.C_V) := h_exp_0

/-- The card's first product: `T V^(γ-1)` is constant along the process.

卡片的第一种乘积：沿过程 `T V^(γ-1)` 为常数。 -/
theorem TV_gamma_invariant (t₀ t : ℝ) :
    (M.state t).T * (M.state t).V ^ (M.gamma - 1) =
      (M.state t₀).T * (M.state t₀).V ^ (M.gamma - 1) := by
  simpa [M.gamma_sub_one] using M.TV_invariant t₀ t

/-- Pointwise identity behind the second product:
`p V^γ = n R (T V^(γ-1))`.

第二种乘积背后的逐点恒等式：`p V^γ = n R (T V^(γ-1))`。 -/
theorem pV_gamma_eq (t : ℝ) :
    (M.state t).P * (M.state t).V ^ M.gamma =
      M.n * M.constants.R *
        ((M.state t).T * (M.state t).V ^ (M.gamma - 1)) := by
  have hV : 0 < (M.state t).V := (M.state t).V_pos
  have hsplit : (M.state t).V ^ M.gamma =
      (M.state t).V ^ (M.gamma - 1) * (M.state t).V := by
    have hγ : M.gamma = (M.gamma - 1) + 1 := by ring
    conv_lhs => rw [hγ]
    rw [Real.rpow_add hV, Real.rpow_one]
  rw [hsplit]
  calc
    (M.state t).P * ((M.state t).V ^ (M.gamma - 1) * (M.state t).V)
        = (M.state t).P * (M.state t).V *
            (M.state t).V ^ (M.gamma - 1) := by ring
    _ = (M.n * M.constants.R * (M.state t).T) *
            (M.state t).V ^ (M.gamma - 1) := by rw [M.ideal_gas t]
    _ = M.n * M.constants.R *
            ((M.state t).T * (M.state t).V ^ (M.gamma - 1)) := by ring

/-- The card's second product: `p V^γ` is constant along the process.

卡片的第二种乘积：沿过程 `p V^γ` 为常数。 -/
theorem pV_gamma_invariant (t₀ t : ℝ) :
    (M.state t).P * (M.state t).V ^ M.gamma =
      (M.state t₀).P * (M.state t₀).V ^ M.gamma := by
  rw [M.pV_gamma_eq t, M.pV_gamma_eq t₀, M.TV_gamma_invariant t₀ t]

/-- Pointwise identity behind the third product:
`T^γ p^(1-γ) = (n R)^(1-γ) (T V^(γ-1))`.

第三种乘积背后的逐点恒等式：
`T^γ p^(1-γ) = (n R)^(1-γ) (T V^(γ-1))`。 -/
theorem Tp_product_eq (t : ℝ) :
    (M.state t).T ^ M.gamma * (M.state t).P ^ (1 - M.gamma) =
      (M.n * M.constants.R) ^ (1 - M.gamma) *
        ((M.state t).T * (M.state t).V ^ (M.gamma - 1)) := by
  have hT : 0 < (M.state t).T := (M.state t).T_pos
  have hV : 0 < (M.state t).V := (M.state t).V_pos
  have hnR : 0 < M.n * M.constants.R := mul_pos M.n_pos M.constants.R_pos
  have hP := M.pressure_eq t
  have hdiv : ((M.n * M.constants.R * (M.state t).T) / (M.state t).V) ^ (1 - M.gamma) =
      ((M.n * M.constants.R) ^ (1 - M.gamma) * (M.state t).T ^ (1 - M.gamma)) /
        (M.state t).V ^ (1 - M.gamma) := by
    rw [Real.div_rpow (le_of_lt (mul_pos hnR hT)) (le_of_lt hV)]
    rw [Real.mul_rpow (le_of_lt hnR) (le_of_lt hT)]
  have hTpow : (M.state t).T ^ M.gamma * (M.state t).T ^ (1 - M.gamma) =
      (M.state t).T := by
    rw [← Real.rpow_add hT, show M.gamma + (1 - M.gamma) = 1 by ring,
      Real.rpow_one]
  have hVpow : (M.state t).V ^ (1 - M.gamma) *
      (M.state t).V ^ (M.gamma - 1) = 1 := by
    rw [← Real.rpow_add hV, show (1 - M.gamma) + (M.gamma - 1) = 0 by ring,
      Real.rpow_zero]
  have hVpow_pos : 0 < (M.state t).V ^ (1 - M.gamma) :=
    Real.rpow_pos_of_pos hV (1 - M.gamma)
  calc
    (M.state t).T ^ M.gamma * (M.state t).P ^ (1 - M.gamma)
        = (M.state t).T ^ M.gamma *
            (((M.n * M.constants.R) ^ (1 - M.gamma) *
              (M.state t).T ^ (1 - M.gamma)) /
                (M.state t).V ^ (1 - M.gamma)) := by
          rw [hP, hdiv]
    _ = (M.n * M.constants.R) ^ (1 - M.gamma) *
          ((M.state t).T ^ M.gamma * (M.state t).T ^ (1 - M.gamma)) /
            (M.state t).V ^ (1 - M.gamma) := by ring
    _ = (M.n * M.constants.R) ^ (1 - M.gamma) * (M.state t).T /
            (M.state t).V ^ (1 - M.gamma) := by rw [hTpow]
    _ = (M.n * M.constants.R) ^ (1 - M.gamma) * (M.state t).T *
            (M.state t).V ^ (M.gamma - 1) := by
          rw [div_eq_iff (ne_of_gt hVpow_pos)]
          calc
            (M.n * M.constants.R) ^ (1 - M.gamma) * (M.state t).T =
                (M.n * M.constants.R) ^ (1 - M.gamma) * (M.state t).T * 1 := by ring
            _ = (M.n * M.constants.R) ^ (1 - M.gamma) * (M.state t).T *
                  ((M.state t).V ^ (1 - M.gamma) *
                    (M.state t).V ^ (M.gamma - 1)) := by rw [hVpow]
            _ = ((M.n * M.constants.R) ^ (1 - M.gamma) * (M.state t).T *
                    (M.state t).V ^ (M.gamma - 1)) *
                  (M.state t).V ^ (1 - M.gamma) := by ring
    _ = (M.n * M.constants.R) ^ (1 - M.gamma) *
          ((M.state t).T * (M.state t).V ^ (M.gamma - 1)) := by ring

/-- The card's third product: `T^γ p^(1-γ)` is constant along the process.

卡片的第三种乘积：沿过程 `T^γ p^(1-γ)` 为常数。 -/
theorem Tp_invariant (t₀ t : ℝ) :
    (M.state t).T ^ M.gamma * (M.state t).P ^ (1 - M.gamma) =
      (M.state t₀).T ^ M.gamma * (M.state t₀).P ^ (1 - M.gamma) := by
  rw [M.Tp_product_eq t, M.Tp_product_eq t₀, M.TV_gamma_invariant t₀ t]

/-- The finite ratio form: `T₂/T₁ = (V₁/V₂)^(γ-1)`.

有限比值形式：`T₂/T₁ = (V₁/V₂)^(γ-1)`。 -/
theorem temperature_ratio (t₀ t : ℝ) :
    (M.state t).T / (M.state t₀).T =
      ((M.state t₀).V / (M.state t).V) ^ (M.gamma - 1) := by
  have hTV := M.TV_gamma_invariant t₀ t
  have hT0 : 0 < (M.state t₀).T := (M.state t₀).T_pos
  have hV0 : 0 < (M.state t₀).V := (M.state t₀).V_pos
  have hV : 0 < (M.state t).V := (M.state t).V_pos
  have hVpow : 0 < (M.state t).V ^ (M.gamma - 1) :=
    Real.rpow_pos_of_pos hV (M.gamma - 1)
  have hdiv : (M.state t).T / (M.state t₀).T =
      (M.state t₀).V ^ (M.gamma - 1) / (M.state t).V ^ (M.gamma - 1) := by
    rw [div_eq_div_iff (ne_of_gt hT0) (ne_of_gt hVpow)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hTV
  rw [hdiv, ← Real.div_rpow (le_of_lt hV0) (le_of_lt hV) (M.gamma - 1)]

/-- On an expansion (`V(t₀) < V(t)`) with `γ > 1`, the adiabatic process cools:
`T(t) < T(t₀)`.

在膨胀 `V(t₀) < V(t)` 且 `γ > 1` 时，绝热过程降温：`T(t) < T(t₀)`。 -/
theorem cooling_on_expansion (hγ : 1 < M.gamma) {t₀ t : ℝ}
    (hV : (M.state t₀).V < (M.state t).V) :
    (M.state t).T < (M.state t₀).T := by
  have hratio := M.temperature_ratio t₀ t
  have hγ1 : 0 < M.gamma - 1 := sub_pos.mpr hγ
  have hV0 : 0 < (M.state t₀).V := (M.state t₀).V_pos
  have hVt : 0 < (M.state t).V := (M.state t).V_pos
  have hT0 : 0 < (M.state t₀).T := (M.state t₀).T_pos
  have hrpos : 0 < (M.state t₀).V / (M.state t).V := div_pos hV0 hVt
  have hrlt : (M.state t₀).V / (M.state t).V < 1 := (div_lt_one hVt).mpr hV
  have hpow : ((M.state t₀).V / (M.state t).V) ^ (M.gamma - 1) < 1 :=
    Real.rpow_lt_one (le_of_lt hrpos) hrlt hγ1
  have hquot : (M.state t).T / (M.state t₀).T < 1 := by
    rw [hratio]
    exact hpow
  exact (div_lt_one hT0).mp hquot

/-- Contrast with isothermal behavior: at the same expanded volume, the
adiabatic pressure is lower than the pressure of an isothermal ideal-gas
process starting from the same `T(t₀)`, namely `n R T(t₀) / V(t)`.

与等温行为的对比：在相同膨胀后体积处，绝热压力低于从同一 `T(t₀)` 出发的
等温理想气体压力 `n R T(t₀) / V(t)`。 -/
theorem adiabatic_pressure_lt_isothermal (hγ : 1 < M.gamma) {t₀ t : ℝ}
    (hV : (M.state t₀).V < (M.state t).V) :
    (M.state t).P < M.n * M.constants.R * (M.state t₀).T / (M.state t).V := by
  have hcool := M.cooling_on_expansion hγ hV
  have hnR : 0 < M.n * M.constants.R := mul_pos M.n_pos M.constants.R_pos
  have hVt : 0 < (M.state t).V := (M.state t).V_pos
  rw [M.pressure_eq t]
  exact div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left hcool hnR) hVt

end ReversibleAdiabaticIdealGas

end ADIABAT
