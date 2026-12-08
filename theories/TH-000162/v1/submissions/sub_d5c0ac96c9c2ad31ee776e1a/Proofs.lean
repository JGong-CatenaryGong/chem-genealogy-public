/-
  TH-000162 — Kinetic Theory of Ideal Gases and Monatomic Internal Energy
  Proofs module.

  The mathematical development follows the theory card.

  1. The three cartesian mean-square components add up to the mean square speed,
     and isotropy forces each of them to equal one third of it.
  2. Each wall receives the elastic-collision momentum flux `(N/V) m ⟨v_c²⟩`, so
     the sum of the three axis pressures equals `(N/V) m ⟨v²⟩`.  Isotropy makes
     the three axis pressures equal to the gas pressure `p`, hence
     `3 p = (N/V) m ⟨v²⟩` and `p V = ⅓ N m ⟨v²⟩`.
  3. Combining `p V = ⅓ N m ⟨v²⟩` with the ideal-gas equation `p V = N k_B T`
     and cancelling `N` gives `K̄ = ½ m ⟨v²⟩ = (3/2) k_B T`.
  4. Therefore `U = N K̄ = (3/2) N k_B T`, and using `R = N_A k_B` and
     `n = N / N_A` also `U = (3/2) n R T`.
  5. Solving `m ⟨v²⟩ = 3 k_B T` for the mean square speed gives
     `v_rms = √⟨v²⟩ = √(3 k_B T / m)`, which is positive for `T > 0`, `m > 0`.

  The derivation never postulates the pressure: `pressure` is *defined* from the
  molecular velocities through the elastic-collision momentum flux, and the
  relation `p V = ⅓ N m ⟨v²⟩` is a theorem.  The ideal-gas equation of state
  `p V = N k_B T` enters as the explicit hypothesis `hideal`, exactly as the
  card's phrase "combining this with `pV = N k_B T`" requires; it is not derived
  here (see `report.json.premise_gaps`).

  理论卡 TH-000162 —— 理想气体动理论与单原子内能，证明模块。

  数学论证按理论卡展开。

  1. 三个笛卡尔分量均方值之和等于均方速率，各向同性迫使每个分量等于其三分之一。
  2. 每面器壁受到弹性碰撞动量流通量 `(N/V) m ⟨v_c²⟩`，因此三个轴向压强之和
     等于 `(N/V) m ⟨v²⟩`。各向同性使三个轴向压强都等于气体压强 `p`，故
     `3 p = (N/V) m ⟨v²⟩`，即 `p V = ⅓ N m ⟨v²⟩`。
  3. 将 `p V = ⅓ N m ⟨v²⟩` 与理想气体方程 `p V = N k_B T` 结合并消去 `N`，
     得 `K̄ = ½ m ⟨v²⟩ = (3/2) k_B T`。
  4. 因此 `U = N K̄ = (3/2) N k_B T`；再由 `R = N_A k_B` 与 `n = N / N_A` 得
     `U = (3/2) n R T`。
  5. 由 `m ⟨v²⟩ = 3 k_B T` 解出均方速率，得
     `v_rms = √⟨v²⟩ = √(3 k_B T / m)`；当 `T > 0`、`m > 0` 时为正。

  推导从未假定压强：`pressure` 由分子速度通过弹性碰撞动量流通量*定义*，
  `p V = ⅓ N m ⟨v²⟩` 是定理。理想气体状态方程 `p V = N k_B T` 作为显式假设
  `hideal` 进入，正对应理论卡中“结合 `pV = N k_B T`”的说法；它不在此处推导
  （见 `report.json.premise_gaps`）。
-/
import Definitions

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false

noncomputable section

namespace IdealGas

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-! ### From molecular motion to pressure

分子运动到压强 -/

/-- The three axis pressures add up to the total momentum flux `(N/V) m ⟨v²⟩`.
This is the algebraic form of the elastic-collision momentum balance: the wall
normal to axis `c` receives `(N/V) m ⟨v_c²⟩`, and the three components exhaust
the mean square speed.

三个轴向压强之和等于总动量流通量 `(N/V) m ⟨v²⟩`。这是弹性碰撞动量平衡的
代数形式：法向为 `c` 轴的器壁受到 `(N/V) m ⟨v_c²⟩`，三个分量恰好穷尽均方速率。 -/
theorem sum_axisPressure (m V : ℝ) (v : Velocity ι) :
    ∑ c : Fin 3, axisPressure m V v c
      = (Fintype.card ι : ℝ) / V * m * meanSquareSpeed v := by
  unfold axisPressure
  rw [← Finset.mul_sum, ← meanSquareSpeed_eq_sum_components]

/-- For an isotropic gas all three axis pressures coincide: the gas pressure is
the pressure on every wall.

对各向同性气体，三个轴向压强相等：气体压强就是每一面器壁上的压强。 -/
theorem pressure_eq_axisPressure (m V : ℝ) (v : Velocity ι) (hiso : Isotropic v)
    (c : Fin 3) : pressure m V v = axisPressure m V v c := by
  unfold pressure axisPressure
  rw [meanSquareComponent_of_isotropic v hiso 0,
    meanSquareComponent_of_isotropic v hiso c]

/-- Since the three axis pressures are equal to `p`, the momentum balance reads
`3 p = (N/V) m ⟨v²⟩`.

由于三个轴向压强都等于 `p`，动量平衡给出 `3 p = (N/V) m ⟨v²⟩`。 -/
theorem three_mul_pressure (m V : ℝ) (v : Velocity ι) (hiso : Isotropic v) :
    3 * pressure m V v = (Fintype.card ι : ℝ) / V * m * meanSquareSpeed v := by
  have hsum : (∑ c : Fin 3, axisPressure m V v c) = 3 * pressure m V v := by
    rw [Fin.sum_univ_three,
      ← pressure_eq_axisPressure m V v hiso 0,
      ← pressure_eq_axisPressure m V v hiso 1,
      ← pressure_eq_axisPressure m V v hiso 2]
    ring
  rw [← hsum]
  exact sum_axisPressure m V v

/-- **Kinetic derivation of the ideal-gas pressure relation.**  For an isotropic
elastic-collision gas the pressure satisfies `p V = ⅓ N m ⟨v²⟩`; the pressure is
not postulated but derived from the molecular motion.

**理想气体压强关系的动理论推导。** 对各向同性弹性碰撞气体，压强满足
`p V = ⅓ N m ⟨v²⟩`；压强不是假设的，而是由分子运动导出的。 -/
theorem pressure_relation (m V : ℝ) (v : Velocity ι) (hV : 0 < V)
    (hiso : Isotropic v) :
    pressure m V v * V = (1 / 3) * (Fintype.card ι : ℝ) * m * meanSquareSpeed v := by
  have hVne : V ≠ 0 := ne_of_gt hV
  have h3 : 3 * pressure m V v =
      (Fintype.card ι : ℝ) / V * m * meanSquareSpeed v :=
    three_mul_pressure m V v hiso
  have hV3 : 3 * (pressure m V v * V) =
      (Fintype.card ι : ℝ) * m * meanSquareSpeed v := by
    have h := congrArg (fun x => x * V) h3
    field_simp at h
    nlinarith [h]
  nlinarith [hV3]

/-! ### Mean kinetic energy, equipartition and internal energy

平均动能、能量均分与内能 -/

/-- **Equipartition of translational kinetic energy.**  Combining the kinetic
pressure relation `p V = ⅓ N m ⟨v²⟩` with the ideal-gas equation `p V = N k_B T`
gives the mean translational kinetic energy per molecule
`K̄ = ½ m ⟨v²⟩ = (3/2) k_B T`.

**平动动能的能量均分。** 将动理论压强关系 `p V = ⅓ N m ⟨v²⟩` 与理想气体方程
`p V = N k_B T` 结合，得每个分子的平均平动动能
`K̄ = ½ m ⟨v²⟩ = (3/2) k_B T`。 -/
theorem meanKineticEnergy_eq_three_halves (C : ChemLean.Kernel.PhysicalConstants)
    (m V T : ℝ) (v : Velocity ι) (hN : (Fintype.card ι : ℝ) ≠ 0)
    (hV : 0 < V) (hiso : Isotropic v)
    (hideal : pressure m V v * V = (Fintype.card ι : ℝ) * C.kB * T) :
    meanKineticEnergy m v = (3 / 2) * C.kB * T := by
  have hpr : pressure m V v * V =
      (1 / 3) * (Fintype.card ι : ℝ) * m * meanSquareSpeed v :=
    pressure_relation m V v hV hiso
  have h1 : (Fintype.card ι : ℝ) * (C.kB * T) =
      (Fintype.card ι : ℝ) * ((1 / 3) * m * meanSquareSpeed v) := by
    calc (Fintype.card ι : ℝ) * (C.kB * T)
        = (Fintype.card ι : ℝ) * C.kB * T := by ring
      _ = pressure m V v * V := hideal.symm
      _ = (1 / 3) * (Fintype.card ι : ℝ) * m * meanSquareSpeed v := hpr
      _ = (Fintype.card ι : ℝ) * ((1 / 3) * m * meanSquareSpeed v) := by ring
  have h2 : C.kB * T = (1 / 3) * m * meanSquareSpeed v :=
    mul_left_cancel₀ hN h1
  unfold meanKineticEnergy
  nlinarith [h2]

/-- The mean square speed determined by equipartition:
`⟨v²⟩ = 3 k_B T / m`.

能量均分给出的均方速率：`⟨v²⟩ = 3 k_B T / m`。 -/
theorem meanSquareSpeed_eq_three_kT_div_m (C : ChemLean.Kernel.PhysicalConstants)
    (m V T : ℝ) (v : Velocity ι) (hN : (Fintype.card ι : ℝ) ≠ 0)
    (hm : m ≠ 0) (hV : 0 < V) (hiso : Isotropic v)
    (hideal : pressure m V v * V = (Fintype.card ι : ℝ) * C.kB * T) :
    meanSquareSpeed v = 3 * C.kB * T / m := by
  have hK : meanKineticEnergy m v = (3 / 2) * C.kB * T :=
    meanKineticEnergy_eq_three_halves C m V T v hN hV hiso hideal
  unfold meanKineticEnergy at hK
  have hmul : m * meanSquareSpeed v = 3 * C.kB * T := by nlinarith [hK]
  field_simp
  nlinarith [hmul]

/-- **Monatomic internal energy.**  The total translational internal energy is
`U = N K̄ = (3/2) N k_B T`.

**单原子内能。** 总平动内能为 `U = N K̄ = (3/2) N k_B T`。 -/
theorem internalEnergy_eq_three_halves (C : ChemLean.Kernel.PhysicalConstants)
    (m V T : ℝ) (v : Velocity ι) (hN : (Fintype.card ι : ℝ) ≠ 0)
    (hV : 0 < V) (hiso : Isotropic v)
    (hideal : pressure m V v * V = (Fintype.card ι : ℝ) * C.kB * T) :
    internalEnergy m v = (3 / 2) * (Fintype.card ι : ℝ) * C.kB * T := by
  unfold internalEnergy
  rw [meanKineticEnergy_eq_three_halves C m V T v hN hV hiso hideal]
  ring

/-- **Molar form of the monatomic internal energy.**  With the amount of
substance `n = N / N_A` and the gas constant `R = N_A k_B` (supplied by the
shared kernel interface), `U = (3/2) n R T`.

**单原子内能的摩尔形式。** 以物质的量 `n = N / N_A` 与气体常量 `R = N_A k_B`
（由共享 kernel 接口提供），`U = (3/2) n R T`。 -/
theorem internalEnergy_eq_molar (C : ChemLean.Kernel.PhysicalConstants)
    (m V T : ℝ) (v : Velocity ι) (hN : (Fintype.card ι : ℝ) ≠ 0)
    (hV : 0 < V) (hiso : Isotropic v)
    (hideal : pressure m V v * V = (Fintype.card ι : ℝ) * C.kB * T) :
    internalEnergy m v = (3 / 2) * numberOfMoles (ι := ι) C.NA * C.R * T := by
  rw [internalEnergy_eq_three_halves C m V T v hN hV hiso hideal]
  have hNA : C.NA ≠ 0 := ne_of_gt C.NA_pos
  unfold numberOfMoles
  rw [C.R_eq]
  field_simp

/-- The internal energy of a monatomic ideal gas is positive at positive
temperature.

单原子理想气体在正温度下内能为正。 -/
theorem internalEnergy_pos (C : ChemLean.Kernel.PhysicalConstants)
    (m V T : ℝ) (v : Velocity ι) (hN : (Fintype.card ι : ℝ) ≠ 0)
    (hV : 0 < V) (hiso : Isotropic v)
    (hideal : pressure m V v * V = (Fintype.card ι : ℝ) * C.kB * T)
    (hT : 0 < T) :
    0 < internalEnergy m v := by
  rw [internalEnergy_eq_three_halves C m V T v hN hV hiso hideal]
  have hNpos : (0 : ℝ) < (Fintype.card ι : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _)
    (Ne.symm hN)
  exact mul_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3 / 2) hNpos) C.kB_pos) hT

/-! ### Root-mean-square speed

方均根速率 -/

/-- **Root-mean-square speed.**  `v_rms = √⟨v²⟩ = √(3 k_B T / m)`.

**方均根速率。** `v_rms = √⟨v²⟩ = √(3 k_B T / m)`。 -/
theorem rmsSpeed_eq (C : ChemLean.Kernel.PhysicalConstants)
    (m V T : ℝ) (v : Velocity ι) (hN : (Fintype.card ι : ℝ) ≠ 0)
    (hm : 0 < m) (hV : 0 < V) (hiso : Isotropic v)
    (hideal : pressure m V v * V = (Fintype.card ι : ℝ) * C.kB * T) :
    rmsSpeed v = Real.sqrt (3 * C.kB * T / m) := by
  have hms : meanSquareSpeed v = 3 * C.kB * T / m :=
    meanSquareSpeed_eq_three_kT_div_m C m V T v hN (ne_of_gt hm) hV hiso hideal
  unfold rmsSpeed
  rw [hms]

/-- At positive temperature and positive molecular mass the root-mean-square
speed is positive.

在正温度与正分子质量下，方均根速率为正。 -/
theorem rmsSpeed_pos (C : ChemLean.Kernel.PhysicalConstants)
    (m V T : ℝ) (v : Velocity ι) (hN : (Fintype.card ι : ℝ) ≠ 0)
    (hm : 0 < m) (hV : 0 < V) (hT : 0 < T) (hiso : Isotropic v)
    (hideal : pressure m V v * V = (Fintype.card ι : ℝ) * C.kB * T) :
    0 < rmsSpeed v := by
  rw [rmsSpeed_eq C m V T v hN hm hV hiso hideal]
  exact Real.sqrt_pos.mpr
    (div_pos (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 3) C.kB_pos) hT) hm)

end IdealGas
