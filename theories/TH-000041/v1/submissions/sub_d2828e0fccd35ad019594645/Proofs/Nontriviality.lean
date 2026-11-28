/-
Rehm–Weller 方程（TH-000041）的非空性/非平凡性检查。

主定理是定义性关系，因此它本身很容易被「空转」地满足；本文件用具体的
参数取值把每一条主定理落地，证明它们合起来约束了真实数值而不是恒真：

1. `Pair` 类型非空，且主定理在具体参数上给出非零数值（`rhs_value_noCoulomb`）；
2. 库仑功项在标准静电约定下确实严格为正（`coulombWork_pos_example`），
   并且不是恒等于零（`coulombWork_not_identically_zero`）；
3. `ΔG_ET` 既能取负值也能取正值（`exists_negative_deltaG`、
   `exists_positive_deltaG`），因此不是恒为零的平凡函数；
4. 打开/关闭库仑功项会改变 `ΔG_ET`（`coulomb_effect_nontrivial`），
   说明该式对最后一项确有依赖；
5. 零点条件与放能判据各有一个非平凡的见证（`zero_iff_witness`、
   `exergonic_witness`）。

其中 `e = 0` 的取值只是把库仑项关掉的退化检验，不对应任何真实体系，
也不承载额外的物理主张。
-/
import Mathlib.Tactic
import Statements
import Proofs.Main

namespace RehmWeller

noncomputable section

/-! ### 具体参数取值 -/

/-- 库仑项关闭（`e = 0`）的给体–受体对，`ΔG_ET = 1 − 0 − 2 − 0 = −1`。 -/
def noCoulomb : Pair := ⟨1, 0, 2, 0, 1, 1, 1⟩

/-- 库仑项开启（`e = ε₀ = ε_s = a = 1`）的对，`ΔG_ET = 1 − 0 − 1 − 1/(4π)`。 -/
def withCoulomb : Pair := ⟨1, 0, 1, 1, 1, 1, 1⟩

/-- 零点取值：`ΔG_ET = 1 − 0 − 1 − 0 = 0`。 -/
def neutralZero : Pair := ⟨1, 0, 1, 0, 1, 1, 1⟩

/-- 强驱动力取值：`ΔG_ET = 1 − 0 − 0 − 0 = 1 > 0`。 -/
def strongDrive : Pair := ⟨1, 0, 0, 0, 1, 1, 1⟩

/-! ### 逐项计算 -/

theorem coulombWork_noCoulomb : coulombWork noCoulomb = 0 := by
  norm_num [coulombWork, noCoulomb]

theorem deltaG_noCoulomb : deltaG noCoulomb = -1 := by
  norm_num [deltaG, coulombWork, noCoulomb]

theorem coulombWork_withCoulomb : coulombWork withCoulomb = 1 / (4 * Real.pi) := by
  norm_num [coulombWork, withCoulomb]

theorem deltaG_withCoulomb : deltaG withCoulomb = -(1 / (4 * Real.pi)) := by
  have h : coulombWork withCoulomb = 1 / (4 * Real.pi) := coulombWork_withCoulomb
  unfold deltaG
  rw [h]
  simp only [withCoulomb]
  ring

theorem deltaG_neutralZero : deltaG neutralZero = 0 := by
  norm_num [deltaG, coulombWork, neutralZero]

theorem deltaG_strongDrive : deltaG strongDrive = 1 := by
  norm_num [deltaG, coulombWork, strongDrive]

/-- 主定理右端在一个具体参数上等于 `−1`，因此该式不是「两侧都恒为零」
的空转陈述。 -/
theorem rhs_value_noCoulomb :
    noCoulomb.Eox - noCoulomb.Ered - noCoulomb.E00 -
        noCoulomb.e ^ 2 / (4 * Real.pi * noCoulomb.eps0 * noCoulomb.epsS * noCoulomb.a) =
      -1 := by
  norm_num [noCoulomb]

/-! ### 非空性与非平凡性 -/

/-- `Pair` 非空。 -/
instance : Inhabited Pair := ⟨⟨0, 0, 0, 0, 0, 0, 0⟩⟩

/-- `Pair` 类型非空（显式见证）。 -/
theorem pair_nonempty : Nonempty Pair := ⟨noCoulomb⟩

/-- `statement_holds` 的见证实例：在该参数上主定理的两端同时取到非零值
`−1`，与 `statement_holds` 的断言一致，说明主定理不是空转的。 -/
theorem statement_witness :
    deltaG noCoulomb = -1 ∧
      noCoulomb.Eox - noCoulomb.Ered - noCoulomb.E00 -
          noCoulomb.e ^ 2 /
            (4 * Real.pi * noCoulomb.eps0 * noCoulomb.epsS * noCoulomb.a) = -1 :=
  ⟨deltaG_noCoulomb, rhs_value_noCoulomb⟩

/-- 库仑功项的严格正性用到的那组假设确实可满足。 -/
theorem coulombWork_pos_example : 0 < coulombWork withCoulomb := by
  rw [coulombWork_withCoulomb]
  positivity

/-- 库仑功项不是恒等于零的函数。 -/
theorem coulombWork_not_identically_zero : ∃ p : Pair, coulombWork p ≠ 0 := by
  refine ⟨withCoulomb, ?_⟩
  rw [coulombWork_withCoulomb]
  have h : (0 : ℝ) < 1 / (4 * Real.pi) := by positivity
  linarith

/-- `ΔG_ET` 可以取负值。 -/
theorem exists_negative_deltaG : ∃ p : Pair, deltaG p < 0 := by
  refine ⟨noCoulomb, ?_⟩
  rw [deltaG_noCoulomb]
  norm_num

/-- `ΔG_ET` 可以取正值。 -/
theorem exists_positive_deltaG : ∃ p : Pair, 0 < deltaG p := by
  refine ⟨strongDrive, ?_⟩
  rw [deltaG_strongDrive]
  norm_num

/-- `ΔG_ET` 不是恒等于零的函数，因此主定理不是 `0 = 0` 式的空转。 -/
theorem deltaG_not_identically_zero : ∃ p : Pair, deltaG p ≠ 0 := by
  refine ⟨noCoulomb, ?_⟩
  rw [deltaG_noCoulomb]
  norm_num

/-- 打开库仑项会改变 `ΔG_ET`：该式对最后一项确有依赖。 -/
theorem coulomb_effect_nontrivial : deltaG withCoulomb ≠ deltaG neutralZero := by
  rw [deltaG_withCoulomb, deltaG_neutralZero]
  have h : (0 : ℝ) < 1 / (4 * Real.pi) := by positivity
  linarith

/-- 零点条件（`deltaG_eq_zero_iff`）的非平凡见证：两侧都成立且不是
平凡地「两边都是零」。 -/
theorem zero_iff_witness :
    deltaG neutralZero = 0 ∧
      neutralZero.Eox - neutralZero.Ered = neutralZero.E00 + coulombWork neutralZero := by
  refine ⟨deltaG_neutralZero, ?_⟩
  norm_num [neutralZero, coulombWork]

/-- 放能判据（`exergonic_iff`）的非平凡见证：`noCoulomb` 确实放能。 -/
theorem exergonic_witness :
    Exergonic noCoulomb ∧
      noCoulomb.Eox - noCoulomb.Ered < noCoulomb.E00 + coulombWork noCoulomb := by
  have h : Exergonic noCoulomb := by
    unfold Exergonic
    rw [deltaG_noCoulomb]
    norm_num
  exact ⟨h, (exergonic_iff noCoulomb).mp h⟩

end

end RehmWeller
