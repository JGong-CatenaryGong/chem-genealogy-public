/-
  Concrete witnesses and non-degeneracy checks for the cubic extrapolation
  (TH-000070).

  These checks show that the two-point model is nonempty with a nonzero
  amplitude and that the extrapolation formula is not merely the identity on
  `E_n`: it genuinely mixes the two successive cardinal energies.

  三次反幂外推的具体见证与非退化检查（TH-000070）。

  这些检查表明：两点模型在振幅非零时确实非空，且外推公式不只是对 `E_n` 的恒等
  映射，而是真正混合两个相邻基数的能量。
-/
import Definitions
import Proofs.Basic
import Mathlib.Tactic.NormNum

namespace CORRCBS

open ChemLean.Kernel

noncomputable section

/-- The witness has `E_1 = 8`.

  见证满足 `E_1 = 8`。 -/
lemma quadraticWitness_one : quadraticWitness 1 = 8 := by
  norm_num [quadraticWitness]

/-- The witness has `E_2 = 1`.

  见证满足 `E_2 = 1`。 -/
lemma quadraticWitness_two : quadraticWitness 2 = 1 := by
  norm_num [quadraticWitness]

/-- The `n = 2` witness satisfies both inverse-cubic equations with limit `0`
and amplitude `8`.

  `n = 2` 的见证以极限 `0` 与振幅 `8` 满足两条三次反幂方程。 -/
theorem witness_n2_model : IsCubicTwoPointModel quadraticWitness 0 8 2 := by
  unfold IsCubicTwoPointModel
  refine ⟨by norm_num, ?_, ?_⟩ <;> norm_num [quadraticWitness]

/-- The extrapolation of the witness returns the limit `0`.

  见证的外推返回极限 `0`。 -/
theorem witness_n2_extrapolation :
    cubicExtrapolate 2 (quadraticWitness 2) (quadraticWitness 1) = 0 := by
  norm_num [cubicExtrapolate, cardinalCube, quadraticWitness]

/-- **Non-degeneracy of the two-point model.**  There is a model at `n = 2`
with nonzero amplitude and two distinct successive energies; hence the
hypotheses of the main theorem are simultaneously satisfiable in a nontrivial
way.

  **两点模型的非退化性。** 在 `n = 2` 处存在一个振幅非零、相邻能量互不相同的
  模型；因此主定理的假设可以以非平凡方式同时满足。 -/
theorem witness_n2_nondegenerate :
    IsCubicTwoPointModel quadraticWitness 0 8 2 ∧
      (8 : ℝ) ≠ 0 ∧ quadraticWitness 2 ≠ quadraticWitness 1 := by
  refine ⟨witness_n2_model, by norm_num, ?_⟩
  norm_num [quadraticWitness]

/-- **The formula is not a projection.**  On arbitrary input pairs the
extrapolation differs from the last cardinal energy; for example at `n = 2` the
pair `(E_2, E_1) = (1, 2)` gives `6/7`, not `1`.  Thus the model equations are
doing real work and the result is not a definitional restatement of `E_n`.

  **公式不是投影。** 对任意输入对，外推一般不等于最后一个基数能量；例如
  `n = 2`、`(E_2, E_1) = (1, 2)` 时结果为 `6/7` 而非 `1`。因此模型方程确实
  起作用，结论不是对 `E_n` 的定义性复述。 -/
theorem extrapolate_not_identity :
    ∃ (n : ℕ) (En Em : ℝ), 2 ≤ n ∧ cubicExtrapolate n En Em ≠ En := by
  refine ⟨2, 1, 2, by norm_num, ?_⟩
  norm_num [cubicExtrapolate, cardinalCube]

/-- The kernel unit interface is preserved: converting a real value to the
coherent-SI energy unit and reading it back returns the original value.

  kernel 单位接口保持：把实数值转换到相干 SI 能量单位再读回，得到原值。 -/
theorem energyUnit_valueIn_ofValue (x : ℝ) :
    energyUnit.valueIn (energyUnit.ofValue x) = x :=
  SIUnit.valueIn_ofValue energyUnit x

end

end CORRCBS
