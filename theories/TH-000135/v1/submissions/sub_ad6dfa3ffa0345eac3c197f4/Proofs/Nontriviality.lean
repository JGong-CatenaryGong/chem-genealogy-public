import Proofs.Main
import Mathlib.Tactic.NormNum

namespace ZimmBragg

open Filter

private theorem lambdaPlus_quarter_unit : lambdaPlus (1 / 4) 1 = 3 / 2 := by
  have hd : discriminant (1 / 4) 1 = 1 := by
    norm_num [discriminant]
  rw [lambdaPlus, hd, Real.sqrt_one]
  norm_num

private theorem lambdaMinus_quarter_unit : lambdaMinus (1 / 4) 1 = 1 / 2 := by
  have hd : discriminant (1 / 4) 1 = 1 := by
    norm_num [discriminant]
  rw [lambdaMinus, hd, Real.sqrt_one]
  norm_num

/-- At $\sigma=1/4,s=1$, the proved Perron roots are exactly $3/2$ and $1/2$.
在 $\sigma=1/4,s=1$ 时，已证明的 Perron 根恰为 $3/2$ 与 $1/2$。 -/
theorem concrete_perron_spectrum :
    lambdaPlus (1 / 4) 1 = 3 / 2 ∧
      lambdaMinus (1 / 4) 1 = 1 / 2 ∧
      |lambdaMinus (1 / 4) 1| < |lambdaPlus (1 / 4) 1| ∧
      lambdaMinus (1 / 4) 1 ≠ lambdaPlus (1 / 4) 1 := by
  have hperron := lambdaPlus_simple_perron
    (σ := (1 / 4 : ℝ)) (s := (1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨lambdaPlus_quarter_unit, lambdaMinus_quarter_unit, hperron.2.2.1,
    ne_of_lt hperron.2.1⟩

/-- A concrete positive-boundary chain has free-energy limit $-\log(3/2)$ for $k_BT=1$.
$k_BT=1$ 时，一个具体正边界链的自由能极限为 $-\log(3/2)$。 -/
theorem concrete_freeEnergy_limit :
    Tendsto
      (freeEnergyPerResidue 1 1 (spectralPartitionFunction (1 / 4) 1 2 1)) atTop
      (nhds (-Real.log (3 / 2))) := by
  have h := thermodynamic_freeEnergy_perResidue
    (σ := (1 / 4 : ℝ)) (s := (1 : ℝ)) (Cplus := 2) (Cminus := 1)
    (kB := 1) (temperature := 1)
    (Z := spectralPartitionFunction (1 / 4) 1 2 1)
    (by norm_num) (by norm_num) (by norm_num) (fun _ => rfl) (by norm_num) (by norm_num)
  change Tendsto
    (freeEnergyPerResidue 1 1 (spectralPartitionFunction (1 / 4) 1 2 1)) atTop
    (nhds (-(1 * 1) * Real.log (lambdaPlus (1 / 4) 1))) at h
  rw [lambdaPlus_quarter_unit] at h
  simpa using h

/-- The concrete boundary-dependence witness is inhabited and changes the $N=1$ value.
具体边界依赖见证存在，并改变 $N=1$ 处的数值。 -/
theorem concrete_boundary_dependence :
    spectralPartitionFunction (1 / 4) 1 1 0 1 ≠
      spectralPartitionFunction (1 / 4) 1 2 0 1 := by
  rw [spectralPartitionFunction, spectralPartitionFunction,
    lambdaPlus_quarter_unit, lambdaMinus_quarter_unit]
  norm_num

end ZimmBragg
