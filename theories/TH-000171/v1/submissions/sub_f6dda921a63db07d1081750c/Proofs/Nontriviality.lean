import Proofs.Main
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Carothers

open ChemLean.Kernel

noncomputable section

/-! ## 非平凡性见证：在具体点求值
Nontriviality witnesses: evaluation at concrete points. -/

/-- 平衡进料下 $X_n$ 的具体值：$p=1/2$ 给出 $2$，$p=9/10$ 给出 $10$，说明方程不是零值或恒等退化。
Concrete values of $X_n$ at balanced feed: $p=1/2$ gives $2$ and $p=9/10$ gives $10$, showing that
the equation is neither a zero-value nor an identity degeneracy. -/
theorem witness_balanced : carothersDP 1 (1 / 2) = 2 ∧ carothersDP 1 (9 / 10) = 10 := by
  constructor <;> norm_num [carothersDP]

/-- 由计数推导在 $N_A=N_B=1$、$p=1/2$ 的具体取值：总单元数 2、链数 1，故 $X_n=2$。
Concrete value of the counting derivation at $N_A=N_B=1$ and $p=1/2$: two repeat units and one
chain, hence $X_n=2$. -/
theorem witness_counts :
    numberAverageDP 1 1 (extentOfConversion 1 (1 / 2)) = 2 := by
  rw [xn_from_counts (NA := 1) (NB := 1) (r := 1) (p := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [carothersDP]

/-- 化学计量失衡的可见效果：$r=1/2$、$p=1/2$ 给出 $3/2$，严格小于平衡时的 $2$，说明 `r` 不是冗余参数。
Visible effect of stoichiometric imbalance: $r=1/2$ with $p=1/2$ gives $3/2$, strictly less than
the balanced value $2$, showing that `r` is not a redundant parameter. -/
theorem witness_imbalance :
    carothersDP (1 / 2) (1 / 2) = 3 / 2 ∧ carothersDP 1 (1 / 2) = 2 := by
  constructor <;> norm_num [carothersDP]

/-- 由已证矩公式得到的 $p=1/2$ 处 $X_n=2$、$X_w=3$，说明两个矩都是非零有限值。
The proven moment formulas give $X_n=2$ and $X_w=3$ at $p=1/2$, showing that both moments are
nonzero and finite. -/
theorem witness_moments : floryNumberAverage (1 / 2) = 2 ∧ floryWeightAverage (1 / 2) = 3 := by
  constructor
  · rw [floryNumberAverage_eq (by norm_num) (by norm_num)]
    norm_num
  · rw [floryWeightAverage_eq (by norm_num) (by norm_num)]
    norm_num

/-- 分散度在 $p=1/2$ 处等于 $3/2=1+1/2$，与 $X_w/X_n=3/2$ 一致，排除比值恒为 1 的退化。
The dispersity at $p=1/2$ equals $3/2=1+1/2$, consistent with $X_w/X_n=3/2$ and ruling out the
degeneracy of a ratio identically equal to one. -/
theorem witness_dispersity : dispersity (1 / 2) = 3 / 2 := by
  rw [dispersity_eq (by norm_num) (by norm_num)]
  norm_num

end

end Carothers
