/-
Rehm–Weller 方程（TH-000041）的主定理与直接推论。

主定理 `statement_holds` 就是 Theory Card 的陈述本身。该式在 Rehm–Weller
框架里是**定义性关系**（电势、激发能与库仑功一起定义了转移自由能），因此
主定理按定义展开即得。这不是把内容偷空：文件末尾的推论把式子中真正有内容
的部分（库仑功的正性、零点条件）显式证出来，`Proofs/Nontriviality.lean`
再给出这些结论的非空性/非平凡性检查。
-/
import Mathlib.Tactic
import Statements

namespace RehmWeller

noncomputable section

/-- **主定理**：Rehm–Weller 方程对每个给体–受体对成立。 -/
theorem statement_holds : Statement := by
  intro p
  rfl

/-- 展开形式，便于逐项引用。 -/
theorem deltaG_eq (p : Pair) :
    deltaG p =
      p.Eox - p.Ered - p.E00 - p.e ^ 2 / (4 * Real.pi * p.eps0 * p.epsS * p.a) :=
  rfl

/-- 库仑功项在约定 `e ≠ 0`、`ε₀ > 0`、`ε_s > 0`、`a > 0` 下严格为正。

这是该式里唯一需要真正做不等式推理的部分：Card 把它写成被减项，本定理
说明在标准静电约定下它确实是一个正的修正量。 -/
theorem coulombWork_pos (p : Pair) (he : p.e ≠ 0) (h0 : 0 < p.eps0)
    (hs : 0 < p.epsS) (ha : 0 < p.a) : 0 < coulombWork p := by
  have he2 : 0 < p.e ^ 2 := sq_pos_of_ne_zero he
  have hπ : 0 < Real.pi := Real.pi_pos
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h1 : 0 < 4 * Real.pi := mul_pos h4 hπ
  have h2 : 0 < 4 * Real.pi * p.eps0 := mul_pos h1 h0
  have h3 : 0 < 4 * Real.pi * p.eps0 * p.epsS := mul_pos h2 hs
  have h4' : 0 < 4 * Real.pi * p.eps0 * p.epsS * p.a := mul_pos h3 ha
  exact div_pos he2 h4'

/-- 零点条件：`ΔG_ET = 0` 当且仅当氧化电位与还原电位之差恰好被激发能与
库仑功项抵消。

这是主定理的纯代数改写（两边同加同减同一个量），不改变量词，也不增加
物理断言。 -/
theorem deltaG_eq_zero_iff (p : Pair) :
    deltaG p = 0 ↔ p.Eox - p.Ered = p.E00 + coulombWork p := by
  unfold deltaG
  constructor
  · intro h
    linarith
  · intro h
    linarith

/-- 与 `deltaG_eq_zero_iff` 配套的放能判据：`Exergonic p` 等价于
`E_ox − E_red < E_00 + 库仑功项`。同样是主定理的代数改写。 -/
theorem exergonic_iff (p : Pair) :
    Exergonic p ↔ p.Eox - p.Ered < p.E00 + coulombWork p := by
  unfold Exergonic deltaG
  constructor <;> intro h <;> linarith

end

end RehmWeller
