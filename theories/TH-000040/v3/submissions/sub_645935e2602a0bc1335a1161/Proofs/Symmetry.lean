/-
  Theory TH-000040 — Symmetry Factor（对称因子）
  Proofs/Symmetry.lean — 对称因子的代数刻画 / algebraic characterization

  【中文】本模块证明对称特例的精确条件：
  * `tsCoordinate_eq_half_iff`：$q^‡=1/2$ 当且仅当 $k_r=k_p$；
  * `eq_of_tsCoordinate_eq_half`、`tsCoordinate_eq_half_of_eq`：两个方向；
  * `tsCoordinate_lt_half_iff`：$q^‡<1/2$ 当且仅当 $k_p<k_r$，
    说明 $\beta$ 偏离 $1/2$ 的方向由两个力常数的相对大小决定。

  [English] This module proves the precise condition for the symmetric special case:
  * `tsCoordinate_eq_half_iff`: $q^‡=1/2$ if and only if $k_r=k_p$;
  * `eq_of_tsCoordinate_eq_half`, `tsCoordinate_eq_half_of_eq`: the two directions;
  * `tsCoordinate_lt_half_iff`: $q^‡<1/2$ if and only if $k_p<k_r$, so the direction
    in which $\beta$ deviates from $1/2$ is determined by the relative size of the two
    force constants.
-/
import Proofs.Basic

namespace SymmetryFactor
namespace TwoParabolaModel

/-- 【中文】**核心代数结论**：对正力常数 $k_r,k_p$，
$q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})=1/2$ 当且仅当 $k_r=k_p$。
证明：$q^‡=1/2$ 等价于 $2\sqrt{k_p}=\sqrt{k_r}+\sqrt{k_p}$，即
$\sqrt{k_p}=\sqrt{k_r}$，两边平方得 $k_p=k_r$；反向由 $k_r=k_p$ 时
$q^‡=\sqrt{k_p}/(2\sqrt{k_p})=1/2$ 得到。

[English] **Core algebraic result**: for positive force constants $k_r,k_p$,
$q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})=1/2$ if and only if $k_r=k_p$.
Proof: $q^‡=1/2$ is equivalent to $2\sqrt{k_p}=\sqrt{k_r}+\sqrt{k_p}$, i.e.
$\sqrt{k_p}=\sqrt{k_r}$, and squaring gives $k_p=k_r$; conversely, if $k_r=k_p$ then
$q^‡=\sqrt{k_p}/(2\sqrt{k_p})=1/2$. -/
theorem tsCoordinate_eq_half_iff (M : TwoParabolaModel) :
    M.tsCoordinate = 1 / 2 ↔ M.k_r = M.k_p := by
  constructor
  · intro h
    have h2 : Real.sqrt M.k_p * 2 = Real.sqrt M.k_r + Real.sqrt M.k_p := by
      have hden : Real.sqrt M.k_r + Real.sqrt M.k_p ≠ 0 := (denom_pos M).ne'
      unfold tsCoordinate at h
      field_simp at h
      linarith
    have hsp_eq : Real.sqrt M.k_p = Real.sqrt M.k_r := by linarith
    have hsqa : (Real.sqrt M.k_r) ^ 2 = M.k_r := Real.sq_sqrt M.k_r_pos.le
    have hsqb : (Real.sqrt M.k_p) ^ 2 = M.k_p := Real.sq_sqrt M.k_p_pos.le
    rw [← hsqa, ← hsqb, hsp_eq]
  · intro h
    unfold tsCoordinate
    rw [h]
    have hsp : Real.sqrt M.k_p ≠ 0 := (sqrt_k_p_pos M).ne'
    have hden : Real.sqrt M.k_p + Real.sqrt M.k_p ≠ 0 := by positivity
    field_simp [hsp]
    ring

/-- 【中文】$q^‡=1/2$ 推出 $k_r=k_p$。

[English] $q^‡=1/2$ implies $k_r=k_p$. -/
theorem eq_of_tsCoordinate_eq_half (M : TwoParabolaModel)
    (h : M.tsCoordinate = 1 / 2) : M.k_r = M.k_p :=
  (tsCoordinate_eq_half_iff M).1 h

/-- 【中文】$k_r=k_p$ 推出 $q^‡=1/2$（对称力常数）。

[English] $k_r=k_p$ implies $q^‡=1/2$ (symmetric force constants). -/
theorem tsCoordinate_eq_half_of_eq (M : TwoParabolaModel)
    (h : M.k_r = M.k_p) : M.tsCoordinate = 1 / 2 :=
  (tsCoordinate_eq_half_iff M).2 h

/-- 【中文】$q^‡<1/2$ 当且仅当 $k_p<k_r$。
证明：$q^‡<1/2$ 等价于 $2\sqrt{k_p}<\sqrt{k_r}+\sqrt{k_p}$，即
$\sqrt{k_p}<\sqrt{k_r}$，由平方严格单调性等价于 $k_p<k_r$。

[English] $q^‡<1/2$ if and only if $k_p<k_r$.
Proof: $q^‡<1/2$ is equivalent to $2\sqrt{k_p}<\sqrt{k_r}+\sqrt{k_p}$, i.e.
$\sqrt{k_p}<\sqrt{k_r}$, which by strict monotonicity of squaring is equivalent to
$k_p<k_r$. -/
theorem tsCoordinate_lt_half_iff (M : TwoParabolaModel) :
    M.tsCoordinate < 1 / 2 ↔ M.k_p < M.k_r := by
  constructor
  · intro h
    have hden : 0 < Real.sqrt M.k_r + Real.sqrt M.k_p := denom_pos M
    have h2 : Real.sqrt M.k_p * 2 < Real.sqrt M.k_r + Real.sqrt M.k_p := by
      unfold tsCoordinate at h
      rw [div_lt_iff₀ hden] at h
      linarith
    have hsp_lt : Real.sqrt M.k_p < Real.sqrt M.k_r := by linarith
    have hsqa : (Real.sqrt M.k_r) ^ 2 = M.k_r := Real.sq_sqrt M.k_r_pos.le
    have hsqb : (Real.sqrt M.k_p) ^ 2 = M.k_p := Real.sq_sqrt M.k_p_pos.le
    nlinarith [hsqa, hsqb, hsp_lt, sqrt_k_p_pos M, sqrt_k_r_pos M]
  · intro h
    unfold tsCoordinate
    have hsp_lt : Real.sqrt M.k_p < Real.sqrt M.k_r :=
      Real.sqrt_lt_sqrt M.k_p_pos.le h
    have hden : 0 < Real.sqrt M.k_r + Real.sqrt M.k_p := denom_pos M
    rw [div_lt_iff₀ hden]
    linarith

/-- 【中文】结构无关的显式形式：只假设 $k_r>0$、$k_p>0$，
$q^‡=1/2$ 当且仅当 $k_r=k_p$，说明主结论没有隐藏模型结构前提。

[English] Structure-free explicit form: assuming only $k_r>0$ and $k_p>0$,
$q^‡=1/2$ if and only if $k_r=k_p$, showing the main conclusion hides no model-structure
hypothesis. -/
theorem tsCoordinate_eq_half_iff_explicit (k_r k_p : ℝ)
    (hr : 0 < k_r) (hp : 0 < k_p) :
    (⟨k_r, k_p, hr, hp⟩ : TwoParabolaModel).tsCoordinate = 1 / 2 ↔ k_r = k_p :=
  tsCoordinate_eq_half_iff ⟨k_r, k_p, hr, hp⟩

end TwoParabolaModel
end SymmetryFactor
