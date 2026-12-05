/-
  Theory TH-000040 — Symmetry Factor（对称因子）
  Proofs/Basic.lean — 几何与解析辅助结果 / geometric and analytic auxiliary results

  【中文】本模块证明过渡态坐标 `tsCoordinate` 的几何性质：
  * `tsCoordinate_pos`、`tsCoordinate_lt_one`：$q^‡\in(0,1)$；
  * `sqrt_k_r_mul_tsCoordinate`：关键代数恒等式
    $\sqrt{k_r}\,q^‡=\sqrt{k_p}\,(1-q^‡)$；
  * `reactantEnergy_tsCoordinate_eq_productEnergy`：$q^‡$ 处两条抛物线能量相等；
  * `isTransitionState_tsCoordinate`：$q^‡$ 是过渡态；
  * `isTransitionState_unique`：$(0,1)$ 内的过渡态唯一，即 $q^‡$
    （两条抛物线的交点唯一）。

  [English] This module proves the geometric properties of the transition-state
  coordinate `tsCoordinate`:
  * `tsCoordinate_pos`, `tsCoordinate_lt_one`: $q^‡\in(0,1)$;
  * `sqrt_k_r_mul_tsCoordinate`: the key algebraic identity
    $\sqrt{k_r}\,q^‡=\sqrt{k_p}\,(1-q^‡)$;
  * `reactantEnergy_tsCoordinate_eq_productEnergy`: the two parabola energies agree at
    $q^‡$;
  * `isTransitionState_tsCoordinate`: $q^‡$ is a transition state;
  * `isTransitionState_unique`: the transition state in $(0,1)$ is unique, namely $q^‡$
    (the crossing point of the two parabolas is unique).
-/
import Definitions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SymmetryFactor
namespace TwoParabolaModel

/-- 【中文】反应物力常数的平方根为正。

[English] The square root of the reactant force constant is positive. -/
theorem sqrt_k_r_pos (M : TwoParabolaModel) : 0 < Real.sqrt M.k_r :=
  Real.sqrt_pos.2 M.k_r_pos

/-- 【中文】产物力常数的平方根为正。

[English] The square root of the product force constant is positive. -/
theorem sqrt_k_p_pos (M : TwoParabolaModel) : 0 < Real.sqrt M.k_p :=
  Real.sqrt_pos.2 M.k_p_pos

/-- 【中文】分母 $\sqrt{k_r}+\sqrt{k_p}$ 为正。

[English] The denominator $\sqrt{k_r}+\sqrt{k_p}$ is positive. -/
theorem denom_pos (M : TwoParabolaModel) :
    0 < Real.sqrt M.k_r + Real.sqrt M.k_p :=
  add_pos (sqrt_k_r_pos M) (sqrt_k_p_pos M)

/-- 【中文】$q^‡>0$。

[English] $q^‡>0$. -/
theorem tsCoordinate_pos (M : TwoParabolaModel) : 0 < M.tsCoordinate := by
  unfold tsCoordinate
  exact div_pos (sqrt_k_p_pos M) (denom_pos M)

/-- 【中文】$q^‡<1$。

[English] $q^‡<1$. -/
theorem tsCoordinate_lt_one (M : TwoParabolaModel) : M.tsCoordinate < 1 := by
  unfold tsCoordinate
  rw [div_lt_one (denom_pos M)]
  linarith [sqrt_k_r_pos M]

/-- 【中文】$1-q^‡>0$。

[English] $1-q^‡>0$. -/
theorem one_sub_tsCoordinate_pos (M : TwoParabolaModel) :
    0 < 1 - M.tsCoordinate := by
  linarith [tsCoordinate_lt_one M]

/-- 【中文】关键代数恒等式：$\sqrt{k_r}\,q^‡=\sqrt{k_p}\,(1-q^‡)$。
证明把 $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$ 代入，两边乘以正分母后由 `ring` 化简。

[English] Key algebraic identity: $\sqrt{k_r}\,q^‡=\sqrt{k_p}\,(1-q^‡)$.
The proof substitutes $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$ and multiplies by the
positive denominator, then simplifies with `ring`. -/
theorem sqrt_k_r_mul_tsCoordinate (M : TwoParabolaModel) :
    Real.sqrt M.k_r * M.tsCoordinate =
      Real.sqrt M.k_p * (1 - M.tsCoordinate) := by
  unfold tsCoordinate
  have hden : Real.sqrt M.k_r + Real.sqrt M.k_p ≠ 0 := (denom_pos M).ne'
  field_simp
  ring

/-- 【中文】$q^‡$ 处两条抛物线能量相等：$E_r(q^‡)=E_p(q^‡)$。
证明用 $k_r=(\sqrt{k_r})^2$、$k_p=(\sqrt{k_p})^2$ 与恒等式
$\sqrt{k_r}\,q^‡=\sqrt{k_p}\,(1-q^‡)$，把两边都化为
$\tfrac12(\sqrt{k_p}(q^‡-1))^2$。

[English] The two parabola energies agree at $q^‡$: $E_r(q^‡)=E_p(q^‡)$.
The proof writes $k_r=(\sqrt{k_r})^2$ and $k_p=(\sqrt{k_p})^2$ and uses
$\sqrt{k_r}\,q^‡=\sqrt{k_p}\,(1-q^‡)$ to reduce both sides to
$\tfrac12(\sqrt{k_p}(q^‡-1))^2$. -/
theorem reactantEnergy_tsCoordinate_eq_productEnergy (M : TwoParabolaModel) :
    M.reactantEnergy M.tsCoordinate = M.productEnergy M.tsCoordinate := by
  have hsqa : (Real.sqrt M.k_r) ^ 2 = M.k_r := Real.sq_sqrt M.k_r_pos.le
  have hsqb : (Real.sqrt M.k_p) ^ 2 = M.k_p := Real.sq_sqrt M.k_p_pos.le
  have hkey := sqrt_k_r_mul_tsCoordinate M
  unfold reactantEnergy productEnergy
  calc
    M.k_r / 2 * M.tsCoordinate ^ 2
        = 1 / 2 * (Real.sqrt M.k_r * M.tsCoordinate) ^ 2 := by
          rw [mul_pow, hsqa]; ring
    _ = 1 / 2 * (Real.sqrt M.k_p * (1 - M.tsCoordinate)) ^ 2 := by rw [hkey]
    _ = 1 / 2 * (Real.sqrt M.k_p * (M.tsCoordinate - 1)) ^ 2 := by
          rw [show 1 - M.tsCoordinate = -(M.tsCoordinate - 1) by ring]
          ring
    _ = M.k_p / 2 * (M.tsCoordinate - 1) ^ 2 := by
          rw [mul_pow, hsqb]; ring

/-- 【中文】$q^‡$ 是过渡态：位于 $(0,1)$ 内且两条抛物线能量相等。

[English] $q^‡$ is a transition state: it lies in $(0,1)$ and the two parabola energies
agree there. -/
theorem isTransitionState_tsCoordinate (M : TwoParabolaModel) :
    M.IsTransitionState M.tsCoordinate :=
  ⟨tsCoordinate_pos M, tsCoordinate_lt_one M,
   reactantEnergy_tsCoordinate_eq_productEnergy M⟩

/-- 【中文】$(0,1)$ 内过渡态的唯一性：若 $q\in(0,1)$ 且
$E_r(q)=E_p(q)$，则 $q=q^‡$。证明把能量等式改写为
$(\sqrt{k_r}q)^2=(\sqrt{k_p}(q-1))^2$，用平方差分解；在 $q\in(0,1)$ 下因子
$\sqrt{k_r}q-\sqrt{k_p}(q-1)>0$，故 $\sqrt{k_r}q+\sqrt{k_p}(q-1)=0$，
解出 $q=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})=q^‡$。

[English] Uniqueness of the transition state in $(0,1)$: if $q\in(0,1)$ and
$E_r(q)=E_p(q)$, then $q=q^‡$. The proof rewrites the energy equality as
$(\sqrt{k_r}q)^2=(\sqrt{k_p}(q-1))^2$ and factors the difference of squares; for
$q\in(0,1)$ the factor $\sqrt{k_r}q-\sqrt{k_p}(q-1)>0$, hence
$\sqrt{k_r}q+\sqrt{k_p}(q-1)=0$, which gives
$q=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})=q^‡$. -/
theorem isTransitionState_unique (M : TwoParabolaModel) {q : ℝ}
    (hq : M.IsTransitionState q) : q = M.tsCoordinate := by
  obtain ⟨hq0, hq1, henergy⟩ := hq
  have hsqa : (Real.sqrt M.k_r) ^ 2 = M.k_r := Real.sq_sqrt M.k_r_pos.le
  have hsqb : (Real.sqrt M.k_p) ^ 2 = M.k_p := Real.sq_sqrt M.k_p_pos.le
  have hfac : (Real.sqrt M.k_r * q - Real.sqrt M.k_p * (q - 1)) *
      (Real.sqrt M.k_r * q + Real.sqrt M.k_p * (q - 1)) = 0 := by
    have hsq : (Real.sqrt M.k_r * q) ^ 2 - (Real.sqrt M.k_p * (q - 1)) ^ 2 = 0 := by
      unfold reactantEnergy productEnergy at henergy
      rw [mul_pow, mul_pow, hsqa, hsqb]
      nlinarith [henergy]
    nlinarith [hsq]
  have hne : Real.sqrt M.k_r * q - Real.sqrt M.k_p * (q - 1) ≠ 0 := by
    have hlt : Real.sqrt M.k_p * (q - 1) < 0 :=
      mul_neg_of_pos_of_neg (sqrt_k_p_pos M) (by linarith)
    have hpos : 0 < Real.sqrt M.k_r * q :=
      mul_pos (sqrt_k_r_pos M) hq0
    nlinarith
  have hzero : Real.sqrt M.k_r * q + Real.sqrt M.k_p * (q - 1) = 0 := by
    rcases mul_eq_zero.1 hfac with h | h
    · exact absurd h hne
    · exact h
  rw [tsCoordinate, eq_div_iff (denom_pos M).ne']
  nlinarith [hzero]

end TwoParabolaModel
end SymmetryFactor
