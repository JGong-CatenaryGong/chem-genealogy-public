/-
  RIGHT INTERFACE (relation task): Symmetry Factor, TH-000040, version 3.
  Source submission: sub_645935e2602a0bc1335a1161.
  This is a verbatim copy of the accepted right formality; only the original local
  `import` lines are consolidated into the single import block below. Declaration
  names and signatures are unchanged. (Definitions, Basic, Symmetry, Checks,
  Statements.)
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-
  Theory TH-000040 — Symmetry Factor（对称因子）
  Definitions.lean — 模型与定义接口 / model and definition interface

  【中文】本模块定义不对称二抛物线电子转移模型：正力常数 `k_r`（反应物抛物线）与
  `k_p`（产物抛物线）、反应物能量 `reactantEnergy`、产物能量 `productEnergy`、
  过渡态坐标 `tsCoordinate`（卡片公式 $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$）、
  对称因子 `symmetryFactor`（卡片读数：过渡态沿反应坐标的位置，故 $\beta = q^‡$），
  以及“`q` 是过渡态”的谓词 `IsTransitionState`（$q\in(0,1)$ 且两条抛物线能量相等）。

  [English] This module defines the asymmetric two-parabola electron-transfer model:
  positive force constants `k_r` (reactant parabola) and `k_p` (product parabola),
  the reactant energy `reactantEnergy`, the product energy `productEnergy`,
  the transition-state coordinate `tsCoordinate` (the card's formula
  $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$), the symmetry factor `symmetryFactor`
  (the card's reading: the position of the transition state along the reaction
  coordinate, so $\beta = q^‡$), and the predicate `IsTransitionState` saying that
  `q` is a transition state ($q\in(0,1)$ and the two parabola energies agree).
-/

namespace SymmetryFactor

/-- 【中文】不对称二抛物线电子转移模型。

反应坐标为无量纲坐标，反应物抛物线极小在 `q = 0`、产物抛物线极小在 `q = 1`，
两者极小能量均取为零；`k_r`、`k_p` 分别是反应物、产物的正力常数。
`reactantEnergy` 与 `productEnergy` 是两条抛物线的能量，`tsCoordinate` 是卡片给出的
过渡态坐标公式，`symmetryFactor` 是卡片读数下的对称因子。

[English] Asymmetric two-parabola electron-transfer model.

The reaction coordinate is dimensionless, with the reactant parabola minimum at `q = 0`
and the product parabola minimum at `q = 1`, both at zero minimum energy; `k_r` and `k_p`
are the positive reactant and product force constants. `reactantEnergy` and
`productEnergy` are the two parabola energies, `tsCoordinate` is the card's formula for
the transition-state coordinate, and `symmetryFactor` is the symmetry factor in the
card's reading. -/
structure TwoParabolaModel where
  k_r : ℝ
  k_p : ℝ
  k_r_pos : 0 < k_r
  k_p_pos : 0 < k_p

namespace TwoParabolaModel

/-- 【中文】反应物抛物线能量 $E_r(q) = \frac{1}{2} k_r q^2$，极小在 `q = 0`。

[English] Reactant parabola energy $E_r(q) = \frac{1}{2} k_r q^2$, with minimum at `q = 0`. -/
noncomputable def reactantEnergy (M : TwoParabolaModel) (q : ℝ) : ℝ :=
  M.k_r / 2 * q ^ 2

/-- 【中文】产物抛物线能量 $E_p(q) = \frac{1}{2} k_p (q-1)^2$，极小在 `q = 1`。

[English] Product parabola energy $E_p(q) = \frac{1}{2} k_p (q-1)^2$, with minimum at `q = 1`. -/
noncomputable def productEnergy (M : TwoParabolaModel) (q : ℝ) : ℝ :=
  M.k_p / 2 * (q - 1) ^ 2

/-- 【中文】过渡态坐标 $q^‡ = \dfrac{\sqrt{k_p}}{\sqrt{k_r}+\sqrt{k_p}}$（卡片公式）。
在无量纲反应坐标上，它是两条抛物线的交点位置；`isTransitionState_tsCoordinate` 与
`isTransitionState_unique` 证明它确实是 $(0,1)$ 内唯一的过渡态。

[English] Transition-state coordinate $q^‡ = \dfrac{\sqrt{k_p}}{\sqrt{k_r}+\sqrt{k_p}}$
(the card's formula). On the dimensionless reaction coordinate it is the crossing point
of the two parabolas; `isTransitionState_tsCoordinate` and `isTransitionState_unique`
prove that it is indeed the unique transition state in $(0,1)$. -/
noncomputable def tsCoordinate (M : TwoParabolaModel) : ℝ :=
  Real.sqrt M.k_p / (Real.sqrt M.k_r + Real.sqrt M.k_p)

/-- 【中文】对称因子 $\beta$：卡片读数“过渡态沿反应坐标的位置”，因此定义
$\beta := q^‡$。该定义是被形式化的读数；本工件证明在此读数下 $\beta=1/2$
当且仅当两个力常数相等。

[English] Symmetry factor $\beta$: the card's reading "the position of the transition
state along the reaction coordinate", hence $\beta := q^‡$. This definition is the
reading being formalized; the artifact proves that under this reading $\beta=1/2$ holds
if and only if the two force constants are equal. -/
noncomputable def symmetryFactor (M : TwoParabolaModel) : ℝ :=
  M.tsCoordinate

/-- 【中文】`q` 是过渡态：`q` 位于反应坐标区间 $(0,1)$ 内，且反应物与产物抛物线的
能量在 `q` 处相等（两条抛物线的交点）。

[English] `q` is a transition state: `q` lies in the reaction-coordinate interval
$(0,1)$ and the reactant and product parabola energies agree at `q` (a crossing point
of the two parabolas). -/
def IsTransitionState (M : TwoParabolaModel) (q : ℝ) : Prop :=
  0 < q ∧ q < 1 ∧ M.reactantEnergy q = M.productEnergy q

end TwoParabolaModel

end SymmetryFactor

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

/-
  Theory TH-000040 — Symmetry Factor（对称因子）
  Proofs/Checks.lean — 具体见证与非平凡性检查 / concrete witnesses and nontriviality checks

  【中文】本模块给出具体数值见证，说明主定理不是定义展开：
  * `symmetricModel`：$k_r=k_p=1$ 的对称模型，`symmetricModel_symmetryFactor` 证明
    $\beta=1/2$（`Real.sqrt 1` 的实际计算）；
  * `asymmetricModel`：$k_r=1$、$k_p=4$ 的不对称模型，
    `asymmetricModel_symmetryFactor` 证明 $\beta=2/3$（`Real.sqrt 4 = 2` 的实际计算）；
  * `asymmetricModel_not_half`：该不对称模型的 $\beta\ne1/2$，说明卡片“并非所有电子转移
    反应的 $\beta$ 都等于 $1/2$”的范围限定是实质性的；
  * `symmetricModel_isTransitionState`、`asymmetricModel_ts_isTransitionState`：
    两个具体模型的 $q^‡$ 确实是对应抛物线交点。

  [English] This module gives concrete numerical witnesses showing that the main theorem
  is not a definitional unfolding:
  * `symmetricModel`: the symmetric model with $k_r=k_p=1$; `symmetricModel_symmetryFactor`
    proves $\beta=1/2$ (an actual computation of `Real.sqrt 1`);
  * `asymmetricModel`: the asymmetric model with $k_r=1$, $k_p=4$;
    `asymmetricModel_symmetryFactor` proves $\beta=2/3$ (an actual computation of
    `Real.sqrt 4 = 2`);
  * `asymmetricModel_not_half`: this asymmetric model has $\beta\ne1/2$, so the card's
    scope restriction that not all electron-transfer reactions have $\beta=1/2$ is
    substantive;
  * `symmetricModel_isTransitionState`, `asymmetricModel_ts_isTransitionState`: the $q^‡$
    of both concrete models is indeed the corresponding parabola crossing point.
-/

namespace SymmetryFactor
namespace TwoParabolaModel

/-- 【中文】对称模型：$k_r=k_p=1$。

[English] Symmetric model: $k_r=k_p=1$. -/
def symmetricModel : TwoParabolaModel where
  k_r := 1
  k_p := 1
  k_r_pos := by norm_num
  k_p_pos := by norm_num

/-- 【中文】不对称模型：$k_r=1$、$k_p=4$。

[English] Asymmetric model: $k_r=1$, $k_p=4$. -/
def asymmetricModel : TwoParabolaModel where
  k_r := 1
  k_p := 4
  k_r_pos := by norm_num
  k_p_pos := by norm_num

/-- 【中文】$\sqrt{4}=2$ 的具体计算。

[English] The concrete computation $\sqrt{4}=2$. -/
theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- 【中文】对称模型的过渡态坐标 $q^‡=1/2$。

[English] The symmetric model has transition-state coordinate $q^‡=1/2$. -/
theorem symmetricModel_tsCoordinate : symmetricModel.tsCoordinate = 1 / 2 := by
  unfold symmetricModel tsCoordinate
  rw [Real.sqrt_one]
  norm_num

/-- 【中文】对称模型的对称因子 $\beta=1/2$：卡片“力常数相等时等于二分之一”的
具体见证。

[English] The symmetric model has symmetry factor $\beta=1/2$: a concrete witness of the
card's "equals one half for symmetric force constants". -/
theorem symmetricModel_symmetryFactor : symmetricModel.symmetryFactor = 1 / 2 := by
  simpa [symmetryFactor] using symmetricModel_tsCoordinate

/-- 【中文】不对称模型的过渡态坐标 $q^‡=2/3$（$\sqrt{4}=2$）。

[English] The asymmetric model has transition-state coordinate $q^‡=2/3$
($\sqrt{4}=2$). -/
theorem asymmetricModel_tsCoordinate : asymmetricModel.tsCoordinate = 2 / 3 := by
  unfold asymmetricModel tsCoordinate
  rw [sqrt_four, Real.sqrt_one]
  norm_num

/-- 【中文】不对称模型的对称因子 $\beta=2/3$。

[English] The asymmetric model has symmetry factor $\beta=2/3$. -/
theorem asymmetricModel_symmetryFactor : asymmetricModel.symmetryFactor = 2 / 3 := by
  simpa [symmetryFactor] using asymmetricModel_tsCoordinate

/-- 【中文】不对称模型的对称因子不等于 $1/2$：`β = 1/2` 只在力常数相等时成立，
不是所有电子转移反应的性质（与卡片的范围声明一致）。

[English] The asymmetric model's symmetry factor is not $1/2$: `β = 1/2` holds only for
equal force constants, not for all electron-transfer reactions (consistent with the
card's scope statement). -/
theorem asymmetricModel_not_half : asymmetricModel.symmetryFactor ≠ 1 / 2 := by
  rw [asymmetricModel_symmetryFactor]
  norm_num

/-- 【中文】不对称模型满足 $k_r\ne k_p$。

[English] The asymmetric model has $k_r\ne k_p$. -/
theorem asymmetricModel_forceConstants_ne :
    asymmetricModel.k_r ≠ asymmetricModel.k_p := by
  unfold asymmetricModel
  norm_num

/-- 【中文】对称模型在 $q=1/2$ 处的两条抛物线能量相等（过渡态在反应坐标中点）。

[English] For the symmetric model the two parabola energies agree at $q=1/2$ (the
transition state sits at the midpoint of the reaction coordinate). -/
theorem symmetricModel_isTransitionState :
    symmetricModel.IsTransitionState (1 / 2) := by
  have h := isTransitionState_tsCoordinate symmetricModel
  rw [symmetricModel_tsCoordinate] at h
  exact h

/-- 【中文】不对称模型在 $q=2/3$ 处是过渡态（两条抛物线的交点）。

[English] For the asymmetric model $q=2/3$ is a transition state (the crossing point of
the two parabolas). -/
theorem asymmetricModel_ts_isTransitionState :
    asymmetricModel.IsTransitionState (2 / 3) := by
  have h := isTransitionState_tsCoordinate asymmetricModel
  rw [asymmetricModel_tsCoordinate] at h
  exact h

/-- 【中文】不对称模型的过渡态坐标大于 $1/2$（$k_p>k_r$ 时过渡态向产物一侧移动），
是 `tsCoordinate_lt_half_iff` 的方向性见证。

[English] The asymmetric model's transition-state coordinate exceeds $1/2$ (the
transition state shifts toward the product side when $k_p>k_r$), a directional witness
for `tsCoordinate_lt_half_iff`. -/
theorem asymmetricModel_half_lt_tsCoordinate :
    1 / 2 < asymmetricModel.tsCoordinate := by
  rw [asymmetricModel_tsCoordinate]
  norm_num

end TwoParabolaModel
end SymmetryFactor

/-
  Theory TH-000040 — Symmetry Factor（对称因子）
  Statements.lean — 公开定理接口 / public theorem interface for the card

  【中文】本模块是面向关系分析与人阅读的陈述层，逐条对应 Theory Card：
  1. 不对称二抛物线模型中，过渡态坐标 $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$
     是 $(0,1)$ 内唯一的过渡态（两条抛物线的交点）
     （`tsCoordinate_isTransitionState`、`tsCoordinate_unique`）；
  2. 对称因子读数 $\beta=1/2$ 等价于 $q^‡=1/2$（`symmetryFactor_eq_half_iff_tsCoordinate_eq_half`，
     因为 $\beta$ 按卡片读数定义为 $q^‡$）；
  3. 主定理：$\beta=1/2$ 当且仅当 $k_r=k_p$（`symmetryFactor_eq_half_iff`）；
  4. 方向性：$q^‡<1/2$ 当且仅当 $k_p<k_r$（`tsCoordinate_lt_half_iff`）。

  [English] This module is the statement layer for relation analysis and human readers,
  mirroring the Theory Card clause by clause:
  1. in the asymmetric two-parabola model the transition-state coordinate
     $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$ is the unique transition state in $(0,1)$
     (the crossing point of the two parabolas)
     (`tsCoordinate_isTransitionState`, `tsCoordinate_unique`);
  2. the symmetry-factor reading $\beta=1/2$ is equivalent to $q^‡=1/2$
     (`symmetryFactor_eq_half_iff_tsCoordinate_eq_half`, because $\beta$ is defined as
     $q^‡$ in the card's reading);
  3. primary theorem: $\beta=1/2$ if and only if $k_r=k_p$
     (`symmetryFactor_eq_half_iff`);
  4. direction: $q^‡<1/2$ if and only if $k_p<k_r$ (`tsCoordinate_lt_half_iff`).
-/

namespace SymmetryFactor
namespace TwoParabolaModel

/-- 【中文】过渡态坐标 $q^‡$ 是过渡态：位于反应坐标区间 $(0,1)$ 内，且反应物与产物
抛物线能量在 $q^‡$ 处相等（两条抛物线的交点）。

[English] The transition-state coordinate $q^‡$ is a transition state: it lies in the
reaction-coordinate interval $(0,1)$ and the reactant and product parabola energies agree
at $q^‡$ (the crossing point of the two parabolas). -/
theorem tsCoordinate_isTransitionState (M : TwoParabolaModel) :
    M.IsTransitionState M.tsCoordinate :=
  isTransitionState_tsCoordinate M

/-- 【中文】$(0,1)$ 内的过渡态唯一：若 $q\in(0,1)$ 且 $E_r(q)=E_p(q)$，则
$q=q^‡$。

[English] The transition state in $(0,1)$ is unique: if $q\in(0,1)$ and
$E_r(q)=E_p(q)$, then $q=q^‡$. -/
theorem tsCoordinate_unique (M : TwoParabolaModel) {q : ℝ}
    (hq : M.IsTransitionState q) : q = M.tsCoordinate :=
  isTransitionState_unique M hq

/-- 【中文】卡片读数：对称因子 $\beta$ 等于过渡态沿反应坐标的位置 $q^‡$。

[English] The card's reading: the symmetry factor $\beta$ equals the position $q^‡$ of
the transition state along the reaction coordinate. -/
theorem symmetryFactor_eq_tsCoordinate (M : TwoParabolaModel) :
    M.symmetryFactor = M.tsCoordinate := rfl

/-- 【中文】$\beta=1/2$ 等价于 $q^‡=1/2$。因为 $\beta$ 按卡片读数定义为 $q^‡$，
这是定义等价的接口陈述（不是实质定理）。

[English] $\beta=1/2$ is equivalent to $q^‡=1/2$. Since $\beta$ is defined as $q^‡$ in
the card's reading, this is a definitionally equivalent interface statement (not a
substantive theorem). -/
theorem symmetryFactor_eq_half_iff_tsCoordinate_eq_half (M : TwoParabolaModel) :
    M.symmetryFactor = 1 / 2 ↔ M.tsCoordinate = 1 / 2 :=
  Iff.rfl

/-- 【中文】**主定理（对称因子的精确条件）**：对正力常数 $k_r,k_p$ 的不对称二抛物线
模型，对称因子读数 $\beta=1/2$ 当且仅当 $k_r=k_p$。$\beta$ 按卡片读数等于过渡态
坐标 $q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$；该陈述只是对称特例的代数刻画，
并不声称所有电子转移反应的 $\beta$ 都等于 $1/2$。

[English] **Primary theorem (precise condition for the symmetry factor)**: for the
asymmetric two-parabola model with positive force constants $k_r,k_p$, the symmetry-factor
reading $\beta=1/2$ holds if and only if $k_r=k_p$. Here $\beta$ is the card's reading,
equal to the transition-state coordinate
$q^‡=\sqrt{k_p}/(\sqrt{k_r}+\sqrt{k_p})$; the statement is only an algebraic
characterization of the symmetric special case and does not assert $\beta=1/2$ for all
electron-transfer reactions. -/
theorem symmetryFactor_eq_half_iff (M : TwoParabolaModel) :
    M.symmetryFactor = 1 / 2 ↔ M.k_r = M.k_p := by
  rw [symmetryFactor]
  exact tsCoordinate_eq_half_iff M

/-- 【中文】对称力常数 $k_r=k_p$ 推出 $\beta=1/2$。

[English] Symmetric force constants $k_r=k_p$ imply $\beta=1/2$. -/
theorem symmetryFactor_eq_half_of_forceConstants_eq (M : TwoParabolaModel)
    (h : M.k_r = M.k_p) : M.symmetryFactor = 1 / 2 :=
  (symmetryFactor_eq_half_iff M).2 h

/-- 【中文】$\beta=1/2$ 推出 $k_r=k_p$。

[English] $\beta=1/2$ implies $k_r=k_p$. -/
theorem forceConstants_eq_of_symmetryFactor_eq_half (M : TwoParabolaModel)
    (h : M.symmetryFactor = 1 / 2) : M.k_r = M.k_p :=
  (symmetryFactor_eq_half_iff M).1 h

/-- 【中文】结构无关的显式形式：只假设 $k_r>0$、$k_p>0$，$\beta=1/2$ 当且仅当
$k_r=k_p$，说明主定理没有隐藏模型结构前提。

[English] Structure-free explicit form: assuming only $k_r>0$ and $k_p>0$, $\beta=1/2$
if and only if $k_r=k_p$, showing that the primary theorem hides no model-structure
hypothesis. -/
theorem symmetryFactor_eq_half_iff_explicit (k_r k_p : ℝ)
    (hr : 0 < k_r) (hp : 0 < k_p) :
    (⟨k_r, k_p, hr, hp⟩ : TwoParabolaModel).symmetryFactor = 1 / 2 ↔ k_r = k_p :=
  symmetryFactor_eq_half_iff ⟨k_r, k_p, hr, hp⟩

/-- 【中文】对称因子偏离 $1/2$ 的方向：$\beta<1/2$ 当且仅当 $k_p<k_r$。
（等价地，$k_p>k_r$ 时 $\beta>1/2$，过渡态向产物一侧移动。）

[English] Direction of deviation of the symmetry factor from $1/2$: $\beta<1/2$ if and
only if $k_p<k_r$. (Equivalently, $\beta>1/2$ when $k_p>k_r$, with the transition state
shifted toward the product side.) -/
theorem symmetryFactor_lt_half_iff (M : TwoParabolaModel) :
    M.symmetryFactor < 1 / 2 ↔ M.k_p < M.k_r := by
  rw [symmetryFactor]
  exact tsCoordinate_lt_half_iff M

end TwoParabolaModel
end SymmetryFactor
