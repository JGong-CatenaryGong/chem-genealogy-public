/-
  ChemRelation — proofs for the relation between
  TH-000088 (Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule, `TRK`) and
  TH-000096 (Fluorescence Phasor Universal Semicircle, `PHASOR`).

  Structure of the development:

  1. Ground-state oscillator strengths are nonnegative:
     `oscillatorStrength_nonneg`.
  2. The left card's sum rule gives the bridge weights total one:
     `sum_weights_eq_one`.
  3. **Conditional composition** (`weightedPhasor_mem_disk`): if the bridge
     weights are the ground-state oscillator strengths and the component
     phasors are single exponentials with positive lifetimes at a common
     nonnegative modulation frequency, then the weighted phasor lies in the
     universal disk.
  4. The DC corollary (`dc_bridgePhasor_eq`): at zero modulation frequency
     the composite phasor is `(1,0)`, i.e. the left card's sum rule is exactly
     the DC normalisation of the phasor.
  5. Boundary lemmas (`excited_state_weight_negative`,
     `excited_state_sum_eq_neg_one`, `excited_state_weights_not_nonneg`): at an
     excited state the left card's oscillator strengths can be negative and
     do not sum to one, so the right card's nonnegative-mixture hypothesis
     fails.  This is why the bridge is restricted to a ground state.
  6. A concrete non-empty witness (`witnessBridge`) with three levels,
     weights `(0, 1/3, 2/3)` and a nontrivial mixture phasor.

  No forbidden proof construct is used; all theorems are closed proofs.
-/
import Definitions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

namespace ChemRelation

/-! ### 1. Nonnegative ground-state weights / 非负基态权重 -/

/-- Ground-state oscillator strengths are nonnegative (Chinese): for
$E_{n_0}\le E_k$, $m_e>0$ and $\hbar^2>0$, the left card's oscillator
strength $f_{k n_0}=2m_e(E_k-E_{n_0})|x_{k n_0}|^2/\hbar^2$ is nonnegative.
基态振子强度非负：当 $E_{n_0}\le E_k$、$m_e>0$、$\hbar^2>0$ 时，左端卡片的
振子强度 $f_{k n_0}=2m_e(E_k-E_{n_0})|x_{k n_0}|^2/\hbar^2$ 非负。 -/
theorem oscillatorStrength_nonneg {N : ℕ} {me hbarSq : ℝ} {E : Fin N → ℝ}
    {x : Fin N → Fin N → ℝ} {n0 : Fin N} (hme : 0 < me) (hh : 0 < hbarSq)
    (hground : ∀ k, E n0 ≤ E k) (k : Fin N) :
    0 ≤ TRK.oscillatorStrength me hbarSq E x k n0 := by
  unfold TRK.oscillatorStrength
  apply div_nonneg
  · apply mul_nonneg
    · linarith
    · exact mul_nonneg (by linarith [hground k]) (sq_nonneg (x k n0))
  · exact le_of_lt hh

/-- The bridge weights sum to one (Chinese): this is the left card's
Thomas–Reiche–Kuhn sum rule `TRK.Card.card_trk_sum_rule` at the designated
ground state `n0`, transported along the bridge identification
`weight_eq`.
桥权重之和为 1：这正是左端卡片的 Thomas–Reiche–Kuhn 求和定则
`TRK.Card.card_trk_sum_rule` 在指定基态 `n0` 处的结论，沿桥识别
`weight_eq` 搬运得到。 -/
theorem sum_weights_eq_one (B : OscillatorPhasorBridge) :
    (∑ k, B.w k) = 1 := by
  have h := TRK.Card.card_trk_sum_rule (me := B.me) (hbarSq := B.hbarSq)
    (E := B.E) (x := B.x) (n := B.n0) B.me_pos.ne' B.hbarSq_pos.ne' B.canonical
  rw [← h]
  unfold TRK.trkSum
  exact Finset.sum_congr rfl (fun k _ => B.weight_eq k)

/-! ### 2. The conditional composition / 条件组合 -/

/-- **Main composition theorem** (Chinese): every `OscillatorPhasorBridge`
produces a composite phasor in the right card's universal disk.

The proof uses both accepted main results: the left card's
`TRK.Card.card_trk_sum_rule` supplies the normalisation of the weights, and
the right card's
`PHASOR.mixture_of_single_exponentials_mem_disk` supplies the convexity /
disk-membership conclusion.  The bridge identifications are explicit
hypotheses, not global axioms.

**主组合定理**：每个 `OscillatorPhasorBridge` 产生的复合相量都落在右端卡片的
普适圆盘内。证明同时使用两侧已接受的主结果：左端
`TRK.Card.card_trk_sum_rule` 提供权重归一化，右端
`PHASOR.mixture_of_single_exponentials_mem_disk` 提供凸性/圆盘隶属结论。
桥识别是显式假设，不是全局公理。 -/
theorem weightedPhasor_mem_disk (B : OscillatorPhasorBridge) :
    PHASOR.mixturePhasor B.w B.component ∈ PHASOR.phasorDisk := by
  have hw : ∀ k, 0 ≤ B.w k := by
    intro k
    rw [B.weight_eq k]
    exact oscillatorStrength_nonneg B.me_pos B.hbarSq_pos B.ground_le k
  have hsum : (∑ k, B.w k) = 1 := sum_weights_eq_one B
  have hcomp : B.component = fun k => PHASOR.singlePhasor (B.τ k) B.ω :=
    funext B.component_eq
  rw [hcomp]
  exact PHASOR.mixture_of_single_exponentials_mem_disk B.w B.τ (fun _ => B.ω)
    hw hsum B.τ_pos (fun _ => B.ω_nonneg)

/-- The composite phasor of a bridge is the bridge's own weighted mixture
(Chinese): definitional unfolding of `bridgePhasor`.
桥的复合相量就是桥自身的加权混合：`bridgePhasor` 的定义展开。 -/
theorem bridgePhasor_eq (B : OscillatorPhasorBridge) :
    bridgePhasor B = PHASOR.mixturePhasor B.w B.component := rfl

/-! ### 3. The DC corollary / 直流（零频）推论 -/

/-- At zero modulation frequency the composite phasor is `(1,0)` (Chinese):
every single-exponential phasor at $\omega=0$ is `(1,0)`, and the bridge
weights sum to one.  Thus the left card's sum rule is exactly the DC
normalisation of the composite phasor.
在零调制频率处复合相量为 `(1,0)`：每个单指数相量在 $\omega=0$ 处都是
`(1,0)`，且桥权重之和为 1。因此左端求和定则正是复合相量的直流归一化。 -/
theorem dc_bridgePhasor_eq (B : OscillatorPhasorBridge) (hω : B.ω = 0) :
    bridgePhasor B = PHASOR.mkPhasor 1 0 := by
  unfold bridgePhasor
  have hcomp : B.component = fun k => PHASOR.singlePhasor (B.τ k) B.ω :=
    funext B.component_eq
  rw [hcomp, hω]
  have hconst : (fun k => PHASOR.singlePhasor (B.τ k) (0 : ℝ)) =
      Function.const (Fin B.N) (PHASOR.mkPhasor 1 0) := by
    funext k
    simp [PHASOR.singlePhasor, PHASOR.singleG, PHASOR.singleS, PHASOR.mkPhasor]
  rw [hconst]
  unfold PHASOR.mixturePhasor
  rw [Finset.centerMass_const]
  simp [sum_weights_eq_one B]

/-! ### 4. Boundary: excited states and signed weights / 边界：激发态与带符号权重 -/

/-- The two-level energy levels used in the boundary example.
边界例子使用的二能级。 -/
def twoLevelE : Fin 2 → ℝ := ![0, 1]

/-- The two-level position matrix `x 0 1 = x 1 0 = 2`, diagonal zero.
二能级位置矩阵：`x 0 1 = x 1 0 = 2`，对角为零。 -/
def twoLevelX : Fin 2 → Fin 2 → ℝ := fun k n => if k = n then 0 else 2

/-- At the excited state `n=1` of the two-level example the oscillator
strength `f_{0,1}` is `-1` (Chinese): with `m_e=1`, `ℏ²=8`, `E=(0,1)` and
`x_{01}=2`, the left card gives `2·1·(0-1)·4/8 = -1`.
二能级例子在激发态 `n=1` 处振子强度 `f_{0,1}` 为 `-1`：取 `m_e=1`、
`ℏ²=8`、`E=(0,1)`、`x_{01}=2`，左端给出 `2·1·(0-1)·4/8 = -1`。 -/
theorem excited_state_weight_negative :
    TRK.oscillatorStrength 1 8 twoLevelE twoLevelX 0 1 = -1 := by
  unfold TRK.oscillatorStrength
  simp [twoLevelE, twoLevelX]
  norm_num

/-- At the excited state `n=1` the two-level total oscillator strength is
`-1`, not `1` (Chinese): the canonical-commutator hypothesis fails there and
the left card's sum rule does not apply.
二能级例子在激发态 `n=1` 处的总振子强度为 `-1` 而非 `1`：该处正则双对易子
假设不成立，左端求和定则不适用。 -/
theorem excited_state_sum_eq_neg_one :
    TRK.trkSum 1 8 twoLevelE twoLevelX 1 = -1 := by
  unfold TRK.trkSum TRK.oscillatorStrength
  simp [twoLevelE, twoLevelX, Fin.sum_univ_two]
  norm_num

/-- The right card's nonnegative-weight hypothesis fails at the excited state
(Chinese): `excited_state_weight_negative` gives a negative oscillator
strength, so the bridge identification would produce a negative mixture
weight.
右端卡片的非负权重假设在激发态失效：`excited_state_weight_negative` 给出负的
振子强度，因此桥识别会产生负的混合权重。 -/
theorem excited_state_weights_not_nonneg :
    ¬ (∀ k : Fin 2, 0 ≤ TRK.oscillatorStrength 1 8 twoLevelE twoLevelX k 1) := by
  intro h
  have h0 := h 0
  rw [excited_state_weight_negative] at h0
  norm_num at h0

/-! ### 5. Concrete non-empty witness / 具体非空见证 -/

/-- Energy levels of the three-level witness: `E = (0, 1, 2)`.
三级见证的能级：`E = (0, 1, 2)`。 -/
def witnessE : Fin 3 → ℝ := ![0, 1, 2]

/-- Position matrix of the three-level witness: the only nonzero elements are
`x 1 0 = x 0 1 = 1` and `x 2 0 = x 0 2 = 1`.
三级见证的位置矩阵：仅 `x 1 0 = x 0 1 = 1` 与 `x 2 0 = x 0 2 = 1` 非零。 -/
def witnessX : Fin 3 → Fin 3 → ℝ :=
  ![![0, 1, 1],
    ![1, 0, 0],
    ![1, 0, 0]]

/-- Lifetimes of the three-level witness: `τ = (1, 1, 2)`.
三级见证的寿命：`τ = (1, 1, 2)`。 -/
def witnessTau : Fin 3 → ℝ := ![1, 1, 2]

/-- The three-level witness weights: the ground-state oscillator strengths
`f_{k,0}` with `m_e = 1` and `ℏ² = 6`.
三级见证的权重：取 `m_e = 1`、`ℏ² = 6` 时的基态振子强度 `f_{k,0}`。 -/
noncomputable def witnessW : Fin 3 → ℝ :=
  fun k => TRK.oscillatorStrength 1 6 witnessE witnessX k 0

/-- The three-level witness phasors: `singlePhasor (τ k) 1`.
三级见证的相量：`singlePhasor (τ k) 1`。 -/
noncomputable def witnessComponent : Fin 3 → PHASOR.Phasor :=
  fun k => PHASOR.singlePhasor (witnessTau k) 1

/-- The concrete three-level bridge satisfying every field of
`OscillatorPhasorBridge` (Chinese): `N=3`, `m_e=1`, `ℏ²=6`,
`E=(0,1,2)`, only `x_{10}=x_{01}=x_{20}=x_{02}=1`, ground state `n0=0`,
`τ=(1,1,2)` and `ω=1`.  Its canonical double commutator is
`2(1·1 + 2·1) = 6 = ℏ²/m_e`, so the sum rule gives weights
`(0, 1/3, 2/3)`.
满足 `OscillatorPhasorBridge` 全部字段的具体三级桥：`N=3`、`m_e=1`、
`ℏ²=6`、`E=(0,1,2)`，仅 `x_{10}=x_{01}=x_{20}=x_{02}=1`，基态
`n0=0`，`τ=(1,1,2)`，`ω=1`。其正则双对易子为
`2(1·1 + 2·1) = 6 = ℏ²/m_e`，故求和定则给出权重 `(0, 1/3, 2/3)`。 -/
noncomputable def witnessBridge : OscillatorPhasorBridge where
  N := 3
  me := 1
  hbarSq := 6
  me_pos := by norm_num
  hbarSq_pos := by norm_num
  E := witnessE
  x := witnessX
  n0 := 0
  ground_le := by
    intro k
    fin_cases k <;> norm_num [witnessE]
  canonical := by
    unfold TRK.CanonicalCommutator TRK.doubleCommutatorDiag TRK.dipoleWeight
    simp [witnessE, witnessX, Fin.sum_univ_three]
    norm_num
  τ := witnessTau
  τ_pos := by
    intro k
    fin_cases k <;> norm_num [witnessTau]
  ω := 1
  ω_nonneg := by norm_num
  w := witnessW
  component := witnessComponent
  weight_eq := by intro k; rfl
  component_eq := by intro k; rfl

/-- The witness weights in coordinates: `w = (0, 1/3, 2/3)`.
见证权重的坐标形式：`w = (0, 1/3, 2/3)`。 -/
theorem witnessW_values :
    witnessW 0 = 0 ∧ witnessW 1 = 1 / 3 ∧ witnessW 2 = 2 / 3 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    unfold witnessW TRK.oscillatorStrength <;>
    simp [witnessE, witnessX] <;>
    norm_num

/-- The witness composite phasor is `(3/10, 13/30)` (Chinese): the weights
`(0, 1/3, 2/3)` mix `singlePhasor 1 1 = (1/2, 1/2)` and
`singlePhasor 2 1 = (1/5, 2/5)`.
见证复合相量为 `(3/10, 13/30)`：权重 `(0, 1/3, 2/3)` 混合
`singlePhasor 1 1 = (1/2, 1/2)` 与 `singlePhasor 2 1 = (1/5, 2/5)`。 -/
theorem witnessBridge_phasor_values :
    PHASOR.phasorG (PHASOR.mixturePhasor witnessW witnessComponent) = 3 / 10 ∧
    PHASOR.phasorS (PHASOR.mixturePhasor witnessW witnessComponent) = 13 / 30 := by
  have hsum : (∑ k : Fin 3, witnessW k) = 1 := by
    rw [Fin.sum_univ_three, witnessW_values.1, witnessW_values.2.1,
      witnessW_values.2.2]
    norm_num
  rw [PHASOR.mixturePhasor_eq_sum _ _ hsum]
  constructor
  · simp [witnessW, witnessComponent, witnessTau,
      witnessE, witnessX, TRK.oscillatorStrength,
      PHASOR.singlePhasor, PHASOR.singleG, PHASOR.singleS,
      PHASOR.mkPhasor, PHASOR.phasorG]
    rw [Fin.sum_univ_three]
    norm_num [witnessE, witnessX, witnessTau, TRK.oscillatorStrength]
  · simp [witnessW, witnessComponent, witnessTau,
      witnessE, witnessX, TRK.oscillatorStrength,
      PHASOR.singlePhasor, PHASOR.singleG, PHASOR.singleS,
      PHASOR.mkPhasor, PHASOR.phasorS]
    rw [Fin.sum_univ_three]
    norm_num [witnessE, witnessX, witnessTau, TRK.oscillatorStrength]

/-- The witness composite phasor is the explicit point `(3/10, 13/30)`.
见证复合相量就是显式点 `(3/10, 13/30)`。 -/
theorem witnessBridge_phasor_eq :
    PHASOR.mixturePhasor witnessW witnessComponent =
      PHASOR.mkPhasor (3 / 10) (13 / 30) := by
  ext i
  fin_cases i
  · simpa [PHASOR.phasorG, PHASOR.mkPhasor] using witnessBridge_phasor_values.1
  · simpa [PHASOR.phasorS, PHASOR.mkPhasor] using witnessBridge_phasor_values.2

/-- The concrete witness is non-empty and its composite phasor lies in the
universal disk, with the explicit coordinates `(3/10, 13/30)`.
具体见证非空，且其复合相量落在普适圆盘内，坐标为 `(3/10, 13/30)`。 -/
theorem witnessBridge_mem_disk_and_values :
    PHASOR.mixturePhasor witnessW witnessComponent ∈ PHASOR.phasorDisk ∧
    PHASOR.phasorG (PHASOR.mixturePhasor witnessW witnessComponent) = 3 / 10 ∧
    PHASOR.phasorS (PHASOR.mixturePhasor witnessW witnessComponent) = 13 / 30 := by
  refine ⟨?_, witnessBridge_phasor_values.1, witnessBridge_phasor_values.2⟩
  rw [witnessBridge_phasor_eq]
  apply PHASOR.mkPhasor_mem_disk
  norm_num

/-- The concrete bridge itself satisfies the main composition theorem
(Chinese): applying `weightedPhasor_mem_disk` to `witnessBridge` gives disk
membership without any further hypothesis.
具体桥本身满足主组合定理：把 `weightedPhasor_mem_disk` 应用于
`witnessBridge` 即得圆盘隶属，无需额外假设。 -/
theorem witnessBridge_general_membership :
    PHASOR.mixturePhasor witnessBridge.w witnessBridge.component ∈ PHASOR.phasorDisk :=
  weightedPhasor_mem_disk witnessBridge

end ChemRelation
