/-
  ChemLean relation task — proofs.

  Main declaration: `ChemRelation.Result` (proof of `ChemRelation.ResultStatement`).

  Every proof below is closed: no `sorry`, no `admit`, no project-specific axiom,
  no `native_decide`, no `unsafe`.  The only non-derived inputs are the two
  accepted interfaces (`Proofs/LeftInterface.lean`, `Proofs/RightInterface.lean`),
  whose declarations are copied verbatim.

  【中文】本模块给出关系工件全部证明。主定理 `ChemRelation.Result` 把左端的精确
  分解与右端的三次反幂外推组合起来；其余定理分别给出分解、误差、缺陷恒等式、
  唯一性、常数退化、模型必要性与一组具体见证。
-/
import Statements

namespace ChemRelation

open Koopmans CORRCBS

/-! ### Main theorem / 主定理 -/

/-- 【中文】**主结果（条件组合）**：精确电离能 $=$ 冻结轨道估计 $-\varepsilon_k$
$+$ 离子侧修正 $\Delta R$ $+$ 右端两点外推给出的相关修正。

[English] **Main result (conditional composition)**: the exact ionization energy
equals the frozen-orbital estimate $-\varepsilon_k$ plus the ion-side correction
$\Delta R$ plus the correlation correction produced by the right two-point
extrapolation. -/
theorem Result : ResultStatement := by
  intro ι _ _ B k c A n hk hn hbridge
  have hleft := Koopmans.exactIonizationEnergy_eq B k hk
  have hright :
      CORRCBS.cubicExtrapolate n (c n) (c (n - 1)) = B.correlationCorrection :=
    CORRCBS.cubicExtrapolate_eq_of_model hbridge
  unfold compositeIonizationEnergy frozenPlusRelaxation compositeCorrelationCorrection
  rw [hright]
  linarith

/-- 【中文】左端分解：$I_{exact}=-\varepsilon_k+\Delta R+\Delta C$。

[English] Left split: $I_{exact}=-\varepsilon_k+\Delta R+\Delta C$. -/
theorem split : SplitStatement := by
  intro ι _ _ B k hk
  have h := Koopmans.exactIonizationEnergy_eq B k hk
  unfold frozenPlusRelaxation
  linarith

/-- 【中文】误差形式：$\eta_k=\Delta R+\widehat{\Delta C}_\infty$。

[English] Error form: $\eta_k=\Delta R+\widehat{\Delta C}_\infty$. -/
theorem error : ErrorStatement := by
  intro ι _ _ B k c A n hn hbridge
  have hleft := Koopmans.koopmansError_eq_relaxation_add_correlation B k
  have hright :
      CORRCBS.cubicExtrapolate n (c n) (c (n - 1)) = B.correlationCorrection :=
    CORRCBS.cubicExtrapolate_eq_of_model hbridge
  unfold compositeKoopmansError compositeCorrelationCorrection
  rw [hright]
  linarith

/-- 【中文】缺陷恒等式：组合预测与精确电离能之差等于外推误差，与模型是否成立无关。

[English] Defect identity: the composite prediction minus the exact ionization
energy equals the extrapolation error, whether or not the model holds. -/
theorem defect : DefectStatement := by
  intro ι _ _ B k c n hk
  have h := Koopmans.exactIonizationEnergy_eq B k hk
  unfold compositeIonizationEnergy frozenPlusRelaxation compositeCorrelationCorrection
  linarith

/-- 【中文】唯一性：满足同一两点模型的两组常数必有相同的极限。

[English] Uniqueness: two parameter pairs satisfying the same two-point model
share the same limit. -/
theorem uniqueness : UniquenessStatement := by
  intro c Einf Einf' A A' n hn h1 h2
  have h1' : CORRCBS.cubicExtrapolate n (c n) (c (n - 1)) = Einf :=
    CORRCBS.cubicExtrapolate_eq_of_model h1
  have h2' : CORRCBS.cubicExtrapolate n (c n) (c (n - 1)) = Einf' :=
    CORRCBS.cubicExtrapolate_eq_of_model h2
  rw [← h1', ← h2']

/-- 【中文】常数退化：相邻两个相关修正相等时外推返回该常数。

[English] Constant regime: equal successive correlation corrections are returned
unchanged by the extrapolation. -/
theorem constantRegime : ConstantRegimeStatement := by
  intro n x hn
  have h : CORRCBS.IsCubicTwoPointModel (fun _ : ℕ => x) x 0 n :=
    ⟨hn, by simp, by simp⟩
  simpa using CORRCBS.cubicExtrapolate_eq_of_model h

/-! ### Computations for the concrete witness / 具体见证的计算 -/

/-- 【中文】基准的积分数据就是见证积分数据。
[English] The benchmark's integral data is the witness integral data. -/
lemma witnessBenchmark_W : witnessBenchmark.W = witnessW := rfl

/-- 【中文】基准的占据向量就是见证占据向量。
[English] The benchmark's occupation vector is the witness occupation vector. -/
lemma witnessBenchmark_n : witnessBenchmark.n = witnessN := rfl

/-- 【中文】`h 0 = -1/2`。 [English] `h 0 = -1/2`. -/
lemma witnessH_zero : witnessH 0 = -1 / 2 := by
  simp [witnessH]

/-- 【中文】`h 1 = 3/10`。 [English] `h 1 = 3/10`. -/
lemma witnessH_one : witnessH 1 = 3 / 10 := by
  simp [witnessH]

/-- 【中文】见证的中性 HF 能量为 `-1/2`。 [English] The witness neutral HF energy is `-1/2`. -/
lemma witness_hfEnergy : Koopmans.hfEnergy witnessW witnessN = -1 / 2 := by
  simp [Koopmans.hfEnergy, witnessW, witnessH, witnessN, witnessG, Fin.sum_univ_two]

/-- 【中文】见证的冻结轨道能量 $\varepsilon_0=-1/2$。
[English] The witness orbital energy $\varepsilon_0=-1/2$. -/
lemma witness_orbitalEnergy : Koopmans.orbitalEnergy witnessW witnessN 0 = -1 / 2 := by
  simp [Koopmans.orbitalEnergy, witnessW, witnessH, witnessN, witnessG, Fin.sum_univ_two]

/-- 【中文】从轨道 0 移去一个电子后占据向量为零。
[English] Removing one electron from orbital 0 gives the zero occupation vector. -/
lemma witness_removeOccupation :
    Koopmans.removeOccupation witnessN 0 = fun _ => 0 := by
  funext i
  fin_cases i <;>
    simp [Koopmans.removeOccupation, Koopmans.occupationChange, witnessN]

/-- 【中文】移去电子后的冻结离子 HF 能量为零。
[English] The frozen-ion HF energy after removal is zero. -/
lemma witness_hfEnergy_removed :
    Koopmans.hfEnergy witnessW (Koopmans.removeOccupation witnessN 0) = 0 := by
  rw [witness_removeOccupation]
  simp [Koopmans.hfEnergy]

/-- 【中文】见证的相关修正 $\Delta C=1/4$。 [English] The witness correlation correction is `1/4`. -/
lemma witness_correlationCorrection :
    witnessBenchmark.correlationCorrection = 1 / 4 := by
  show Koopmans.hfEnergy witnessW witnessN - (-3 / 4) = 1 / 4
  rw [witness_hfEnergy]
  norm_num

/-- 【中文】见证的弛豫修正 $\Delta R=-3/5$。 [English] The witness relaxation correction is `-3/5`. -/
lemma witness_relaxationCorrection :
    witnessBenchmark.relaxationCorrection 0 = -3 / 5 := by
  show (-3 / 5 : ℝ) - Koopmans.hfEnergy witnessW (Koopmans.removeOccupation witnessN 0) = -3 / 5
  rw [witness_hfEnergy_removed]
  norm_num

/-- 【中文】见证的精确电离能 $I=3/20$。 [English] The witness exact ionization energy is `3/20`. -/
lemma witness_exactIonization :
    witnessBenchmark.exactIonizationEnergy = 3 / 20 := by
  show (-3 / 5 : ℝ) - (-3 / 4) = 3 / 20
  norm_num

/-- 【中文】见证的 Koopmans 误差为 `3/20`。 [English] The witness Koopmans error is `3/20`. -/
lemma witness_koopmansError :
    witnessBenchmark.koopmansError 0 = -7 / 20 := by
  show ((-3 / 5 : ℝ) - (-3 / 4)) - (-(Koopmans.orbitalEnergy witnessW witnessN 0)) = -7 / 20
  rw [witness_orbitalEnergy]
  norm_num

/-- 【中文】见证的相关序列在 `n = 2` 处满足三点反幂两点模型（极限 `1/4`、振幅 `2`）。

[English] The witness correlation sequence satisfies the inverse-cubic two-point
model at `n = 2` (limit `1/4`, amplitude `2`). -/
lemma witness_model :
    CBSCorrelationBridge witnessBenchmark witnessCorrelationSeries 2 2 := by
  unfold CBSCorrelationBridge CORRCBS.IsCubicTwoPointModel
  rw [witness_correlationCorrection]
  refine ⟨by norm_num, ?_, ?_⟩
  · norm_num [witnessCorrelationSeries]
  · norm_num [witnessCorrelationSeries]

/-- 【中文】组合预测在见证点上等于精确电离能 `3/20`。

[English] The composite prediction at the witness point equals the exact
ionization energy `3/20`. -/
lemma witness_composite :
    compositeIonizationEnergy witnessBenchmark 0 2
        (witnessCorrelationSeries 2) (witnessCorrelationSeries 1) = 3 / 20 := by
  unfold compositeIonizationEnergy frozenPlusRelaxation compositeCorrelationCorrection
  rw [witnessBenchmark_W, witnessBenchmark_n]
  rw [witness_orbitalEnergy, witness_relaxationCorrection]
  norm_num [CORRCBS.cubicExtrapolate, CORRCBS.cardinalCube, witnessCorrelationSeries]

/-- 【中文】**具体见证**：所有前提在该点上非平凡地同时成立，且组合预测恰等于精确
电离能。$\Delta C=1/4$、$\Delta R=-3/5$、$I=3/20$、振幅 $A=2\ne0$、$c_2=1/2\ne c_1=9/4$。

[English] **Concrete witness**: all hypotheses hold simultaneously and
nontrivially at that point, and the composite prediction equals the exact
ionization energy. $\Delta C=1/4$, $\Delta R=-3/5$, $I=3/20$, amplitude
$A=2\ne0$, $c_2=1/2\ne c_1=9/4$. -/
theorem compositeWitness : WitnessStatement := by
  refine ⟨?_, witness_correlationCorrection, witness_relaxationCorrection,
    witness_exactIonization, witness_koopmansError, witness_model, by norm_num, ?_,
    witness_composite⟩
  · show Koopmans.IsOccupied witnessN 0
    rfl
  · norm_num [witnessCorrelationSeries]

/-- 【中文】第二个基准：与 `witnessBenchmark` 具有相同的 HF 积分数据与占据向量，
但中性精确能量为 `-1`，故精确电离能为 `2/5`。
[English] A second benchmark: same HF integral data and occupation vector as
`witnessBenchmark`, but neutral exact energy `-1`, hence exact ionization energy `2/5`. -/
noncomputable def witnessBenchmarkAlt : Koopmans.KoopmansBenchmark (Fin 2) where
  W := witnessW
  n := witnessN
  isOccupation := by
    intro i
    fin_cases i <;> norm_num [witnessN]
  E_ion_exact := -3 / 5
  E_neutral_exact := -1

/-- 【中文】第二个基准的精确电离能为 `2/5`。
[English] The second benchmark's exact ionization energy is `2/5`. -/
lemma alt_exactIonization :
    witnessBenchmarkAlt.exactIonizationEnergy = 2 / 5 := by
  show (-3 / 5 : ℝ) - (-1) = 2 / 5
  norm_num

/-- 【中文】**左端欠定**：同一 HF 数据、同一占据轨道，精确电离能分别为 `3/20` 与
`2/5`。故左端 HF 数据不能确定 $I_{exact}$，缺口正是右端所提供的相关修正。

[English] **Left underdetermination**: with the same HF data and the same occupied
orbital the exact ionization energies are `3/20` and `2/5`. The left HF data therefore
does not determine $I_{exact}$; the gap is exactly the correlation correction supplied
by the right endpoint. -/
theorem underdetermination : UnderdeterminationStatement := by
  refine ⟨witnessBenchmark, witnessBenchmarkAlt, 0, rfl, rfl, ?_, ?_, ?_⟩
  · show Koopmans.IsOccupied witnessN 0
    rfl
  · show Koopmans.IsOccupied witnessN 0
    rfl
  · rw [witness_exactIonization, alt_exactIonization]
    norm_num

/-- 【中文】**模型必要性 / 排除点**：在同一基准上取零相关序列，组合预测为
`-1/10`，而精确电离能为 `3/20`，二者不等。故桥前提不可去掉。

[English] **Necessity of the model / exclusion point**: on the same benchmark with
a vanishing correlation sequence the composite prediction is `-1/10` while the
exact ionization energy is `3/20`; they differ, so the bridge premise cannot be
dropped. -/
theorem modelIndispensable : ModelIndispensableStatement := by
  refine ⟨fun _ => 0, ?_⟩
  unfold compositeIonizationEnergy frozenPlusRelaxation compositeCorrelationCorrection
  rw [witnessBenchmark_W, witnessBenchmark_n]
  rw [witness_orbitalEnergy, witness_relaxationCorrection, witness_exactIonization]
  norm_num [CORRCBS.cubicExtrapolate, CORRCBS.cardinalCube]

end ChemRelation
