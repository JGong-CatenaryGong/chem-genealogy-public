/-
  ChemLean relation task — statements.

  LEFT  endpoint: TH-000057 v3, Koopmans' theorem (frozen-orbital HF estimate).
  RIGHT endpoint: TH-000070 v3, cubic correlation-energy basis-set extrapolation.

  【中文】本文件陈述关系工件的主声明 `ResultStatement`（由 `Proofs.lean` 中的
  `ChemRelation.Result` 证明），以及它的分解引理、误差引理、缺陷恒等式、唯一性、
  常数退化、模型必要性与一组具体见证。

  关系结论（条件组合 / conditionalComposition）：
  * 左端 `Koopmans.exactIonizationEnergy_eq` 给出精确电离能的精确分解
    $I_{exact}=-\varepsilon_k+\Delta R+\Delta C$，即左端把 $I_{exact}$ 确定到
    “差一个中性相关修正 $\Delta C$”；
  * 右端 `CORRCBS.cubicCorrelationExtrapolation` 在三次反幂两点模型下把 $\Delta C$
    的完全基组极限由相邻基数的两个值精确给出；
  * 组合后 $I_{exact}$ 完全由左端的 $-\varepsilon_k+\Delta R$ 与右端外推值确定，
    不再含未知的 $\Delta C$。

  【English】This file states the main declaration `ResultStatement` of the
  relation artifact (proved as `ChemRelation.Result` in `Proofs.lean`), together
  with its split lemma, the error lemma, the defect identity, uniqueness, the
  constant regime, the necessity of the model, and a concrete witness bundle.

  Relation verdict (conditional composition):
  * the left `Koopmans.exactIonizationEnergy_eq` gives the exact split
    $I_{exact}=-\varepsilon_k+\Delta R+\Delta C$, i.e. the left interface fixes
    $I_{exact}$ up to the neutral correlation correction $\Delta C$;
  * the right `CORRCBS.cubicCorrelationExtrapolation` determines the
    complete-basis-set limit of $\Delta C$ exactly from two successive cardinal
    values, under the inverse-cubic two-point model;
  * composed, $I_{exact}$ is fully determined by the left-hand
    $-\varepsilon_k+\Delta R$ and the right-hand extrapolated value, with no
    unknown $\Delta C$ left.
-/
import Definitions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ChemRelation

open Koopmans CORRCBS

/-! ### Main statement / 主声明 -/

/-- 【中文】**主声明**（条件组合）：对任意有限自旋轨道指标集上的 Koopmans 基准
`B`、占据自旋轨道 `k`、相关修正序列 `c`、振幅 `A` 与整数基数 `n ≥ 2`，若
1. `k` 在 `B` 的参考行列式中被占据；
2. `c` 在 `n` 与 `n-1` 处满足三次反幂两点模型（桥前提 `CBSCorrelationBridge`），
则精确电离能等于组合预测
$$I_{exact}=-\varepsilon_k+\Delta R+\frac{n^3c_n-(n-1)^3c_{n-1}}{n^3-(n-1)^3}.$$

[English] **Main statement** (conditional composition): for any Koopmans benchmark
`B` over a finite spin-orbital index type, occupied spin-orbital `k`, correlation
sequence `c`, amplitude `A`, and integer cardinal `n ≥ 2`, if
1. `k` is occupied in the reference determinant of `B`;
2. `c` satisfies the inverse-cubic two-point model at `n` and `n-1` (bridge
   premise `CBSCorrelationBridge`),
then the exact ionization energy equals the composite prediction
$$I_{exact}=-\varepsilon_k+\Delta R+\frac{n^3c_n-(n-1)^3c_{n-1}}{n^3-(n-1)^3}.$$ -/
def ResultStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (B : Koopmans.KoopmansBenchmark ι) (k : ι) (c : ℕ → ℝ) (A : ℝ) (n : ℕ),
    Koopmans.IsOccupied B.n k → 2 ≤ n → CBSCorrelationBridge B c A n →
    B.exactIonizationEnergy = compositeIonizationEnergy B k n (c n) (c (n - 1))

/-- 【中文】**左端分解**：精确电离能 $=$ 冻结轨道估计 $-\varepsilon_k$ 加离子侧
修正 $\Delta R$ 加中性相关修正 $\Delta C$。这是左端接口的精确恒等式，也是组合的
起点：左端把 $I_{exact}$ 确定到差一个 $\Delta C$。

[English] **Left split**: the exact ionization energy equals the frozen-orbital
estimate $-\varepsilon_k$ plus the ion-side correction $\Delta R$ plus the
neutral correlation correction $\Delta C$. This is the exact identity of the left
interface and the starting point of the composition: the left side fixes
$I_{exact}$ up to $\Delta C$. -/
def SplitStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (B : Koopmans.KoopmansBenchmark ι) (k : ι),
    Koopmans.IsOccupied B.n k →
    B.exactIonizationEnergy = frozenPlusRelaxation B k + B.correlationCorrection

/-- 【中文】**误差形式**：Koopmans 误差 $\eta_k=I_{exact}-(-\varepsilon_k)$ 等于
离子侧修正加外推后的相关修正。这把左端的误差分解与右端的外推直接对接。

[English] **Error form**: the Koopmans error
$\eta_k=I_{exact}-(-\varepsilon_k)$ equals the ion-side correction plus the
extrapolated correlation correction, directly joining the left error
decomposition to the right extrapolation. -/
def ErrorStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (B : Koopmans.KoopmansBenchmark ι) (k : ι) (c : ℕ → ℝ) (A : ℝ) (n : ℕ),
    2 ≤ n → CBSCorrelationBridge B c A n →
    B.koopmansError k = compositeKoopmansError B k n (c n) (c (n - 1))

/-- 【中文】**缺陷恒等式**：组合预测与精确电离能之差，恰好等于外推值与该基准真实
相关修正之差。无论模型是否成立，该恒等式都成立；模型成立时右端为零，模型失效时
右端就是组合的全部误差。这给出组合的精确适用边界。

[English] **Defect identity**: the difference between the composite prediction and
the exact ionization energy equals exactly the difference between the
extrapolated value and the true correlation correction of that benchmark. The
identity holds whether or not the model holds; under the model the right-hand
side vanishes, and when the model fails it is the entire error of the
composition. This gives the exact applicability boundary of the composition. -/
def DefectStatement : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (B : Koopmans.KoopmansBenchmark ι) (k : ι) (c : ℕ → ℝ) (n : ℕ),
    Koopmans.IsOccupied B.n k →
    compositeIonizationEnergy B k n (c n) (c (n - 1)) - B.exactIonizationEnergy
      = compositeCorrelationCorrection n (c n) (c (n - 1)) - B.correlationCorrection

/-- 【中文】**唯一性**：在相邻基数 `n`、`n-1` 上满足三次反幂两点模型的极限值只有
一个。因此右端给出的外推值不是“一种算法”，而是被模型唯一强制的值；组合预测也就
是模型下唯一可能的预测。

[English] **Uniqueness**: the limit value satisfying the inverse-cubic two-point
model at the successive cardinals `n`, `n-1` is unique. Hence the extrapolated
value is not "one algorithm among many" but the unique value forced by the
model, and the composite prediction is the only prediction the model allows. -/
def UniquenessStatement : Prop :=
  ∀ (c : ℕ → ℝ) (Einf Einf' A A' : ℝ) (n : ℕ),
    2 ≤ n → CORRCBS.IsCubicTwoPointModel c Einf A n →
    CORRCBS.IsCubicTwoPointModel c Einf' A' n → Einf = Einf'

/-- 【中文】**常数退化**：当相邻两个相关修正相等时，外推公式返回该常数。此时
$\Delta C$ 已是完全基组极限（振幅为零的退化情形），组合退化为左端的精确分解。

[English] **Constant regime**: when the two successive correlation corrections
coincide, the extrapolation returns that constant. Then $\Delta C$ is already at
the complete-basis-set limit (the degenerate zero-amplitude case) and the
composition reduces to the exact left split. -/
def ConstantRegimeStatement : Prop :=
  ∀ (n : ℕ) (x : ℝ), 2 ≤ n → CORRCBS.cubicExtrapolate n x x = x

/-! ### Concrete witness / 具体见证

The witness is a two-level closed-shell model (one occupied σ, one virtual σ*)
with nonzero off-diagonal Coulomb-minus-exchange integral `g₀₁ = g₁₀ = 1/5`,
`h = (-1/2, 3/10)`, neutral exact energy `-3/4` and ion exact energy `-3/5`.  Its
correlation correction is `ΔC = 1/4`, its relaxation correction `ΔR = -3/5`, and
its exact ionization energy `I = 3/20`.  The correlation sequence
`c₂ = 1/2`, `c₁ = 9/4` satisfies the inverse-cubic two-point model at `n = 2`
with limit `ΔC = 1/4` and nonzero amplitude `A = 2`.

见证是一个两能级闭壳层模型（一个占据 σ、一个虚 σ*），具有非零的非对角
库仑减交换积分 `g₀₁ = g₁₀ = 1/5`、`h = (-1/2, 3/10)`、中性精确能量 `-3/4`、
离子精确能量 `-3/5`。其相关修正 `ΔC = 1/4`、弛豫修正 `ΔR = -3/5`、精确电离能
`I = 3/20`（Koopmans 误差 `η = -7/20`）；相关序列 `c₂ = 1/2`、`c₁ = 9/4` 在 `n = 2` 处满足三次反幂两点模型，
极限为 `ΔC = 1/4`，振幅 `A = 2` 非零。 -/

/-- 【中文】见证的核心哈密顿量对角元 $h=(h_{00},h_{11})=(-1/2,3/10)$。

[English] Core-Hamiltonian diagonal of the witness, $h=(-1/2,3/10)$. -/
noncomputable def witnessH : Fin 2 → ℝ := fun i => if i = 0 then -1 / 2 else 3 / 10

/-- 【中文】见证的库仑减交换积分：$g_{ij}=0$（$i=j$）、$g_{ij}=1/5$（$i\ne j$）。

[English] Coulomb-minus-exchange integrals of the witness: $g_{ij}=0$ for $i=j$
and $g_{ij}=1/5$ for $i\ne j$. -/
noncomputable def witnessG : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 1 / 5

/-- 【中文】见证的积分数据（满足 `g_symm` 与 `g_self`）。

[English] Integral data of the witness (satisfying `g_symm` and `g_self`). -/
noncomputable def witnessW : Koopmans.OrbitalIntegrals (Fin 2) where
  h := witnessH
  g := witnessG
  g_symm := by
    intro i j
    by_cases h : i = j
    · subst h
      simp [witnessG]
    · have h' : j ≠ i := fun hji => h hji.symm
      simp [witnessG, h, h']
  g_self := by
    intro i
    simp [witnessG]
  convention :=
    { symbol := "ε_k"
      unit := "Hartree (atomic units) or coherent SI energy"
      reference := "two-level frozen-orbital witness of the relation artifact" }

/-- 【中文】见证的占据数：轨道 0 占据、轨道 1 为空。

[English] Occupation vector of the witness: orbital 0 occupied, orbital 1 virtual. -/
def witnessN : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

/-- 【中文】见证基准：中性精确能量 `-3/4`、离子精确能量 `-3/5`。

[English] Benchmark of the witness: neutral exact energy `-3/4`, ion exact
energy `-3/5`. -/
noncomputable def witnessBenchmark : Koopmans.KoopmansBenchmark (Fin 2) where
  W := witnessW
  n := witnessN
  isOccupation := by
    intro i
    fin_cases i <;> norm_num [witnessN]
  E_ion_exact := -3 / 5
  E_neutral_exact := -3 / 4

/-- 【中文】见证的相关修正序列：`c₂ = 1/2`、`c₁ = 9/4`，其余为零。它以极限
`1/4` 与振幅 `2` 满足 `n = 2` 处的三次反幂两点模型。

[English] Correlation sequence of the witness: `c₂ = 1/2`, `c₁ = 9/4`, all other
entries zero. It satisfies the inverse-cubic two-point model at `n = 2` with
limit `1/4` and amplitude `2`. -/
noncomputable def witnessCorrelationSeries : ℕ → ℝ :=
  fun j => if j = 1 then 9 / 4 else if j = 2 then 1 / 2 else 0

/-- 【中文】**见证包**：上列对象的具体数值，以及组合预测在该点上的取值。
它表明主声明的前提可以非平凡地同时满足（$\Delta C\ne0$、$\Delta R\ne0$、
振幅 $A=2\ne0$、相邻相关修正互不相同），且组合预测恰等于精确电离能。

[English] **Witness bundle**: the concrete values of the objects above and the
value of the composite prediction at that point. It shows that the hypotheses of
the main statement are simultaneously satisfiable nontrivially
($\Delta C\ne0$, $\Delta R\ne0$, amplitude $A=2\ne0$, successive correlation
corrections distinct) and that the composite prediction equals the exact
ionization energy. -/
def WitnessStatement : Prop :=
  Koopmans.IsOccupied witnessBenchmark.n 0 ∧
    witnessBenchmark.correlationCorrection = 1 / 4 ∧
    witnessBenchmark.relaxationCorrection 0 = -3 / 5 ∧
    witnessBenchmark.exactIonizationEnergy = 3 / 20 ∧
    witnessBenchmark.koopmansError 0 = -7 / 20 ∧
    CBSCorrelationBridge witnessBenchmark witnessCorrelationSeries 2 2 ∧
    (2 : ℝ) ≠ 0 ∧
    witnessCorrelationSeries 2 ≠ witnessCorrelationSeries 1 ∧
    compositeIonizationEnergy witnessBenchmark 0 2
      (witnessCorrelationSeries 2) (witnessCorrelationSeries 1) = 3 / 20

/-- 【中文】**左端欠定**：存在两个基准，它们具有完全相同的 HF 积分数据与占据向量
（因此相同的 $-\varepsilon_k$ 与相同的冻结轨道结构），但精确电离能不同。这说明左端
接口的 HF 数据本身不足以确定 $I_{exact}$：缺的正是中性相关修正 $\Delta C$，也就是
右端外推所提供的量。组合因此不是把左端结论换个写法，而是真正补充了信息。

[English] **Left underdetermination**: there are two benchmarks with exactly the same
HF integral data and occupation vector (hence the same $-\varepsilon_k$ and the same
frozen-orbital structure) but different exact ionization energies. Hence the HF data of
the left interface alone does not determine $I_{exact}$: what is missing is precisely
the neutral correlation correction $\Delta C$, i.e. the quantity the right
extrapolation supplies. The composition therefore adds information rather than
restating the left result. -/
def UnderdeterminationStatement : Prop :=
  ∃ (B₁ B₂ : Koopmans.KoopmansBenchmark (Fin 2)) (k : Fin 2),
    B₁.W = B₂.W ∧ B₁.n = B₂.n ∧ Koopmans.IsOccupied B₁.n k ∧
      Koopmans.IsOccupied B₂.n k ∧ B₁.exactIonizationEnergy ≠ B₂.exactIonizationEnergy

/-- 【中文】**排除点 / 模型必要性**：在同一基准上，把相关修正序列取成零序列后，
组合预测与精确电离能不相等。因此桥前提（三次反幂两点模型）不是冗余假设：
去掉它，条件组合的结论就失效。

[English] **Exclusion point / necessity of the model**: on the same benchmark,
taking the correlation sequence to be identically zero makes the composite
prediction differ from the exact ionization energy. Hence the bridge premise
(the inverse-cubic two-point model) is not redundant: without it the conclusion
of the conditional composition fails. -/
def ModelIndispensableStatement : Prop :=
  ∃ c : ℕ → ℝ,
    compositeIonizationEnergy witnessBenchmark 0 2 (c 2) (c 1)
      ≠ witnessBenchmark.exactIonizationEnergy

end ChemRelation
