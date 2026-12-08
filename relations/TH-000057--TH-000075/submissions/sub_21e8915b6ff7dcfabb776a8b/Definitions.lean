/-
  ChemRelation — Definitions.lean
  关系任务：TH-000057（Koopmans 定理 / KOOP）↔ TH-000075（势能面驻点分类 / PESSTAT）
  Relation task: TH-000057 (Koopmans' theorem) ↔ TH-000075 (PES stationary-point classification)

  【中文】本文件定义关系分析所用的桥接骨架：**一维仿射–二次切片** `SliceData`。
  它不是任一侧理论的替代物，而是一个只保留「能量沿单一指标坐标变化」这一层信息的
  公共坐标架：

  * `level`：参考点处的能量；
  * `slope`：沿该坐标的一阶系数（斜率）；
  * `curvature`：沿该坐标的二阶系数（曲率）；
  * `valueAt t`：切片在步长 `t` 处的取值 $L + t\,s + \tfrac12 c\,t^2$。

  两侧的切片由此定义：
  * `leftSlice`：左侧冻结轨道 HF 能量沿「轨道 `k` 的占据数」这一坐标的切片，
    $E_{HF}$ 的参考值、轨道能量 $\varepsilon_k$ 与二阶系数 $g_{kk}$；
  * `rightSlice`：右侧二次势能面沿「简正模 `i`」这一坐标的切片，能级 $U_0$、
    一阶系数（驻点处为零）与本征值 $\lambda_i$。

  两个切片是否真能把两侧的能量律完整表示出来，是 `Proofs.lean` 中的定理，
  而非定义的一部分——定义只固定语言。

  【English】This file defines the bridge skeleton used by the relation analysis: the
  **one-dimensional affine–quadratic slice** `SliceData`. It is not a replacement for
  either theory; it is a common coordinate frame that keeps only the information
  "how the energy varies along a single index coordinate":

  * `level`: the energy at the reference point;
  * `slope`: the first-order coefficient along that coordinate;
  * `curvature`: the second-order coefficient along that coordinate;
  * `valueAt t`: the slice value at step `t`, $L + t\,s + \tfrac12 c\,t^2$.

  The two sides' slices are defined from it:
  * `leftSlice`: the frozen-orbital HF energy sliced along the coordinate
    "occupation number of orbital `k`" — the HF reference value, the orbital energy
    $\varepsilon_k$, and the second-order coefficient $g_{kk}$;
  * `rightSlice`: the right quadratic potential-energy surface sliced along the
    coordinate "normal mode `i`" — the level $U_0$, the first-order coefficient
    (zero at a stationary point) and the eigenvalue $\lambda_i$.

  Whether these slices represent the two energy laws *completely* is a theorem in
  `Proofs.lean`, not part of the definition: the definition only fixes the language.
-/
import ChemLean.Kernel.Units
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- 【中文】一维仿射–二次切片数据：参考能量 `level`、一阶系数 `slope`、二阶系数
`curvature`。它是两侧能量律在「单一指标坐标」上的公共坐标架。

[English] One-dimensional affine–quadratic slice data: reference energy `level`,
first-order coefficient `slope`, second-order coefficient `curvature`. It is the common
coordinate frame of the two energy laws along a single index coordinate. -/
structure SliceData where
  /-- 【中文】参考点处的能量 / [English] energy at the reference point -/
  level : ℝ
  /-- 【中文】一阶系数（斜率）/ [English] first-order coefficient (slope) -/
  slope : ℝ
  /-- 【中文】二阶系数（曲率）/ [English] second-order coefficient (curvature) -/
  curvature : ℝ

namespace SliceData

/-- 【中文】切片在步长 `t` 处的取值
$$f(t) = L + t\,s + \tfrac12\,c\,t^{2}.$$

[English] The slice value at step `t`:
$$f(t) = L + t\,s + \tfrac12\,c\,t^{2}.$$ -/
noncomputable def valueAt (S : SliceData) (t : ℝ) : ℝ :=
  S.level + t * S.slope + (1 / 2) * S.curvature * t ^ 2

/-- 【中文】切片在参考点是驻点：一阶系数为零。这是右侧卡片驻点条件
$\nabla U(q_0)=0$ 沿单一坐标的读法。

[English] The slice is stationary at its reference point: the first-order coefficient
vanishes. This is the single-coordinate reading of the right card's stationarity
condition $\nabla U(q_0)=0$. -/
def IsStationary (S : SliceData) : Prop :=
  S.slope = 0

/-- 【中文】切片是平坦的：二阶系数为零，沿该坐标能量没有二次项。

[English] The slice is flat: the second-order coefficient vanishes, so the energy has no
quadratic term along that coordinate. -/
def IsFlat (S : SliceData) : Prop :=
  S.curvature = 0

/-- 【中文】切片落在右侧分类机器可作用的范围内：既驻点（斜率零）又非平坦（曲率非零）。
这正是右侧 `IsNonsingular` + 驻点条件的沿单一坐标读法。

[English] The slice lies in the range where the right classification machinery can act:
both stationary (zero slope) and non-flat (nonzero curvature). This is the
single-coordinate reading of the right side's `IsNonsingular` together with
stationarity. -/
def IsClassifiable (S : SliceData) : Prop :=
  S.IsStationary ∧ ¬ S.IsFlat

/-- 【中文】切片形如「局部极小」：驻点且曲率为正（正定 Hessian 的单一坐标读法）。

[English] The slice looks like a local minimum: stationary with positive curvature (the
single-coordinate reading of a positive definite Hessian). -/
def IsMinimumLike (S : SliceData) : Prop :=
  S.IsStationary ∧ 0 < S.curvature

/-- 【中文】切片形如「一阶鞍点的唯一不稳定模」：驻点且曲率为负。

[English] The slice looks like the unique unstable mode of a first-order saddle point:
stationary with negative curvature. -/
def IsSaddleLike (S : SliceData) : Prop :=
  S.IsStationary ∧ S.curvature < 0

end SliceData

/-- 【中文】左侧切片：冻结轨道 Hartree–Fock 能量沿「轨道 `k` 的占据数」这一坐标的
切片。参考值是中性分子的 HF 能量 $E_{HF}(n)$，一阶系数是 Fock 轨道能量
$\varepsilon_k$，二阶系数是自相互作用项 $g_{kk}$（左侧工件以 `OrbitalIntegrals.g_self`
把它固定为零）。

[English] The left slice: the frozen-orbital Hartree–Fock energy sliced along the
coordinate "occupation number of orbital `k`". The reference value is the neutral
molecule's HF energy $E_{HF}(n)$, the first-order coefficient is the Fock orbital energy
$\varepsilon_k$, and the second-order coefficient is the self-interaction term $g_{kk}$
(which the left artifact fixes to zero through `OrbitalIntegrals.g_self`). -/
noncomputable def leftSlice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) : SliceData where
  level := Koopmans.hfEnergy W n
  slope := Koopmans.orbitalEnergy W n k
  curvature := 0

/-- 【中文】右侧切片：二次势能面沿「简正模 `i`」这一坐标的切片。参考值是能级 $U_0$，
一阶系数在驻点几何处为零，二阶系数是 Hessian 本征值 $\lambda_i$。

[English] The right slice: the quadratic potential-energy surface sliced along the
coordinate "normal mode `i`". The reference value is the level $U_0$, the first-order
coefficient vanishes at the stationary geometry, and the second-order coefficient is the
Hessian eigenvalue $\lambda_i$. -/
def rightSlice {m : ℕ} (M : PESStat.StationaryModel m) (i : Fin m) : SliceData where
  level := M.level
  slope := 0
  curvature := M.curvature i

end ChemRelation
