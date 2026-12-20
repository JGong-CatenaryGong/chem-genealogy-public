import Proofs

/-!
# ChemRelation — theory document

`conditionalComposition` between TH-000218 (exact Kohn–Sham ionization
potential and fractional-charge piecewise linearity) and TH-000235
(conical-intersection seam accessibility in a compact domain).

The bridge realizes the nuclear-coordinate line `Q = ℝ` and specializes the
CISEAM two-level Hamiltonian to the diagonal case `a(x) = S.energy x`,
`b = d = 0`. The gap becomes `|S.energy x|` and the seam becomes the zero set
of the energy. Left global continuity then feeds the right compact-domain
uniform-gap/accessibility dichotomy.
-/

namespace ChemRelation

/-- Bundle of the relation results and the concrete witness. -/
structure Bundle where
  result : ResultStatement
  witness : witnessStatement

/-- All fields are supplied by checked theorems in `Proofs.lean`. -/
def bundle : Bundle :=
  { result := Result
    witness := witness }

/-- Bilingual summary of the relation and its boundary. -/
def theory_summary : String :=
  "在 `Q = ℝ` 的一维标量能量特化中证明 `conditionalComposition`：取左端 TH-000218 的精确分数电荷 KS 能量 " ++
  "`S.energy : ℝ → ℝ`，令右端 TH-000235 的二能级系数为 `a(x)=S.energy x`、`b=d=0`，则 CISEAM 绝热能隙退化为 " ++
  "`ksGap S x = |S.energy x|`（`ksGapAbs`），CI 缝退化为能量零点集 `ksSeam S = {x | S.energy x = 0}`" ++
  "（`ksSeamZeroSet`）。当每个相邻整数区间均容许（`h_all : ∀ M, IntervalAdmissible S M`）时，左端 " ++
  "`continuous_energy` 给出 `Continuous S.energy`，于是右端 `seam_accessibility_dichotomy` 推出：任意紧集 " ++
  "`D⊆ℝ` 要么存在统一正下界 `ε>0` 使 `ε≤ksGap S x`，要么存在 `x∈D` 使 `ksGap S x=0`；当 `D∩ksSeam S=∅` " ++
  "时任何 `D` 内连续路径不到达缝（`ksPathExclusion`），当交集非空时存在零能隙点（`ksZeroAccessible`）。" ++
  "见证用左端 `linearModel` 的 `E(x)=-x`：`ksGap 0=0`、`ksGap 1=1`，在 `[1,2]` 上 `ksGap≥1` 且无零点。" ++
  "该关系只把 KS 能量当作标量连续函数并取对角线两能级模型 `b=d=0`，不使用 HOMO/电离势/分段仿射物理定律，" ++
  "也不声称一般锥形交叉（非零耦合 `b`）或非绝热动力学由此推出。" ++
  " / A `conditionalComposition` is proved in the one-dimensional scalar-energy specialization on `Q = ℝ`: " ++
  "take the left TH-000218 exact fractional-charge KS energy `S.energy : ℝ → ℝ` and set the right TH-000235 " ++
  "two-level coefficients to `a(x)=S.energy x`, `b=d=0`; then the CISEAM adiabatic gap becomes " ++
  "`ksGap S x = |S.energy x|` (`ksGapAbs`) and the CI seam becomes the zero set `ksSeam S = {x | S.energy x = 0}` " ++
  "(`ksSeamZeroSet`). When every adjacent integer interval is admissible (`h_all : ∀ M, IntervalAdmissible S M`), " ++
  "the left `continuous_energy` gives `Continuous S.energy`, and the right `seam_accessibility_dichotomy` yields " ++
  "that every compact `D⊆ℝ` either has a uniform positive lower bound `ε>0` with `ε≤ksGap S x`, or contains " ++
  "`x∈D` with `ksGap S x=0`; if `D∩ksSeam S=∅`, no continuous path contained in `D` reaches the seam " ++
  "(`ksPathExclusion`), and if the intersection is nonempty, a zero-gap point is accessible (`ksZeroAccessible`). " ++
  "The witness uses the left `linearModel` energy `E(x)=-x`: `ksGap 0=0`, `ksGap 1=1`, on `[1,2]` the gap is at " ++
  "least `1`, and no zero lies there. The relation treats the KS energy only as a continuous scalar function and " ++
  "uses the diagonal two-level specialization `b=d=0`; it does not use the HOMO/ionization/piecewise-affine " ++
  "physical laws and does not claim that general conical intersections with nonzero coupling `b` or nonadiabatic " ++
  "dynamics follow."

end ChemRelation
