/-
  Relation package: TH-000027 (Fluorescence–Phosphorescence) ×
                    TH-000087 (Franck–Condon factors / Huang–Rhys Poisson distribution)

  Definitions.lean — 桥接定义与符号映射 / bridge definitions and symbol mapping.

  【中文】本文件在两侧已接受接口之上定义关系分析的**组合方案**（composed scheme）：
  左侧的两态动力学能级方案（S₁/T₁ 分支比）与右侧的等频纯位移谐振振动流形
  （Franck–Condon / Huang–Rhys 振动分支权重）被并置为同一对象 `ComposedScheme`。

  桥前提（在 Lean 中以显式结构字段或定理假设出现，见 `bridge_premises`）：
  - B1 振动分支权重：三重态流形在末振动量子数 $v$ 上的分布由右侧 Poincaré/Poisson
    权重 $P_v$（`FCPOIS.DisplacedEqualFrequencyModel.intensity`）给出；
  - B2 分支独立（层级无关）：T₁ 每个振动能级的辐射/非辐射分支与该能级无关，
    都等于左侧的电子分支比 $k_P/(k_P+k_{NR})$；这一前提在主定理中以显式假设
    `hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching` 出现；
  - B3 两阶段分支的乘法规则：先按左侧的 S₁→T₁ 系间窜越分支比布居 T₁，再按
    T₁ 内分支与该振动权重独立相乘，即下面的 `levelYield` 定义；
  - B4 振动弛豫已完成：发射前 T₁ 的振动布居已按稳态 Franck–Condon 包络分布，
    两卡均未建模振动弛豫动力学（写入 premise_gaps）。

  [English] On top of the two accepted interfaces this file defines the **composed
  scheme** of the relation analysis: the left two-state kinetic level scheme (S₁/T₁
  branching ratios) is juxtaposed with the right equal-frequency, purely displaced
  harmonic vibronic manifold (Franck–Condon / Huang–Rhys vibrational branch weights)
  as a single object `ComposedScheme`.

  Bridge premises (made explicit in Lean as structure fields or theorem hypotheses;
  see `bridge_premises`):
  - B1 vibrational branch weights: the triplet manifold is distributed over the final
    vibrational quantum number $v$ with the right side's Poisson weights $P_v$
    (`FCPOIS.DisplacedEqualFrequencyModel.intensity`);
  - B2 level-independent branching: the radiative/nonradiative branching of every T₁
    vibrational level is independent of $v$ and equals the left side's electronic
    branching ratio $k_P/(k_P+k_{NR})$; this premise appears in the main theorem as
    the explicit hypothesis `hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching`;
  - B3 multiplication rule for the two-stage branching: T₁ is first populated with the
    left side's S₁→T₁ intersystem-crossing branching ratio and then branches via the
    level-independent T₁ branching times the vibrational weight, i.e. `levelYield`
    below;
  - B4 vibrational relaxation completed: before emission the T₁ vibrational population
    follows the steady-state Franck–Condon envelope; neither card models vibrational
    relaxation kinetics (recorded in `premise_gaps`).
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open scoped BigOperators

noncomputable section

/-- 组合方案：左侧两态动力学能级方案 + 右侧等频纯位移谐振振动流形。
    这是桥前提 B1 的载体：振动流形由右侧模型的 `intensity` 提供。
    Composed scheme: the left two-state kinetic level scheme plus the right
    equal-frequency, purely displaced harmonic vibronic manifold.  This carries
    bridge premise B1: the vibrational weights are the right model's `intensity`. -/
structure ComposedScheme where
  /-- 左侧 TH-000027 的两态能级方案。/ The left TH-000027 two-state level scheme. -/
  kinetics : FluorPhos.LevelScheme
  /-- 右侧 TH-000087 的等频纯位移谐振模型。/ The right TH-000087 displaced model. -/
  vibrations : FCPOIS.DisplacedEqualFrequencyModel

namespace ComposedScheme

variable (C : ComposedScheme)

/-- 桥前提 B2+B3 的显式载体：给定 T₁ 各振动能级的辐射分支函数 `b`，第 `v` 个振动能级
    上的磷光产率为“S₁→T₁ 系间窜越分支比 × 该能级 T₁ 分支 × 该能级振动权重”的乘积。
    Explicit carrier of bridge premises B2+B3: given the per-level radiative branching
    function `b` of T₁, the phosphorescence yield at vibrational level `v` is the
    product of the S₁→T₁ intersystem-crossing branching ratio, the T₁ branching at
    that level, and the vibrational weight of that level. -/
def levelYield (b : ℕ → ℝ) (v : ℕ) : ℝ :=
  C.kinetics.intersystemCrossingYield * (b v * C.vibrations.intensity v)

/-- 在第 `v` 个振动能级上，磷光产率与荧光产率之比（未求和）。
    Un-summed ratio of the level-resolved phosphorescence yield to the fluorescence
    yield at vibrational level `v`. -/
def levelRatio (b : ℕ → ℝ) (v : ℕ) : ℝ :=
  C.levelYield b v / C.kinetics.fluorescenceYield

/-- 主定理假设 `hb` 下的化简形式：层级无关分支使 `levelYield` 等于左侧磷光产率乘以
    右侧振动权重。这是桥前提 B2 的直接算术后果。
    Simplification of `levelYield` under the main theorem's hypothesis `hb`:
    level-independent branching makes the level yield the left phosphorescence yield
    times the right vibrational weight — a direct arithmetic consequence of B2. -/
theorem levelYield_eq_phosphorescence_mul (b : ℕ → ℝ)
    (hb : ∀ v, b v = C.kinetics.tripletPhosphorescenceBranching) (v : ℕ) :
    C.levelYield b v = C.kinetics.phosphorescenceYield * C.vibrations.intensity v := by
  unfold levelYield FluorPhos.LevelScheme.phosphorescenceYield
  rw [hb v, mul_assoc]

end ComposedScheme

end

end ChemRelation
