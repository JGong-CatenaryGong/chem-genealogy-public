/-
  ChemRelation — relation-level definitions for the exploration of the relation
  between

  * TH-000027 "荧光与磷光" (Fluorescence-Phosphorescence, namespace `FluorPhos`,
    version 3), interface copy `Proofs/LeftInterface.lean`, and
  * TH-000039 "Stokes 位移" (Stokes Shift, namespace `StokesShift`, version 3),
    interface copy `Proofs/RightInterface.lean`.

  The two accepted card-level results live in different mathematical models:

  * left: a two-state (S₁/T₁) kinetic branching scheme with five nonnegative
    rate constants.  The phosphorescence-to-fluorescence yield ratio is
    $\Phi_P/\Phi_F=(k_{ISC}/k_F)\,(k_P/(k_P+k_{NR}))$
    (`FluorPhos.LevelScheme.phosphorescenceYield_div_fluorescenceYield`);
    the S₁ total rate $k_F+k_{ISC}+k_{IC}$ is a common multiplicative factor of
    $\Phi_F$ and $\Phi_P$ and cancels from their ratio, so the ratio does not
    depend on $k_{IC}$.
  * right: two equal-curvature harmonic surfaces
    $S_0(q)=\lambda q^2$, $S_1(q)=\lambda(q-1)^2+e_{00}$.  The Stokes shift is
    $\Delta E=E_{abs}-E_{em}=2\lambda$
    (`StokesShift.stokes_shift_eq_two_lambda`); the zero–zero energy $e_{00}$ is
    a common additive term of $E_{abs}$ and $E_{em}$ and cancels from their
    difference, so the shift does not depend on $e_{00}$
    (`StokesShift.stokes_shift_independent_of_e00`).

  No literal identification of a dimensionless yield ratio with an energy shift
  is contained in either Theory Card.  This module therefore introduces only an
  *explicit formal encoding bridge* `RatioShiftBridge`: the right curvature
  parameter is set to the unique number $\lambda_B(L)=\frac12\Phi_P/\Phi_F$ that
  makes the right shift equal to the left ratio.  The bridge is a formal
  comparison device, not a physical claim that a reorganisation energy is a
  yield ratio; both sides are compared as bare reals in one numerical domain,
  without unit conversion.

  The two nuisance parameters are `kIC` (left, changed by `withIC`) and `e00`
  (right, carried by the surface model).  They play the same structural role:
  each moves both companion observables by a common perturbation while leaving
  the headline invariant fixed.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace ChemRelation

/-! ### The two headline invariants -/

/-- 左端不变量：磷光产率与荧光产率之比 $\Phi_P/\Phi_F$。
    Left invariant: the phosphorescence-to-fluorescence yield ratio
    $\Phi_P/\Phi_F$. -/
noncomputable def leftInvariant (L : FluorPhos.LevelScheme) : ℝ :=
  L.phosphorescenceYield / L.fluorescenceYield

/-- 右端不变量：Stokes 位移 $\Delta E=E_{abs}-E_{em}$。
    Right invariant: the Stokes shift $\Delta E=E_{abs}-E_{em}$. -/
noncomputable def rightInvariant (lam e00 : ℝ) : ℝ :=
  StokesShift.stokesShift lam e00

/-! ### The formal encoding bridge -/

/-- 桥曲率参数（中文）：由左端速率常数给出的形式编码值
$\lambda_B(L)=\frac12\,(k_{ISC}/k_F)\,(k_P/(k_P+k_{NR}))$。它是使右端
$\Delta E=2\lambda$ 恰等于左端 $\Phi_P/\Phi_F$ 的唯一 $\lambda$（见
`ChemRelation.bridgeLam_unique`）。这是形式编码，不是“重组能等于产率比”的物理断言。

Bridge curvature parameter: the formal encoding value
$\lambda_B(L)=\frac12\,(k_{ISC}/k_F)\,(k_P/(k_P+k_{NR}))$ of the left rate
constants.  It is the unique $\lambda$ for which the right shift $\Delta E=2\lambda$
equals the left ratio $\Phi_P/\Phi_F$ (see `ChemRelation.bridgeLam_unique`).
This is a formal encoding, not the physical assertion that a reorganisation
energy equals a yield ratio. -/
noncomputable def bridgeLam (L : FluorPhos.LevelScheme) : ℝ :=
  (L.kISC / L.kF) * (L.kP / (L.kP + L.kNR)) / 2

/-- 形式编码桥 `RatioShiftBridge`（中文）：携带桥前提的显式载体。字段 `lam` 是右端
曲率参数；`lam_eq` 声明它等于左端表达式 `bridgeLam L`；`lam_pos` 声明它严格为正，
这是右端卡片 $\lambda>0$ 适用域在桥下的像。该结构是每条关系定理的显式假设，不是
全局公理。

Formal encoding bridge `RatioShiftBridge`: the explicit carrier of the bridge
premises.  Field `lam` is the right-hand curvature parameter; `lam_eq` states
that it equals the left expression `bridgeLam L`; `lam_pos` states that it is
strictly positive, the image under the bridge of the right card's $\lambda>0$
scope.  The structure is an explicit hypothesis of every relation theorem, never
a global assumption. -/
structure RatioShiftBridge (L : FluorPhos.LevelScheme) where
  /-- 右端曲率／重组参数 $\lambda$。Right-hand curvature/reorganisation parameter. -/
  lam : ℝ
  /-- 桥前提 B1：`lam` 等于左端形式编码值 `bridgeLam L`。
      Bridge B1: `lam` equals the left encoding value `bridgeLam L`. -/
  lam_eq : lam = bridgeLam L
  /-- 桥前提 B2：`lam > 0`（右端卡片的适用域）。
      Bridge B2: `lam > 0` (the right card's scope). -/
  lam_pos : 0 < lam

/-- 规范编码桥（中文）：当左端的系间窜越与磷光通道都开放时
（$k_{ISC}>0$、$k_P>0$），`canonicalBridge` 给出一个满足全部桥字段的
`RatioShiftBridge L`。它证明在非退化子空间上桥非空。

Canonical encoding bridge: when both the intersystem-crossing and the
phosphorescence channels of the left side are open ($k_{ISC}>0$, $k_P>0$),
`canonicalBridge` yields a `RatioShiftBridge L` satisfying every bridge field.
This proves that the bridge is nonempty on the non-degenerate subspace. -/
noncomputable def canonicalBridge (L : FluorPhos.LevelScheme)
    (hkISC : 0 < L.kISC) (hkP : 0 < L.kP) : RatioShiftBridge L where
  lam := bridgeLam L
  lam_eq := rfl
  lam_pos := by
    unfold bridgeLam
    have h1 : 0 < L.kISC / L.kF := div_pos hkISC L.kF_pos
    have h2 : 0 < L.kP / (L.kP + L.kNR) := div_pos hkP L.t1Total_pos
    have h3 : 0 < (L.kISC / L.kF) * (L.kP / (L.kP + L.kNR)) := mul_pos h1 h2
    linarith

/-! ### The left nuisance parameter: the S₁ internal-conversion rate -/

/-- 改变 S₁ 内转换速率而保持其余四个速率不变（中文）：在 `kIC' ≥ 0` 且新的
S₁ 总衰变率 $k_F+k_{ISC}+k_{IC}'$ 严格为正时，`withIC` 构造一个新的能级方案。
其余字段（包括 $k_F>0$ 与 T₁ 总衰变率正性）原样保留。

Change the S₁ internal-conversion rate while keeping the other four rates
fixed: when `kIC' ≥ 0` and the new S₁ total decay rate
$k_F+k_{ISC}+k_{IC}'$ is strictly positive, `withIC` builds a new level scheme.
The remaining fields (including $k_F>0$ and positivity of the T₁ total decay
rate) are preserved unchanged. -/
noncomputable def withIC (L : FluorPhos.LevelScheme) (kIC' : ℝ) (hkIC' : 0 ≤ kIC')
    (hS1 : 0 < L.kF + L.kISC + kIC') : FluorPhos.LevelScheme where
  kF := L.kF
  kISC := L.kISC
  kIC := kIC'
  kP := L.kP
  kNR := L.kNR
  kF_nonneg := L.kF_nonneg
  kISC_nonneg := L.kISC_nonneg
  kIC_nonneg := hkIC'
  kP_nonneg := L.kP_nonneg
  kNR_nonneg := L.kNR_nonneg
  kF_pos := L.kF_pos
  s1Total_pos := hS1
  t1Total_pos := L.t1Total_pos

/-! ### Concrete left level schemes used by the failure theorems and witnesses -/

/-- 方案 S1A：$k_F=1,k_{ISC}=1,k_{IC}=0,k_P=1,k_{NR}=0$，比值 $1$。
    Scheme S1A: $k_F=1,k_{ISC}=1,k_{IC}=0,k_P=1,k_{NR}=0$, ratio $1$. -/
noncomputable def schemeS1A : FluorPhos.LevelScheme where
  kF := 1
  kISC := 1
  kIC := 0
  kP := 1
  kNR := 0
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 方案 S1B：$k_F=1,k_{ISC}=1,k_{IC}=0,k_P=1,k_{NR}=1$，比值 $1/2$。
    它与 S1A 共享全部 S₁ 数据 $(k_F,k_{ISC},k_{IC})=(1,1,0)$。
    Scheme S1B: $k_F=1,k_{ISC}=1,k_{IC}=0,k_P=1,k_{NR}=1$, ratio $1/2$.
    It shares all S₁ data $(k_F,k_{ISC},k_{IC})=(1,1,0)$ with S1A. -/
noncomputable def schemeS1B : FluorPhos.LevelScheme where
  kF := 1
  kISC := 1
  kIC := 0
  kP := 1
  kNR := 1
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 方案 T1B：$k_F=2,k_{ISC}=1,k_{IC}=0,k_P=1,k_{NR}=1$，比值 $1/4$。
    它与 S1B 共享全部 T₁ 数据 $(k_P,k_{NR})=(1,1)$。
    Scheme T1B: $k_F=2,k_{ISC}=1,k_{IC}=0,k_P=1,k_{NR}=1$, ratio $1/4$.
    It shares all T₁ data $(k_P,k_{NR})=(1,1)$ with S1B. -/
noncomputable def schemeT1B : FluorPhos.LevelScheme where
  kF := 2
  kISC := 1
  kIC := 0
  kP := 1
  kNR := 1
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 方案 IC1：$k_F=1,k_{ISC}=1,k_{IC}=1,k_P=1,k_{NR}=1$，比值仍为 $1/2$，
    但两个产率与 S1B 不同。Scheme IC1: same ratio $1/2$ as S1B but different
    individual yields. -/
noncomputable def schemeIC1 : FluorPhos.LevelScheme where
  kF := 1
  kISC := 1
  kIC := 1
  kP := 1
  kNR := 1
  kF_nonneg := by norm_num
  kISC_nonneg := by norm_num
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by norm_num
  t1Total_pos := by norm_num

/-- 参数族 `schemeRange r`：$k_F=1,k_{ISC}=r,k_{IC}=0,k_P=1,k_{NR}=0$，比值 $r$
    （$r\ge 0$）。用于证明左端不变量可取任意非负实数。
    Family `schemeRange r`: $k_F=1,k_{ISC}=r,k_{IC}=0,k_P=1,k_{NR}=0$, ratio $r$
    ($r\ge 0$), used to show that the left invariant attains every nonnegative
    real value. -/
noncomputable def schemeRange (r : ℝ) (hr : 0 ≤ r) : FluorPhos.LevelScheme where
  kF := 1
  kISC := r
  kIC := 0
  kP := 1
  kNR := 0
  kF_nonneg := by norm_num
  kISC_nonneg := hr
  kIC_nonneg := by norm_num
  kP_nonneg := by norm_num
  kNR_nonneg := by norm_num
  kF_pos := by norm_num
  s1Total_pos := by linarith
  t1Total_pos := by norm_num

end ChemRelation
