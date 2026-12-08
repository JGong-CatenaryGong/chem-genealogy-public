/-
  ChemRelation — Proofs.lean
  关系任务的证明层 / proof layer of the relation task

  【中文】本模块证明三组事实：
  1. **切片表示定理**：两侧的能量律在单一坐标上确实由 `SliceData.valueAt` 精确表示
     （`leftSlice_valueAt`、`rightSlice_valueAt`）。这不是近似：左侧用
     `hfEnergy_occupationChange`，右侧用 `potential_add` 与
     `directionalCurvature_modeDisplacement`。
  2. **阶数互补**：左侧切片的曲率恒为零（`leftSlice_curvature_eq_zero`，来自
     `OrbitalIntegrals.g_self`），右侧切片的斜率恒为零（`rightSlice_slope_eq_zero`，
     来自驻点条件）。因此左侧切片永不落在右侧分类机器的适用范围内
     （`leftSlice_never_classifiable`），而右侧切片恰在曲率非零时可分类
     （`rightSlice_classifiable_iff`）。
  3. **搬运阻断**：不存在把 Koopmans 电离方向识别为某个简正模的桥——任何这样的认同
     都会把左侧的零曲率强加给右侧，与正定 Hessian 或过渡态谱矛盾
     （`no_transport_of_positiveDefinite`、`no_transport_of_transitionState`）。

  【English】This module proves three groups of facts:
  1. **Slice representation**: on a single coordinate the two energy laws are represented
     *exactly* by `SliceData.valueAt` (`leftSlice_valueAt`, `rightSlice_valueAt`), using
     `hfEnergy_occupationChange` on the left and `potential_add` together with
     `directionalCurvature_modeDisplacement` on the right.
  2. **Order complementarity**: the left slice has identically zero curvature
     (`leftSlice_curvature_eq_zero`, from `OrbitalIntegrals.g_self`) and the right slice has
     identically zero slope (`rightSlice_slope_eq_zero`, from stationarity). Hence no left
     slice ever lies in the range of the right classification machinery
     (`leftSlice_never_classifiable`), while a right slice is classifiable exactly when its
     curvature is nonzero (`rightSlice_classifiable_iff`).
  3. **Transport blockage**: no bridge identifies a Koopmans ionization direction with a
     normal mode — any such identification would impose the left's zero curvature on the
     right side, contradicting a positive definite Hessian or a transition-state spectrum
     (`no_transport_of_positiveDefinite`, `no_transport_of_transitionState`).
-/
import Definitions
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace ChemRelation

/-! ## 1. 切片表示定理 / slice representation theorems -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 【中文】**左侧切片表示定理**：把轨道 `k` 的占据数改变 `c`，冻结轨道 HF 能量的
变化恰由左侧切片在步长 `c` 处的取值给出：
$$E_{HF}(n + c\,\delta_k) = f^{\mathrm{L}}_{n,k}(c).$$
也就是说 Koopmans 定理的一阶内容（$f$ 的斜率 $=\varepsilon_k$）与「二阶系数为零」
（$g_{kk}=0$）一起，把左侧能量律完整地写成仿射–二次切片。

[English] **Left slice representation theorem**: changing the occupation of orbital `k`
by `c` gives an HF energy change represented exactly by the left slice at step `c`:
$$E_{HF}(n + c\,\delta_k) = f^{\mathrm{L}}_{n,k}(c).$$
That is, the first-order content of Koopmans' theorem (the slope $=\varepsilon_k$) together
with "the second-order coefficient vanishes" ($g_{kk}=0$) writes the left energy law
completely as an affine–quadratic slice. -/
theorem leftSlice_valueAt (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) (c : ℝ) :
    Koopmans.hfEnergy W (Koopmans.occupationChange n k c) = (leftSlice W n k).valueAt c := by
  have h := Koopmans.hfEnergy_occupationChange W n k c
  have hlevel : (leftSlice W n k).level = Koopmans.hfEnergy W n := rfl
  have hslope : (leftSlice W n k).slope = Koopmans.orbitalEnergy W n k := rfl
  have hflat : (leftSlice W n k).curvature = 0 := rfl
  simp only [SliceData.valueAt, hlevel, hslope, hflat]
  linarith

/-- 【中文】**右侧切片表示定理**：沿简正模 `i` 位移 `t`，二次势能面的取值恰由右侧
切片在步长 `t` 处的取值给出：
$$U(q_0 + t\,e_i) = f^{\mathrm{R}}_{M,i}(t).$$
其中一阶系数为零正是驻点条件，二阶系数正是 Hessian 本征值 $\lambda_i$。

[English] **Right slice representation theorem**: displacing by `t` along normal mode
`i` gives a quadratic-surface value represented exactly by the right slice at step `t`:
$$U(q_0 + t\,e_i) = f^{\mathrm{R}}_{M,i}(t).$$
The vanishing first-order coefficient is exactly stationarity, and the second-order
coefficient is exactly the Hessian eigenvalue $\lambda_i$. -/
theorem rightSlice_valueAt {m : ℕ} (M : PESStat.StationaryModel m) (i : Fin m) (t : ℝ) :
    M.potential (M.geometry + PESStat.StationaryModel.modeDisplacement i t) =
      (rightSlice M i).valueAt t := by
  rw [PESStat.StationaryModel.potential_add,
    PESStat.StationaryModel.directionalCurvature_modeDisplacement]
  have hlevel : (rightSlice M i).level = M.level := rfl
  have hslope : (rightSlice M i).slope = 0 := rfl
  have hcurv : (rightSlice M i).curvature = M.curvature i := rfl
  simp only [SliceData.valueAt, hlevel, hslope, hcurv]
  ring

/-! ## 2. 阶数互补 / order complementarity -/

/-- 【中文】左侧切片的曲率恒为零：这是 `OrbitalIntegrals.g_self`（$J_{kk}=K_{kk}$，
自相互作用抵消）在切片语言中的读法。它正是 Koopmans 恒等式在冻结轨道模型内**精确**
成立的原因——沿占据数方向没有二次项。

[English] The left slice has identically zero curvature: this is the slice-language
reading of `OrbitalIntegrals.g_self` ($J_{kk}=K_{kk}$, self-interaction cancellation). It
is exactly why the Koopmans identity is *exact* inside the frozen-orbital model — there is
no quadratic term along the occupation direction. -/
theorem leftSlice_curvature_eq_zero (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) :
    (leftSlice W n k).curvature = 0 := rfl

/-- 【中文】右侧切片的斜率恒为零：这是驻点条件 $\nabla U(q_0)=0$ 在切片语言中的读法。

[English] The right slice has identically zero slope: this is the slice-language reading of
the stationarity condition $\nabla U(q_0)=0$. -/
theorem rightSlice_slope_eq_zero {m : ℕ} (M : PESStat.StationaryModel m) (i : Fin m) :
    (rightSlice M i).slope = 0 := rfl

/-- 【中文】Koopmans 电离能恰是左侧切片斜率的负值：
$$E^{+}_{frozen} - E_{HF} = -\varepsilon_k = -f^{\mathrm{L}}.$$
因此左侧卡片的核心量是一阶量（斜率），而右侧卡片的核心量（Hessian 本征值、虚频率、
极小点/鞍点判据）是二阶量（曲率）。

[English] The Koopmans ionization energy is exactly minus the left slice's slope:
$$E^{+}_{frozen} - E_{HF} = -\varepsilon_k = -f^{\mathrm{L}}.$$
Hence the left card's central quantity is a first-order quantity (a slope), while the right
card's central quantities (Hessian eigenvalues, imaginary frequencies, the
minimum/saddle criteria) are second-order quantities (curvatures). -/
theorem ionizationFrozen_eq_neg_slope (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) :
    Koopmans.ionizationEnergyFrozen W n k = - (leftSlice W n k).slope := by
  have h := Koopmans.hfEnergy_removeOccupation W n k
  have hslope : (leftSlice W n k).slope = Koopmans.orbitalEnergy W n k := rfl
  unfold Koopmans.ionizationEnergyFrozen
  rw [h, hslope]

/-- 【中文】左侧切片永不落在右侧分类机器的适用范围内：它的曲率为零，因此无论
轨道能量取何值，「驻点且非平坦」这一条件都不成立。

[English] No left slice ever lies in the range of the right classification machinery: its
curvature is zero, so the condition "stationary and non-flat" fails whatever the orbital
energy is. -/
theorem leftSlice_never_classifiable (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) :
    ¬ (leftSlice W n k).IsClassifiable := by
  intro h
  exact h.2 rfl

/-- 【中文】右侧切片可分类当且仅当其曲率非零（即 `IsNonsingular` 在该模上成立）。

[English] A right slice is classifiable exactly when its curvature is nonzero (i.e.
`IsNonsingular` holds at that mode). -/
theorem rightSlice_classifiable_iff {m : ℕ} (M : PESStat.StationaryModel m) (i : Fin m) :
    (rightSlice M i).IsClassifiable ↔ M.curvature i ≠ 0 := by
  constructor
  · intro h hc
    exact h.2 hc
  · intro hc
    exact ⟨rfl, hc⟩

/-- 【中文】左侧切片既不像极小点，也不像鞍点的不稳定模：曲率为零使两个类别同时落空。

[English] A left slice is neither minimum-like nor saddle-like: zero curvature defeats both
classes at once. -/
theorem leftSlice_not_minimumLike_or_saddleLike (W : Koopmans.OrbitalIntegrals ι)
    (n : ι → ℝ) (k : ι) :
    ¬ (leftSlice W n k).IsMinimumLike ∧ ¬ (leftSlice W n k).IsSaddleLike := by
  constructor
  · intro h
    have hpos : (0 : ℝ) < (leftSlice W n k).curvature := h.2
    rw [leftSlice_curvature_eq_zero] at hpos
    exact lt_irrefl 0 hpos
  · intro h
    have hneg : (leftSlice W n k).curvature < 0 := h.2
    rw [leftSlice_curvature_eq_zero] at hneg
    exact lt_irrefl 0 hneg

/-- 【中文】正定 Hessian 的每个模都给出「极小点状」切片（右侧卡片第 1 条在切片语言中
的读法）。

[English] Every mode of a positive definite Hessian gives a minimum-like slice (the
slice-language reading of the right card's clause 1). -/
theorem rightSlice_minimumLike_of_positiveDefinite {m : ℕ} (M : PESStat.StationaryModel m)
    (hpd : M.IsPositiveDefinite) (i : Fin m) : (rightSlice M i).IsMinimumLike :=
  ⟨rfl, hpd i⟩

/-- 【中文】过渡态谱至少给出一个「鞍点状」切片（唯一负模；右侧卡片第 2、3 条在切片语言
中的读法）。

[English] A transition-state spectrum yields at least one saddle-like slice (the unique
negative mode; the slice-language reading of the right card's clauses 2 and 3). -/
theorem rightSlice_saddleLike_of_transitionState {m : ℕ} (M : PESStat.StationaryModel m)
    (hts : M.HasTransitionStateSpectrum) :
    ∃ i₀ : Fin m, (rightSlice M i₀).IsSaddleLike := by
  obtain ⟨i₀, hneg, _⟩ :=
    PESStat.StationaryModel.exists_unique_negativeMode M hts.1 hts.2
  exact ⟨i₀, rfl, hneg⟩

/-! ## 3. 搬运阻断 / transport blockage -/

/-- 【中文】任何把左侧切片与右侧切片认同起来的等式都会把左侧的零曲率搬到右侧。

[English] Any identification of a left slice with a right slice transports the left's zero
curvature to the right side. -/
theorem curvature_eq_zero_of_slice_eq {m : ℕ} (M : PESStat.StationaryModel m) (i : Fin m)
    (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι)
    (h : leftSlice W n k = rightSlice M i) : M.curvature i = 0 := by
  have hc : (leftSlice W n k).curvature = (rightSlice M i).curvature := by rw [h]
  rw [leftSlice_curvature_eq_zero] at hc
  exact hc.symm

/-- 【中文】**搬运阻断定理（正定分支）**：不存在把 Koopmans 电离方向认同为某个正定
Hessian 模型的简正模的桥。左侧的零曲率与「所有本征值严格为正」直接矛盾。

[English] **Transport blockage (positive definite branch)**: no bridge identifies a
Koopmans ionization direction with a normal mode of a positive definite Hessian model. The
left's zero curvature contradicts "all eigenvalues strictly positive". -/
theorem no_transport_of_positiveDefinite {m : ℕ} (M : PESStat.StationaryModel m)
    (hpd : M.IsPositiveDefinite) (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι)
    (i : Fin m) : leftSlice W n k ≠ rightSlice M i := by
  intro h
  have h0 : M.curvature i = 0 := curvature_eq_zero_of_slice_eq M i W n k h
  have hpos : 0 < M.curvature i := hpd i
  linarith

/-- 【中文】**搬运阻断定理（过渡态分支）**：不存在把 Koopmans 电离方向认同为过渡态谱
模型某个简正模的桥。左侧的零曲率与 `IsNonsingular`（无零本征值）直接矛盾。

[English] **Transport blockage (transition-state branch)**: no bridge identifies a
Koopmans ionization direction with a normal mode of a transition-state-spectrum model. The
left's zero curvature contradicts `IsNonsingular` (no zero eigenvalue). -/
theorem no_transport_of_transitionState {m : ℕ} (M : PESStat.StationaryModel m)
    (hts : M.HasTransitionStateSpectrum) (W : Koopmans.OrbitalIntegrals ι) (n : ι → ℝ) (k : ι)
    (i : Fin m) : leftSlice W n k ≠ rightSlice M i := by
  intro h
  have h0 : M.curvature i = 0 := curvature_eq_zero_of_slice_eq M i W n k h
  exact (hts.1 i) h0

/-! ## 4. 非空具体见证 / non-empty concrete witnesses -/

/-- 【中文】左侧数值见证：左侧工件的双轨道模型（$h=(1,2)$、$g_{01}=g_{10}=3$、
$n=(1,1)$）给出 $E_{HF}=6$、$\varepsilon_1=5$，故左侧切片为
$f^{\mathrm{L}}(t) = 6 + 5t$：斜率非零、曲率为零——它是一个纯一阶对象。

[English] Left numerical witness: the left artifact's two-orbital model ($h=(1,2)$,
$g_{01}=g_{10}=3$, $n=(1,1)$) gives $E_{HF}=6$ and $\varepsilon_1=5$, so the left slice is
$f^{\mathrm{L}}(t) = 6 + 5t$: nonzero slope, zero curvature — a purely first-order object. -/
theorem leftWitness :
    (leftSlice Koopmans.demoW Koopmans.demoN 1).level = 6 ∧
      (leftSlice Koopmans.demoW Koopmans.demoN 1).slope = 5 ∧
      (leftSlice Koopmans.demoW Koopmans.demoN 1).curvature = 0 ∧
      (leftSlice Koopmans.demoW Koopmans.demoN 1).valueAt 1 = 11 ∧
      ¬ (leftSlice Koopmans.demoW Koopmans.demoN 1).IsClassifiable := by
  have hE : Koopmans.hfEnergy Koopmans.demoW Koopmans.demoN = 6 :=
    Koopmans.demo_energy_values.1
  have hval : Koopmans.orbitalEnergy Koopmans.demoW Koopmans.demoN 1 = 5 := by
    norm_num [Koopmans.orbitalEnergy, Koopmans.demoW, Koopmans.demoH, Koopmans.demoG,
      Koopmans.demoN, Fin.sum_univ_two]
  refine ⟨hE, hval, rfl, ?_, leftSlice_never_classifiable _ _ _⟩
  simp only [SliceData.valueAt, leftSlice, hE, hval]
  norm_num

/-- 【中文】右侧数值见证：右侧工件的极小点模型（曲率 `(1,2)`）与鞍点模型（曲率
`(1,-1)`）分别给出「极小点状」与「鞍点状」切片——斜率恒为零、曲率非零，是纯二阶对象。

[English] Right numerical witnesses: the right artifact's minimum model (curvatures
`(1,2)`) and saddle model (curvatures `(1,-1)`) give minimum-like and saddle-like slices
respectively — slope identically zero, curvature nonzero, purely second-order objects. -/
theorem rightWitness :
    (rightSlice PESStat.StationaryModel.minimumExample 0).IsMinimumLike ∧
      (rightSlice PESStat.StationaryModel.minimumExample 0).curvature = 1 ∧
      (rightSlice PESStat.StationaryModel.saddleExample 1).IsSaddleLike ∧
      (rightSlice PESStat.StationaryModel.saddleExample 1).curvature = -1 := by
  have hminCurv : (rightSlice PESStat.StationaryModel.minimumExample 0).curvature = 1 := by
    norm_num [rightSlice, PESStat.StationaryModel.minimumExample]
  have hsadCurv : (rightSlice PESStat.StationaryModel.saddleExample 1).curvature = -1 := by
    norm_num [rightSlice, PESStat.StationaryModel.saddleExample]
  refine ⟨⟨rfl, ?_⟩, hminCurv, ⟨rfl, ?_⟩, hsadCurv⟩
  · rw [hminCurv]; norm_num
  · rw [hsadCurv]; norm_num

/-- 【中文】阻断见证：把上面两个非空见证代入 `no_transport`，可知极小点模型与鞍点模型
的模都不是 Koopmans 电离方向。

[English] Blockage witness: instantiating `no_transport` with the two non-empty witnesses
above shows that no mode of the minimum model or of the saddle model is a Koopmans
ionization direction. -/
theorem leftWitness_not_rightWitness :
    leftSlice Koopmans.demoW Koopmans.demoN 1 ≠
        rightSlice PESStat.StationaryModel.minimumExample 0 ∧
      leftSlice Koopmans.demoW Koopmans.demoN 1 ≠
        rightSlice PESStat.StationaryModel.saddleExample 1 :=
  ⟨no_transport_of_positiveDefinite _ PESStat.StationaryModel.minimumExample_positiveDefinite
      _ _ _ _,
    no_transport_of_transitionState _ PESStat.StationaryModel.saddleExample_transitionStateSpectrum
      _ _ _ _⟩

end ChemRelation
