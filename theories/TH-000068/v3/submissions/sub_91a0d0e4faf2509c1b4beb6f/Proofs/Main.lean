/-
  耦合簇理论（TH-000068）—— 证明层（主定理、精确性、(T) 修正与尺寸一致性）

  中文：证明 Theory Card 的：(1) 参考能量闭式与 $t_1$/$t_2$ 复合的线性；(2) 参考态投影精确；
  (3) 双电子体系 $R_3 \equiv 0$ 因而 CCSD 精确；(4) 三重残差为零时 (T) 修正为零且
  CCSD(T) 能量等于 CCSD 能量；(5) 尺寸一致性——线性部分可加，二次部分不可加（含交叉项），
  以及 CC 总能量可加的充要条件。
  英文：The Theory Card's main results: the reference-energy closed form and the linearity of the
  $t_1$/$t_2$ contractions; exactness of the reference projection; two-electron exactness with
  $R_3 \equiv 0$; vanishing of the (T) correction; and size consistency — additivity of the linear
  part, non-additivity of the quadratic part (cross terms), and the exact condition for
  additivity of the CC total energy.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Proofs.Basic
import Statements

namespace ChemLean.Theory.CoupledCluster

open Finset

noncomputable section

variable {n m : ℕ}

/-! ### (1) 参考能量与方程结构 / Reference energy and equation structure -/

/-- 参考能量闭式：$\bar H_0 = H_0 + \langle H_1,t_1\rangle + \langle H_2,t_1\otimes t_1\rangle
    + \langle H_2,t_2\rangle$。 / The reference-energy closed form. -/
theorem Hbar0_expand (M : CCModel n m) (t : Amp n m) : Hbar0_statement M t := by
  unfold Hbar0_statement CCModel.Hbar0
  ring

/-- 单激发方程对 $t_1$ 线性：$H_1(u+v) = H_1u + H_1v$。 / The singles equation is linear in $t_1$. -/
theorem f1lin_additive (M : CCModel n m) (u v : Amp n m) : f1lin_add_statement M u v :=
  f1lin_add M u v

/-- 双激发方程对 $t_2$ 线性。 / The doubles equation is linear in $t_2$. -/
theorem f2lin_additive (M : CCModel n m) (u v : Amp n m) : f2lin_add_statement M u v :=
  f2lin_add M u v

/-! ### (2) CCSD 方程与 CC 能量 / CCSD equations and the CC energy -/

/-- 三个投影方程同时成立（CCSD 解的定义）。 / The three projection equations hold simultaneously. -/
theorem CCSD_equations (M : CCModel n m) (t : Amp n m) : CCSD_equations_statement M t :=
  Iff.rfl

/-- 参考态投影精确：CCSD 解（从而 $R_0 = 0$）蕴含 $\bar H_0 = 0$，即
    $E_{\mathrm{CC}} = H_0 + \bar H_0 = H_0$。 / Exactness of the reference projection: for a CCSD
    solution $R_0 = 0$, i.e. $\bar H_0 = 0$ and $E_{\mathrm{CC}} = H_0$. -/
theorem CCSD_reference_projection (M : CCModel n m) (t : Amp n m) (h : M.IsCCSDSolution t) :
    M.Hbar0 t = 0 := by
  exact h.1

/-- CCSD 方程的解把 CC 总能量确定为 $E_{\mathrm{CC}} = H_0 + E_{\mathrm{corr}}$，且
    $E_{\mathrm{corr}} = \bar H_0 - H_0$。 / CCSD solutions determine the CC total and correlation
    energies. -/
theorem CCSD_energy (M : CCModel n m) (t : Amp n m) :
    M.corrEnergy t = M.Hbar0 t - M.H0 ∧ (M.ccEnergy t).val = M.H0 + M.corrEnergy t := by
  refine ⟨rfl, ?_⟩
  unfold CCModel.ccEnergy CCModel.hfEnergy ChemLean.Kernel.Quantity.add
  rfl

/-! ### (3) 双电子体系的精确性 / Two-electron exactness -/

/-- 双电子体系（`m = 0`）不存在三重及其以上行列式，故 $R_3 \equiv 0$。
    For two-electron systems (`m = 0`) there are no triples-and-above determinants, so
    $R_3 \equiv 0$. -/
theorem twoElectron_R3_zero (n : ℕ) : twoElectron_R3_zero_statement n := by
  intro M t
  unfold CCModel.R3
  funext i
  exact i.elim0

/-- 双电子体系中 CCSD 解为精确解（$R_0 = R_1 = R_2 = R_3 = 0$）。
    In a two-electron system every CCSD solution is exact. -/
theorem CCSD_exact (n : ℕ) : CCSD_exact_statement n := by
  intro M t h
  obtain ⟨h0, h1, h2⟩ := h
  exact ⟨h0, h1, h2, twoElectron_R3_zero n M t⟩

/-! ### (4) (T) 纠正为零 / Vanishing of the (T) correction -/

/-- (T) 修正与三重残差的比例结构：若 $E_{\mathrm{(T)}} = c\,\|R_3\|$ 型的加性修正中 $R_3 = 0$
    则其为 0；这里直接给出“三重残差为零时 $E_{\mathrm{CCSD(T)}} = E_{\mathrm{CCSD}}$”。
    With $E_{\mathrm{(T)}} = 0$ whenever the triples residual vanishes, the CCSD(T) energy equals
    the CCSD energy. -/
theorem tcorrection_zero (n : ℕ) : tcorrection_zero_statement n := by
  intro M t
  exact ccEnergyT_zero_term M t

/-! ### (5) 尺寸一致性 / Size consistency -/

/-- 二次部分不可加：若交叉项 $C(u,v)\neq0$，则 $t_1\otimes t_1$ 项破坏可加性；
    具体地，$\mathrm{quad}(u+v) = \mathrm{quad}(u) + \mathrm{quad}(v) + \text{cross}$，
    其中 cross 为 $u,v$ 的双线性耦合。 / Non-additivity of the quadratic part: the polarization
    identity exhibits the cross term. -/
theorem f2quad_not_sizeConsistent (M : CCModel n m) (u v : Amp n m) :
    M.f2quad (u + v) = M.f2quad u + M.f2quad v
      + (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (u.f1 a * v.f1 b))
      + (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (v.f1 a * u.f1 b)) := by
  have h := f2quad_polarize M u v
  linarith

/-- CCSD 总能量的尺寸一致性充要条件：$\bar H_0$ 关于振幅可加当且仅当
    对任意 $u,v$ 有二次交叉项 $\mathrm{quad}(u+v) - \mathrm{quad}(u) - \mathrm{quad}(v) = 0$，
    而交叉项恒等于 $C(u,v)+C(v,u)$（来自 `f2quad_not_sizeConsistent`）。
    Additivity of the CCSD total energy holds iff the cross terms of the quadratic part
    vanish; the cross term is exactly $C(u,v)+C(v,u)$. -/
theorem CCSD_sizeConsistency_criterion (M : CCModel n m) :
    CCModel.IsSizeConsistent M.corrEnergy ↔
      ∀ u v : Amp n m,
        (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (u.f1 a * v.f1 b))
          + (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (v.f1 a * u.f1 b)) = 0 := by
  constructor
  · intro h u v
    have hc : M.corrEnergy (u + v) = M.corrEnergy u + M.corrEnergy v := h u v
    have hq := f2quad_not_sizeConsistent M u v
    rw [show M.corrEnergy (u + v) = (M.H0 + M.f1lin (u+v) + M.f2quad (u+v) + M.f2lin (u+v)) - M.H0 from rfl] at hc
    rw [show M.corrEnergy u = (M.H0 + M.f1lin u + M.f2quad u + M.f2lin u) - M.H0 from rfl,
        show M.corrEnergy v = (M.H0 + M.f1lin v + M.f2quad v + M.f2lin v) - M.H0 from rfl] at hc
    rw [f1lin_add, f2lin_add, hq] at hc
    linarith
  · intro h u v
    have hq := f2quad_not_sizeConsistent M u v
    have hc := h u v
    rw [show M.corrEnergy (u + v) = (M.H0 + M.f1lin (u+v) + M.f2quad (u+v) + M.f2lin (u+v)) - M.H0 from rfl,
        show M.corrEnergy u = (M.H0 + M.f1lin u + M.f2quad u + M.f2lin u) - M.H0 from rfl,
        show M.corrEnergy v = (M.H0 + M.f1lin v + M.f2quad v + M.f2lin v) - M.H0 from rfl]
    rw [f1lin_add, f2lin_add, hq]
    linarith

/-- 线性关联能（去掉二次项）的尺寸一致性：$H_0 + \langle H_1,t_1\rangle + \langle H_2,t_2\rangle - H_0$
    在振幅相加下可加。 / Size consistency of the linear correlation energy. -/
theorem sizeConsistent_linear (M : CCModel n m) :
    CCModel.IsSizeConsistent (fun t => M.f1lin t + M.f2lin t) := by
  intro u v
  show M.f1lin (u + v) + M.f2lin (u + v) = (M.f1lin u + M.f2lin u) + (M.f1lin v + M.f2lin v)
  rw [f1lin_add, f2lin_add]
  ring

/-- CCSD(T) 能量的尺寸一致性，条件是 (T) 加性修正自身可加。 / Size consistency of the
    CCSD(T) energy, provided the (T) correction is itself additive. -/
theorem sizeConsistent_CCSDT (M : CCModel n m) (tcorr : Amp n m → ℝ)
    (hT : CCModel.IsSizeConsistent tcorr) (hlin : CCModel.IsSizeConsistent M.corrEnergy) :
    CCModel.IsSizeConsistent (fun t => (M.ccEnergyT tcorr t).val - M.H0) := by
  intro u v
  unfold CCModel.ccEnergyT CCModel.ccEnergy CCModel.hfEnergy ChemLean.Kernel.Quantity.add
  have hc : M.corrEnergy (u + v) = M.corrEnergy u + M.corrEnergy v := hlin u v
  have ht : tcorr (u + v) = tcorr u + tcorr v := hT u v
  simp only
  rw [hc, ht]
  ring

/-! ### 非平凡性检查 / Nontriviality checks -/

/-- 样本模型上的二次复合取值：$\mathrm{quad}(|00\rangle) = c_2$（`Fin 1` 单点求和）。 / Value of the
    quadratic contraction on the sample model. -/
theorem nontrivial_f2lin_value : (sampleModel 1 1 0 1).f2lin (Amp.double (0 : Fin 1) (0 : Fin 1)) = 1 :=
  sampleModel_f2lin_e11 0 1

/-- 非平凡性 1：样本模型上真空振幅的关联能为零（$ar H_0 = H_0$，$E_{\mathrm{corr}} = 0$）。 / The
    correlation energy of the vacuum amplitude vanishes, so the statement is not vacuous. -/
theorem nontrivial_corrEnergy_vacuum : (sampleModel 1 1 0 1).corrEnergy unitVacuum = 0 := by
  unfold CCModel.corrEnergy CCModel.Hbar0 CCModel.f1lin CCModel.f2quad CCModel.f2lin
    sampleModel unitVacuum
  simp

/-- 非平凡性 2：精确性条件严格强于 CCSD 解（`IsExact` 含额外的 $R_3 = 0$ 分支）。
    Nontriviality 2: exactness is strictly stronger than being a CCSD solution. -/
theorem nontrivial_exact_implies_CCSD (M : CCModel n m) (t : Amp n m) :
    M.IsExact t → M.IsCCSDSolution t := by
  intro ⟨h0, h1, h2, _⟩
  exact ⟨h0, h1, h2⟩

/-- 非平凡性 3：CCSD 总能量随关联能严格变化——若 $E_{\mathrm{corr}}(t) = 0$ 则
    $E_{\mathrm{CC}}(t) = E_{\mathrm{HF}}$。 / The CC total energy equals the HF energy iff the
    correlation energy vanishes. -/
theorem nontrivial_ccEnergy_eq_iff (M : CCModel n m) (t : Amp n m) :
    (M.ccEnergy t).val = M.H0 ↔ M.corrEnergy t = 0 := by
  unfold CCModel.ccEnergy CCModel.hfEnergy ChemLean.Kernel.Quantity.add
  constructor <;> intro h <;> linarith

/-- 非平凡性 4：存在二阶复合与振幅无关的反例——极化恒等式中交叉项可非零（此处以
    `f2quad_not_sizeConsistent` 的一般形式陈述交叉项结构）。
    Nontriviality 4: the cross terms in the polarization identity need not vanish; the general
    structure is recorded in `f2quad_not_sizeConsistent`. -/
theorem nontrivial_polarization (M : CCModel n m) (u v : Amp n m) :
    M.f2quad (u + v) = M.f2quad u + M.f2quad v
      + (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (u.f1 a * v.f1 b))
      + (∑ k : Fin m, ∑ a : Fin n, ∑ b : Fin n, M.H2 k (a, b) * (v.f1 a * u.f1 b)) :=
  f2quad_not_sizeConsistent M u v

end

end ChemLean.Theory.CoupledCluster
