/-
  Theory TH-000057 — KOOP（Koopmans 定理 / Koopmans' Theorem）
  Proofs/Checks.lean — 非平凡性检查与假设必要性 / nontriviality and hypothesis-necessity checks

  【中文】本模块给出具体数值见证，说明 Koopmans 恒等式不是定义展开，并说明
  `g_self`（自相互作用抵消）与 `g_symm`（积分对称性）两条前提不可去掉：
  * `demo_ionization`：双自旋轨道模型 $h=(1,2)$、$g_{01}=g_{10}=3$、$n=(1,1)$ 的
    HF 能量为 $6$；从轨道 $1$ 移去一个电子后能量为 $1$，差为 $-5$，而
    $-\varepsilon_1=-5$；
  * `demo_energy_values`：显式给出上述两个能量值 $6$ 与 $1$，表明恒等式两端都不是零；
  * `demo_affinity` 与 `demo_affinity_value`：在 $n=(1,0)$ 的虚轨道 $1$ 上增加电子，
    能量差为 $+5=\varepsilon_1$，故冻结电子亲和势为 $-5=-\varepsilon_1$；
  * `selfInteraction_breaks_koopmans`：单轨道 $h=1$、$g_{11}=5$（非零自相互作用）时
    冻结能量差为 $-3.5$，而 $-\varepsilon_1=-6$，恒等式失败；
  * `asymmetric_g_breaks_koopmans`：双轨道 $g_{01}=1$、$g_{10}=2$（不对称）时冻结能量差为
    $-1.5$，而 $-\varepsilon_1=-2$，恒等式失败。

  【English】This module gives concrete numerical witnesses showing that the Koopmans identity
  is not a definitional unfolding, and that the premises `g_self` (self-interaction
  cancellation) and `g_symm` (integral symmetry) cannot be dropped:
  * `demo_ionization`: for the two-spin-orbital model $h=(1,2)$, $g_{01}=g_{10}=3$,
    $n=(1,1)$ the HF energy is $6$; after removing one electron from orbital $1$ the energy
    is $1$, so the difference is $-5$, while $-\varepsilon_1=-5$;
  * `demo_energy_values`: explicitly records the two energy values $6$ and $1$, showing that
    neither side of the identity is trivially zero;
  * `demo_affinity` and `demo_affinity_value`: adding an electron to the virtual orbital $1$
    of $n=(1,0)$ changes the energy by $+5=\varepsilon_1$, so the frozen electron affinity is
    $-5=-\varepsilon_1$;
  * `selfInteraction_breaks_koopmans`: for one orbital with $h=1$ and $g_{11}=5$ (nonzero
    self-interaction) the frozen energy difference is $-3.5$, while $-\varepsilon_1=-6$; the
    identity fails;
  * `asymmetric_g_breaks_koopmans`: for two orbitals with $g_{01}=1$ and $g_{10}=2$
    (asymmetric) the frozen energy difference is $-1.5$, while $-\varepsilon_1=-2$; the
    identity fails.
-/
import Definitions
import Proofs.Core
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace Koopmans

/-! ### 具体双轨道模型 / concrete two-orbital model -/

/-- 【中文】核心哈密顿量对角元 $h=(1,2)$。 [English] Core-Hamiltonian diagonal $h=(1,2)$. -/
def demoH : Fin 2 → ℝ := fun i => if i = 0 then 1 else 2

/-- 【中文】库仑减交换积分 $g_{ij}=0$（$i=j$）、$g_{ij}=3$（$i\ne j$）。
    [English] Coulomb-minus-exchange integrals $g_{ij}=0$ for $i=j$ and $g_{ij}=3$ for
    $i\ne j$. -/
def demoG : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 0 else 3

/-- 【中文】满足 `g_symm` 与 `g_self` 的具体积分模型。
    [English] Concrete integral model satisfying `g_symm` and `g_self`. -/
def demoW : OrbitalIntegrals (Fin 2) where
  h := demoH
  g := demoG
  g_symm := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [demoG]
  g_self := by
    intro i
    fin_cases i <;> norm_num [demoG]

/-- 【中文】双占据占据向量 $n=(1,1)$。 [English] Doubly occupied occupation vector $n=(1,1)$. -/
def demoN : Fin 2 → ℝ := fun _ => 1

/-- 【中文】`demoN` 是合法的闭壳层占据向量。 [English] `demoN` is a valid closed-shell
occupation vector. -/
theorem demoN_isOccupation : IsOccupation demoN := fun _ => Or.inr rfl

/-- 【中文】`demoN` 在任一自旋轨道上都是占据的。
    [English] `demoN` is occupied on every spin-orbital. -/
theorem demoN_isOccupied (k : Fin 2) : IsOccupied demoN k := rfl

/-- 【中文】主恒等式的具体数值见证：$n=(1,1)$、$h=(1,2)$、$g_{01}=g_{10}=3$ 时，
从轨道 $1$ 移去一个电子的冻结能量差为 $-5$，恰好等于 $-\varepsilon_1$。
    [English] Concrete numerical witness for the primary identity: for $n=(1,1)$,
    $h=(1,2)$, $g_{01}=g_{10}=3$, the frozen energy difference for removing one electron from
    orbital $1$ is $-5$, exactly $-\varepsilon_1$. -/
theorem demo_ionization :
    hfEnergy demoW (removeOccupation demoN 1) - hfEnergy demoW demoN = -5 := by
  norm_num [hfEnergy, removeOccupation, occupationChange, demoW, demoH, demoG, demoN,
    Fin.sum_univ_two]

/-- 【中文】同一模型中两个能量值分别为 $6$（中性）与 $1$（冻结离子），说明恒等式两端
都不是零，`demo_ionization` 不是平凡等式。
    [English] In the same model the two energies are $6$ (neutral) and $1$ (frozen ion),
    showing that neither side of the identity is zero and `demo_ionization` is not a trivial
    equality. -/
theorem demo_energy_values :
    hfEnergy demoW demoN = 6 ∧ hfEnergy demoW (removeOccupation demoN 1) = 1 := by
  constructor
  · norm_num [hfEnergy, demoW, demoH, demoG, demoN, Fin.sum_univ_two]
  · norm_num [hfEnergy, removeOccupation, occupationChange, demoW, demoH, demoG, demoN,
      Fin.sum_univ_two]

/-! ### 虚轨道上的电子亲和势 / electron affinity on a virtual orbital -/

/-- 【中文】单占据占据向量 $n=(1,0)$：轨道 $0$ 占据，轨道 $1$ 为空。
    [English] Singly occupied occupation vector $n=(1,0)$: orbital $0$ is occupied and
    orbital $1$ is virtual. -/
def demoOcc : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0

/-- 【中文】`demoOcc` 是合法的闭壳层占据向量。 [English] `demoOcc` is a valid closed-shell
occupation vector. -/
theorem demoOcc_isOccupation : IsOccupation demoOcc := by
  intro i
  fin_cases i
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- 【中文】轨道 `1` 在 `demoOcc` 中是虚轨道。 [English] Orbital `1` is virtual in `demoOcc`. -/
theorem demoOcc_isVirtual : IsVirtual demoOcc 1 := by
  norm_num [IsVirtual, demoOcc]

/-- 【中文】向虚轨道 $1$ 增加一个电子，冻结能量差为 $+5=\varepsilon_1$。
    [English] Adding one electron to the virtual orbital $1$ gives the frozen energy
    difference $+5=\varepsilon_1$. -/
theorem demo_affinity :
    hfEnergy demoW (addOccupation demoOcc 1) - hfEnergy demoW demoOcc = 5 := by
  norm_num [hfEnergy, addOccupation, occupationChange, demoW, demoH, demoG, demoOcc,
    Fin.sum_univ_two]

/-- 【中文】冻结电子亲和势 $E_{HF}-E^{-}_{frozen}=-5=-\varepsilon_1$ 的具体数值见证。
    [English] Concrete numerical witness for the frozen electron affinity
    $E_{HF}-E^{-}_{frozen}=-5=-\varepsilon_1$. -/
theorem demo_affinity_value :
    electronAffinityFrozen demoW demoOcc 1 = -5 := by
  norm_num [electronAffinityFrozen, hfEnergy, addOccupation, occupationChange, demoW, demoH,
    demoG, demoOcc, Fin.sum_univ_two]

/-! ### 假设必要性：自相互作用与对称性 / hypothesis necessity: self-interaction and symmetry -/

/-- 【中文】不含 `g_self`、`g_symm` 约束的“原始” HF 能量二次型，用于构造反例。
    [English] A "raw" HF energy quadratic form without the `g_self` and `g_symm`
    constraints, used to build counterexamples. -/
noncomputable def rawHFEnergy {κ : Type*} [Fintype κ]
    (h : κ → ℝ) (g : κ → κ → ℝ) (n : κ → ℝ) : ℝ :=
  (∑ i, n i * h i) + (1 / 2 : ℝ) * ∑ i, ∑ j, n i * n j * g i j

/-- 【中文】不含 `g_self`、`g_symm` 约束的“原始”轨道能量。
    [English] The "raw" orbital energy without the `g_self` and `g_symm` constraints. -/
def rawOrbitalEnergy {κ : Type*} [Fintype κ]
    (h : κ → ℝ) (g : κ → κ → ℝ) (n : κ → ℝ) (k : κ) : ℝ :=
  h k + ∑ j, n j * g k j

/-- 【中文】自相互作用抵消 $g_{kk}=0$ 不可去掉：单轨道模型 $h=1$、$g_{11}=5$ 时，移去
电子的冻结能量差为 $-3.5$，而 $-\varepsilon_1=-6$，Koopmans 恒等式失败。
    [English] Self-interaction cancellation $g_{kk}=0$ cannot be dropped: for the one-orbital
    model $h=1$, $g_{11}=5$, removing the electron gives the frozen energy difference $-3.5$,
    while $-\varepsilon_1=-6$; the Koopmans identity fails. -/
theorem selfInteraction_breaks_koopmans :
    rawHFEnergy (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => 5)
        (removeOccupation (fun _ : Fin 1 => (1 : ℝ)) 0)
      - rawHFEnergy (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => 5)
          (fun _ : Fin 1 => (1 : ℝ))
      ≠ - rawOrbitalEnergy (fun _ : Fin 1 => (1 : ℝ)) (fun _ _ => 5)
          (fun _ : Fin 1 => (1 : ℝ)) 0 := by
  norm_num [rawHFEnergy, rawOrbitalEnergy, removeOccupation, occupationChange,
    Fin.sum_univ_one]

/-- 【中文】交换对称性 $g_{ij}=g_{ji}$ 不可去掉：双轨道模型 $h=(0,0)$、
$g_{01}=1$、$g_{10}=2$、$n=(1,1)$ 时，移去轨道 $1$ 电子的冻结能量差为 $-1.5$，
而 $-\varepsilon_1=-2$，Koopmans 恒等式失败。
    [English] Exchange symmetry $g_{ij}=g_{ji}$ cannot be dropped: for the two-orbital model
    $h=(0,0)$, $g_{01}=1$, $g_{10}=2$, $n=(1,1)$, removing the electron from orbital $1$ gives
    the frozen energy difference $-1.5$, while $-\varepsilon_1=-2$; the Koopmans identity
    fails. -/
theorem asymmetric_g_breaks_koopmans :
    rawHFEnergy (fun _ : Fin 2 => (0 : ℝ))
        (fun i j => if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then 2 else 0))
        (removeOccupation (fun _ : Fin 2 => (1 : ℝ)) 1)
      - rawHFEnergy (fun _ : Fin 2 => (0 : ℝ))
          (fun i j => if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then 2 else 0))
          (fun _ : Fin 2 => (1 : ℝ))
      ≠ - rawOrbitalEnergy (fun _ : Fin 2 => (0 : ℝ))
          (fun i j => if i = 0 then (if j = 1 then 1 else 0) else (if j = 0 then 2 else 0))
          (fun _ : Fin 2 => (1 : ℝ)) 1 := by
  norm_num [rawHFEnergy, rawOrbitalEnergy, removeOccupation, occupationChange,
    Fin.sum_univ_two]

end Koopmans
