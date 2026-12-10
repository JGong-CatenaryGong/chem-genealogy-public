/-
  Theory TH-000169 — Fermi–Dirac and Bose–Einstein Occupation Distributions
  Kernel bridge module.

  The shared kernel provides the finite canonical ensemble
  `ChemLean.Kernel.DiscreteEnsemble`.  For the fermionic case we instantiate it
  on two microstates (empty and occupied) with level spacing `ε - μ`.  The
  probability of the occupied state and the ensemble average of the occupation
  number both equal the Fermi–Dirac occupation `f_FD(ε)`.

  This is a genuine instantiation of the kernel interface, not a redefinition:
  `fermionEnsemble_prob_one` and `fermionEnsemble_avg_eq_fd` are proved from the
  kernel's `prob`, `partitionFunction`, and `ensembleAverage` definitions.

  There is no analogous finite kernel instantiation for the bosonic case: the
  Bose–Einstein grand-canonical sum runs over infinitely many occupation
  numbers, while `DiscreteEnsemble` is finite.  The closed-form bosonic results
  are therefore proved directly and this limitation is recorded in the report.

  理论卡 TH-000169 —— Fermi–Dirac 与 Bose–Einstein 占据分布，kernel 桥接模块。

  共享 kernel 提供有限正则系综 `ChemLean.Kernel.DiscreteEnsemble`。对费米子
  情形，我们在两个微观状态（空态与占据态）上实例化它，能级间隔为 `ε - μ`。
  占据态的概率以及占据数算符的系综平均都等于 Fermi–Dirac 占据 `f_FD(ε)`。

  这是对 kernel 接口的真实实例化而非重新定义：`fermionEnsemble_prob_one` 与
  `fermionEnsemble_avg_eq_fd` 均由 kernel 的 `prob`、`partitionFunction` 与
  `ensembleAverage` 定义证明。

  玻色情形没有类似的有限 kernel 实例化：Bose–Einstein 巨正则求和遍历无限多
  占据数，而 `DiscreteEnsemble` 是有限的。因此玻色闭式结果直接证明，该限制
  记录在 report 中。
-/
import Proofs.Core

namespace FDBE

/-- The probability of the occupied state in the two-state fermionic kernel
ensemble equals the Fermi–Dirac occupation.

二态费米子 kernel 系综中占据态的概率等于 Fermi–Dirac 占据。
-/
lemma fermionEnsemble_prob_one (β ε μ : ℝ) (hβ : 0 < β) :
    (fermionEnsemble β ε μ hβ).prob 1 = fFD β ε μ := by
  have hbw0 : (fermionEnsemble β ε μ hβ).boltzmannWeight 0 = 1 := by
    simp [ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight, fermionEnsemble]
  have hbw1 : (fermionEnsemble β ε μ hβ).boltzmannWeight 1 = mbX (β * (ε - μ)) := by
    simp [ChemLean.Kernel.DiscreteEnsemble.boltzmannWeight, fermionEnsemble, mbX]
  have hZ : (fermionEnsemble β ε μ hβ).partitionFunction = 1 + mbX (β * (ε - μ)) := by
    simp [ChemLean.Kernel.DiscreteEnsemble.partitionFunction, Fin.sum_univ_two, hbw0, hbw1]
  have hprob : (fermionEnsemble β ε μ hβ).prob 1 =
      mbX (β * (ε - μ)) / (1 + mbX (β * (ε - μ))) := by
    simp [ChemLean.Kernel.DiscreteEnsemble.prob, hZ, hbw1]
  rw [hprob, fFD, fdX_eq_mbX_div]

/-- The kernel ensemble average of the occupation number equals the
Fermi–Dirac occupation.

kernel 系综的占据数平均值等于 Fermi–Dirac 占据。
-/
lemma fermionEnsemble_avg_eq_fd (β ε μ : ℝ) (hβ : 0 < β) :
    (fermionEnsemble β ε μ hβ).ensembleAverage (fun i : Fin 2 => (i : ℝ)) =
      fFD β ε μ := by
  have h : (fermionEnsemble β ε μ hβ).ensembleAverage (fun i : Fin 2 => (i : ℝ)) =
      (fermionEnsemble β ε μ hβ).prob 1 := by
    simp [ChemLean.Kernel.DiscreteEnsemble.ensembleAverage, Fin.sum_univ_two]
  rw [h, fermionEnsemble_prob_one]

end FDBE
