/-
  Theory TH-000057 — KOOP（Koopmans 定理 / Koopmans' Theorem）
  Proofs/Core.lean — 冻结轨道能量差的核心代数 /
  core algebra of the frozen-orbital energy difference

  【中文】本模块证明 Koopmans 定理的代数核心：对任意占据数向量 $n$、任意轨道 $k$ 与
  任意占据改变量 $c$，
  $$E_{HF}(n + c\,\delta_k) - E_{HF}(n) = c\,\varepsilon_k(n).$$
  其中 $E_{HF}$ 是二次型
  $$E_{HF}(n) = \sum_i n_i h_i + \frac{1}{2}\sum_{i,j} n_i n_j g_{ij},$$
  $\varepsilon_k(n) = h_k + \sum_j n_j g_{kj}$。证明只用两条积分性质：对称性
  $g_{ij}=g_{ji}$ 与自相互作用抵消 $g_{kk}=0$。取 $c=-1$ 得到电离恒等式
  $E^{+}_{frozen}-E_{HF}=-\varepsilon_k$，取 $c=+1$ 得到电子附着恒等式
  $E^{-}_{frozen}-E_{HF}=+\varepsilon_k$。

  【English】This module proves the algebraic core of Koopmans' theorem: for any occupation
  vector $n$, any orbital $k$, and any occupation change $c$,
  $$E_{HF}(n + c\,\delta_k) - E_{HF}(n) = c\,\varepsilon_k(n),$$
  where $E_{HF}$ is the quadratic form
  $$E_{HF}(n) = \sum_i n_i h_i + \frac{1}{2}\sum_{i,j} n_i n_j g_{ij},$$
  and $\varepsilon_k(n) = h_k + \sum_j n_j g_{kj}$. The proof uses only the two integral
  properties: symmetry $g_{ij}=g_{ji}$ and self-interaction cancellation $g_{kk}=0$.
  Taking $c=-1$ gives the ionization identity $E^{+}_{frozen}-E_{HF}=-\varepsilon_k$;
  taking $c=+1$ gives the electron-attachment identity $E^{-}_{frozen}-E_{HF}=+\varepsilon_k$.
-/
import Definitions
import Mathlib.Tactic.Ring

open scoped BigOperators
open Finset

namespace Koopmans

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- 【中文】单个 delta 与函数的内积：$\sum_i \delta_{ik} f_i = f_k$。

[English] Inner product of a single delta with a function: $\sum_i \delta_{ik} f_i = f_k$. -/
theorem sum_delta_mul (f : ι → ℝ) (k : ι) :
    (∑ i, (if i = k then (1 : ℝ) else 0) * f i) = f k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- 【中文】左 delta 的二次型求和：$\sum_{i,j}\delta_{ik} n_j g_{ij} = \sum_j n_j g_{kj}$。

[English] Quadratic sum with a left delta:
$\sum_{i,j}\delta_{ik} n_j g_{ij} = \sum_j n_j g_{kj}$. -/
theorem sum_delta_left (n : ι → ℝ) (g : ι → ι → ℝ) (k : ι) :
    (∑ i, ∑ j, (if i = k then (1 : ℝ) else 0) * n j * g i j) = ∑ j, n j * g k j := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- 【中文】右 delta 的二次型求和：$\sum_{i,j} n_i \delta_{jk} g_{ij} = \sum_i n_i g_{ik}$。

[English] Quadratic sum with a right delta:
$\sum_{i,j} n_i \delta_{jk} g_{ij} = \sum_i n_i g_{ik}$. -/
theorem sum_delta_right (n : ι → ℝ) (g : ι → ι → ℝ) (k : ι) :
    (∑ i, ∑ j, n i * (if j = k then (1 : ℝ) else 0) * g i j) = ∑ i, n i * g i k := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- 【中文】双 delta 的二次型求和：$\sum_{i,j}\delta_{ik}\delta_{jk} g_{ij} = g_{kk}$。

[English] Quadratic sum with two deltas:
$\sum_{i,j}\delta_{ik}\delta_{jk} g_{ij} = g_{kk}$. -/
theorem sum_delta_both (g : ι → ι → ℝ) (k : ι) :
    (∑ i, ∑ j, (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) * g i j)
      = g k k := by
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ k) h
  · intro i _ hi
    simp [hi]
  · intro h
    exact absurd (Finset.mem_univ k) h

omit [DecidableEq ι] in
/-- 【中文】交换求和指标并利用 $g_{ij}=g_{ji}$：
$\sum_i n_i g_{ik} = \sum_i n_i g_{ki}$。

[English] Swap the summation index using $g_{ij}=g_{ji}$:
$\sum_i n_i g_{ik} = \sum_i n_i g_{ki}$. -/
theorem sum_g_symm (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) :
    (∑ i, n i * W.g i k) = ∑ i, n i * W.g k i := by
  apply Finset.sum_congr rfl
  intro i _
  rw [W.g_symm i k]

/-- 【中文】**核心代数恒等式**：把轨道 `k` 的占据数改变 $c$ 个电子，冻结轨道的 HF 能量
变化恰好是 $c\,\varepsilon_k$：
$$E_{HF}(n + c\,\delta_k) - E_{HF}(n) = c\,\varepsilon_k(n).$$

证明把二次型按 $c$ 展开：一次项由左、右 delta 求和给出，用 $g_{ij}=g_{ji}$ 合并为
$2c\sum_j n_j g_{kj}$；二次项是 $c^2 g_{kk}$，由自相互作用抵消 $g_{kk}=0$ 消失；再加上
核心哈密顿量的线性项 $c\,h_k$，即得 $c(h_k+\sum_j n_j g_{kj}) = c\,\varepsilon_k$。

[English] **Core algebraic identity**: changing the occupation of orbital `k` by `c`
electrons changes the frozen-orbital HF energy exactly by $c\,\varepsilon_k$:
$$E_{HF}(n + c\,\delta_k) - E_{HF}(n) = c\,\varepsilon_k(n).$$

The proof expands the quadratic form in powers of $c$: the linear terms come from the left
and right delta sums and combine, using $g_{ij}=g_{ji}$, into $2c\sum_j n_j g_{kj}$; the
quadratic term is $c^2 g_{kk}$ and vanishes by self-interaction cancellation $g_{kk}=0$;
adding the linear core-Hamiltonian term $c\,h_k$ gives
$c(h_k+\sum_j n_j g_{kj}) = c\,\varepsilon_k$. -/
theorem hfEnergy_occupationChange (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) (c : ℝ) :
    hfEnergy W (occupationChange n k c) - hfEnergy W n = c * orbitalEnergy W n k := by
  have hlin : (∑ i, occupationChange n k c i * W.h i)
      = (∑ i, n i * W.h i) + c * W.h k := by
    have hpt : ∀ i, occupationChange n k c i * W.h i
        = n i * W.h i + c * ((if i = k then (1 : ℝ) else 0) * W.h i) := by
      intro i
      simp only [occupationChange]
      ring
    calc
      (∑ i, occupationChange n k c i * W.h i)
          = ∑ i, (n i * W.h i + c * ((if i = k then (1 : ℝ) else 0) * W.h i)) := by
            exact Finset.sum_congr rfl (fun i _ => hpt i)
      _ = (∑ i, n i * W.h i) + c * W.h k := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_delta_mul]
  have hquad : (∑ i, ∑ j, occupationChange n k c i * occupationChange n k c j * W.g i j)
      = (∑ i, ∑ j, n i * n j * W.g i j)
        + c * (∑ i, ∑ j, (if i = k then (1 : ℝ) else 0) * n j * W.g i j)
        + c * (∑ i, ∑ j, n i * (if j = k then (1 : ℝ) else 0) * W.g i j)
        + c ^ 2 * (∑ i, ∑ j,
            (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) * W.g i j) := by
    have hpt : ∀ i j, occupationChange n k c i * occupationChange n k c j * W.g i j
        = n i * n j * W.g i j
          + c * ((if i = k then (1 : ℝ) else 0) * n j * W.g i j)
          + c * (n i * (if j = k then (1 : ℝ) else 0) * W.g i j)
          + c ^ 2 * ((if i = k then (1 : ℝ) else 0) *
              (if j = k then (1 : ℝ) else 0) * W.g i j) := by
      intro i j
      simp only [occupationChange]
      ring
    calc
      (∑ i, ∑ j, occupationChange n k c i * occupationChange n k c j * W.g i j)
          = ∑ i, ∑ j, (n i * n j * W.g i j
              + c * ((if i = k then (1 : ℝ) else 0) * n j * W.g i j)
              + c * (n i * (if j = k then (1 : ℝ) else 0) * W.g i j)
              + c ^ 2 * ((if i = k then (1 : ℝ) else 0) *
                  (if j = k then (1 : ℝ) else 0) * W.g i j)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            exact hpt i j
      _ = (∑ i, ∑ j, n i * n j * W.g i j)
            + c * (∑ i, ∑ j, (if i = k then (1 : ℝ) else 0) * n j * W.g i j)
            + c * (∑ i, ∑ j, n i * (if j = k then (1 : ℝ) else 0) * W.g i j)
            + c ^ 2 * (∑ i, ∑ j,
                (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) * W.g i j) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hfEnergy, hfEnergy, hlin, hquad, orbitalEnergy]
  rw [sum_delta_left, sum_delta_right, sum_g_symm, sum_delta_both, W.g_self k]
  ring

/-- 【中文】**冻结轨道电离恒等式**：从占据自旋轨道 `k` 移去一个电子（其余轨道冻结），
HF 能量变化等于该轨道能量的负值：
$$E_{HF}(n-\delta_k) - E_{HF}(n) = -\varepsilon_k(n).$$

[English] **Frozen-orbital ionization identity**: removing one electron from occupied
spin-orbital `k` while freezing the other orbitals changes the HF energy by the negative of
the orbital energy:
$$E_{HF}(n-\delta_k) - E_{HF}(n) = -\varepsilon_k(n).$$ -/
theorem hfEnergy_removeOccupation (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) :
    hfEnergy W (removeOccupation n k) - hfEnergy W n = - orbitalEnergy W n k := by
  simpa [removeOccupation] using hfEnergy_occupationChange W n k (-1)

/-- 【中文】**冻结轨道电子附着恒等式**：向自旋轨道 `k` 增加一个电子（其余轨道冻结），
HF 能量变化等于该轨道能量的正值：
$$E_{HF}(n+\delta_k) - E_{HF}(n) = \varepsilon_k(n).$$

[English] **Frozen-orbital electron-attachment identity**: adding one electron to
spin-orbital `k` while freezing the other orbitals changes the HF energy by the positive
orbital energy:
$$E_{HF}(n+\delta_k) - E_{HF}(n) = \varepsilon_k(n).$$ -/
theorem hfEnergy_addOccupation (W : OrbitalIntegrals ι) (n : ι → ℝ) (k : ι) :
    hfEnergy W (addOccupation n k) - hfEnergy W n = orbitalEnergy W n k := by
  simpa [addOccupation] using hfEnergy_occupationChange W n k 1

end Koopmans
