/-
  Rouse Normal Modes — basic spectral structure.
  Rouse 简正模 — 基本谱结构。

  Contains the Rouse eigenvalue identity `λ_p = 2 - 2 cos(pπ/N) = 4 sin²(pπ/2N)`,
  the Neumann shift identity of the cosine kernels, and the eigen-relation of
  the cosine modes for the free-end Rouse operator.
  包含 Rouse 本征值恒等式 `λ_p = 2 - 2 cos(pπ/N) = 4 sin²(pπ/2N)`、余弦核的
  Neumann 平移恒等式，以及自由端 Rouse 算子下余弦模式的本征关系。
-/
import Definitions

open Finset
open scoped BigOperators

namespace Rouse

noncomputable section

lemma eigenvalue_eq_cos (N p : ℕ) :
    rouseEigenvalue N p = 2 - 2 * Real.cos ((p : ℝ) * Real.pi / (N : ℝ)) := by
  unfold rouseEigenvalue
  have htrig : Real.cos (2 * ((p : ℝ) * Real.pi / (2 * (N : ℝ)))) =
      1 - 2 * Real.sin ((p : ℝ) * Real.pi / (2 * (N : ℝ))) ^ 2 := by
    rw [Real.cos_two_mul']
    have h := Real.cos_sq_add_sin_sq ((p : ℝ) * Real.pi / (2 * (N : ℝ)))
    linarith
  have harg : 2 * ((p : ℝ) * Real.pi / (2 * (N : ℝ))) = (p : ℝ) * Real.pi / (N : ℝ) := by
    field_simp
  rw [harg] at htrig
  linarith

lemma cosKernel_eq (N p j : ℕ) :
    cosKernel N p j = Real.cos (((p : ℝ) * Real.pi / (N : ℝ)) * ((j : ℝ) + 1 / 2)) := by
  unfold cosKernel
  congr 1
  ring

lemma cos_shift_real (A θ : ℝ) :
    Real.cos (A + θ) + Real.cos (A - θ) = 2 * Real.cos A * Real.cos θ := by
  rw [Real.cos_add, Real.cos_sub]
  ring

lemma kernel_shift (N p j : ℕ) (hN : 0 < N) :
    cosKernel N p (j + 1) + cosKernel N p (j - 1) =
      2 * Real.cos ((p : ℝ) * Real.pi / (N : ℝ)) * cosKernel N p j := by
  rw [cosKernel_eq, cosKernel_eq, cosKernel_eq]
  rcases j with _ | j
  · simp only [Nat.zero_add, Nat.zero_sub, Nat.cast_zero, Nat.cast_one]
    have e1 : (p : ℝ) * Real.pi / (N : ℝ) * ((1 : ℝ) + 1 / 2) =
        (p : ℝ) * Real.pi / (N : ℝ) * ((0 : ℝ) + 1 / 2) +
          (p : ℝ) * Real.pi / (N : ℝ) := by ring
    have hcos : Real.cos ((p : ℝ) * Real.pi / (N : ℝ) * ((0 : ℝ) + 1 / 2)) =
        Real.cos ((p : ℝ) * Real.pi / (N : ℝ) * ((0 : ℝ) + 1 / 2) -
          (p : ℝ) * Real.pi / (N : ℝ)) := by
      rw [show (p : ℝ) * Real.pi / (N : ℝ) * ((0 : ℝ) + 1 / 2) -
            (p : ℝ) * Real.pi / (N : ℝ) =
          -((p : ℝ) * Real.pi / (N : ℝ) * ((0 : ℝ) + 1 / 2)) by ring, Real.cos_neg]
    rw [e1, hcos, cos_shift_real, ← hcos]
    ring
  · have e1 : (p : ℝ) * Real.pi / (N : ℝ) * ((((j : ℕ) + 1 + 1 : ℕ) : ℝ) + 1 / 2) =
        (p : ℝ) * Real.pi / (N : ℝ) * ((((j : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) +
          (p : ℝ) * Real.pi / (N : ℝ) := by
      push_cast
      ring
    have e2 : (p : ℝ) * Real.pi / (N : ℝ) * (((((j : ℕ) + 1 : ℕ) - 1 : ℕ) : ℝ) + 1 / 2) =
        (p : ℝ) * Real.pi / (N : ℝ) * ((((j : ℕ) + 1 : ℕ) : ℝ) + 1 / 2) -
          (p : ℝ) * Real.pi / (N : ℝ) := by
      rw [Nat.add_sub_cancel]
      push_cast
      ring
    rw [e1, e2, cos_shift_real]
    ring

lemma kernel_top (N p : ℕ) (hN : 0 < N) :
    cosKernel N p N = cosKernel N p (N - 1) := by
  rw [cosKernel_eq, cosKernel_eq]
  have hcast : (((N - 1 : ℕ)) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N)]
    norm_num
  rw [hcast]
  have hθN : (p : ℝ) * Real.pi / (N : ℝ) * (N : ℝ) = (p : ℝ) * Real.pi := by
    field_simp
  have e1 : (p : ℝ) * Real.pi / (N : ℝ) * ((N : ℝ) + 1 / 2) =
      (p : ℝ) * Real.pi + (p : ℝ) * Real.pi / (N : ℝ) * (1 / 2) := by
    calc (p : ℝ) * Real.pi / (N : ℝ) * ((N : ℝ) + 1 / 2) =
        (p : ℝ) * Real.pi / (N : ℝ) * (N : ℝ) +
          (p : ℝ) * Real.pi / (N : ℝ) * (1 / 2) := by ring
      _ = (p : ℝ) * Real.pi + (p : ℝ) * Real.pi / (N : ℝ) * (1 / 2) := by rw [hθN]
  have e2 : (p : ℝ) * Real.pi / (N : ℝ) * ((N : ℝ) - 1 + 1 / 2) =
      (p : ℝ) * Real.pi - (p : ℝ) * Real.pi / (N : ℝ) * (1 / 2) := by
    calc (p : ℝ) * Real.pi / (N : ℝ) * ((N : ℝ) - 1 + 1 / 2) =
        (p : ℝ) * Real.pi / (N : ℝ) * (N : ℝ) -
          (p : ℝ) * Real.pi / (N : ℝ) * (1 / 2) := by ring
      _ = (p : ℝ) * Real.pi - (p : ℝ) * Real.pi / (N : ℝ) * (1 / 2) := by rw [hθN]
  rw [e1, e2, Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi]
  ring

lemma rouseOp_left (N p : ℕ) (hN : 0 < N) (hp : p < N) :
    rouseOp N (cosKernel N p) 0 = rouseEigenvalue N p * cosKernel N p 0 := by
  have hsh := kernel_shift N p 0 hN
  simp only [Nat.zero_add, Nat.zero_sub] at hsh
  unfold rouseOp
  rw [eigenvalue_eq_cos]
  by_cases hN1 : N = 1
  · subst hN1
    have hp0 : p = 0 := by omega
    subst hp0
    simp [cosKernel]
    ring
  · have hN2 : 2 ≤ N := by omega
    have hmin : min (0 + 1) (N - 1) = 1 := by omega
    rw [hmin]
    simp only [Nat.zero_sub]
    linarith

lemma rouseOp_right (N p : ℕ) (hN : 0 < N) (hp : p < N) (hN2 : 2 ≤ N) :
    rouseOp N (cosKernel N p) (N - 1) = rouseEigenvalue N p * cosKernel N p (N - 1) := by
  have hsh := kernel_shift N p (N - 1) hN
  have htop : cosKernel N p ((N - 1) + 1) = cosKernel N p (N - 1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)]
    exact kernel_top N p hN
  rw [htop] at hsh
  unfold rouseOp
  rw [eigenvalue_eq_cos]
  have hmin : min ((N - 1) + 1) (N - 1) = N - 1 := by omega
  rw [hmin]
  linarith

lemma rouseOp_interior (N p j : ℕ) (hN : 0 < N) (hp : p < N)
    (hj0 : 0 < j) (hjt : j + 1 < N) :
    rouseOp N (cosKernel N p) j = rouseEigenvalue N p * cosKernel N p j := by
  have hsh := kernel_shift N p j hN
  unfold rouseOp
  rw [eigenvalue_eq_cos]
  have hmin : min (j + 1) (N - 1) = j + 1 := by omega
  rw [hmin]
  linarith

lemma rouseOp_cosKernel (N p : ℕ) (hN : 0 < N) (hp : p < N) (j : ℕ) (hj : j < N) :
    rouseOp N (cosKernel N p) j = rouseEigenvalue N p * cosKernel N p j := by
  rcases Nat.eq_zero_or_pos j with hj0 | hjpos
  · subst hj0
    exact rouseOp_left N p hN hp
  · by_cases htop : j + 1 = N
    · have hjeq : j = N - 1 := by omega
      subst hjeq
      exact rouseOp_right N p hN hp (by omega)
    · exact rouseOp_interior N p j hN hp hjpos (by omega)

end
end Rouse
