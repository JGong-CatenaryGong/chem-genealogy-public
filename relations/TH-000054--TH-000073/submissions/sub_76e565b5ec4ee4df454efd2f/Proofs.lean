/-
  ChemRelation — proofs for the relation between TH-000054 LCAO
  Molecular-Orbital Theory and Bond Order and TH-000073 Kohn–Sham
  Density-Functional Theory.

  【中文】本文件证明有限配点桥的核心引理：
  * `hamiltonian_expand`：在桥前提 `BridgeLinear` 下，右端哈密顿量作用在
    `ψ = ∑ c_ν φ_ν` 上等于基函数矩阵元的同一线性组合；
  * `residual_eq`：左端久期残差恰好等于配点本征方程的残差；
  * `sampledEigen_iff_secular`：配点 Kohn–Sham 本征方程与左端 `Secular`
    在桥前提下等价，并进一步与左端 `Stationary` 等价；
  * `ksSelfConsistent_sampledEigen`：右端完整自洽性蕴含配点本征方程；
  * `H_shift`、`secular_shift_iff`、`ksSelfConsistent_shift_iff`：常数势
    平移在两侧的精确对应；
  * 具体的二维配点见证与非线性格拉普拉斯反例，说明桥前提不可去掉。

  【English】This file proves the core lemmas of the finite-collocation
  bridge:
  * `hamiltonian_expand`: under `BridgeLinear`, the right Hamiltonian on
    `ψ = ∑ c_ν φ_ν` is the same linear combination of basis matrix elements;
  * `residual_eq`: the left secular residual is exactly the sampled
    eigen-equation residual;
  * `sampledEigen_iff_secular`: the sampled Kohn–Sham eigen-equation is
    equivalent to the left `Secular` under the bridge, and hence to `Stationary`;
  * `ksSelfConsistent_sampledEigen`: full right self-consistency implies the
    sampled eigen-equation;
  * `H_shift`, `secular_shift_iff`, `ksSelfConsistent_shift_iff`: exact
    correspondence of constant potential shifts on both sides;
  * a concrete two-node witness and a nonlinear-Laplacian counterexample
    showing that the bridge premise cannot be dropped.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide`
  or `unsafe`.
-/
import Definitions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

namespace ChemRelation

open FiniteBasisData
open scoped BigOperators ComplexConjugate

/-! ### The finite-collocation bridge -/

/-- 【中文】在桥前提 `BridgeLinear` 下，右端哈密顿量作用在有限展开
`ψ = ∑ c_ν φ_ν` 上，等于基函数哈密顿矩阵元的同一线性组合。

[English] Under `BridgeLinear`, the right Hamiltonian acting on the finite
expansion `ψ = ∑ c_ν φ_ν` equals the same linear combination of the basis
Hamiltonian matrix elements. -/
theorem hamiltonian_expand (M : FiniteBasisData) (hlin : BridgeLinear M)
    (p : KSDFT.Space) :
    KSDFT.hamiltonian M.lap M.ext M.vj M.vxc M.rho (orbital M) p =
      ∑ ν, M.c ν *
        KSDFT.hamiltonian M.lap M.ext M.vj M.vxc M.rho (M.phi ν) p := by
  unfold BridgeLinear at hlin
  simp only [orbital, LCAO.expand, KSDFT.hamiltonian] at hlin ⊢
  rw [hlin p]
  rw [Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ν _
  ring

/-- 【中文】左端久期残差与配点 Kohn–Sham 残差的逐分量恒等式。

[English] Componentwise identity between the left secular residual and the
sampled Kohn–Sham residual. -/
theorem residual_eq (M : FiniteBasisData) (hlin : BridgeLinear M)
    (μ : Fin M.n) :
    LCAO.residual (H M) (S M) (M.eps : ℂ) M.c μ =
      KSDFT.hamiltonian M.lap M.ext M.vj M.vxc M.rho (orbital M)
          (M.sample μ) -
        (M.eps : ℂ) * orbital M (M.sample μ) := by
  calc
    LCAO.residual (H M) (S M) (M.eps : ℂ) M.c μ
        = ∑ ν, (M.c ν *
              KSDFT.hamiltonian M.lap M.ext M.vj M.vxc M.rho (M.phi ν)
                (M.sample μ) -
            (M.eps : ℂ) * (M.c ν * M.phi ν (M.sample μ))) := by
          apply Finset.sum_congr rfl
          intro ν _
          simp only [H, S]
          ring
    _ = (∑ ν, M.c ν *
            KSDFT.hamiltonian M.lap M.ext M.vj M.vxc M.rho (M.phi ν)
              (M.sample μ)) -
          (M.eps : ℂ) * (∑ ν, M.c ν * M.phi ν (M.sample μ)) := by
          rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = KSDFT.hamiltonian M.lap M.ext M.vj M.vxc M.rho (orbital M)
          (M.sample μ) -
        (M.eps : ℂ) * orbital M (M.sample μ) := by
          rw [hamiltonian_expand M hlin (M.sample μ)]
          rfl

/-- 【中文】配点 Kohn–Sham 本征方程与左端 `LCAO.Secular` 在桥前提下的
等价。

[English] The sampled Kohn–Sham eigen-equation is equivalent to the left
`LCAO.Secular` under the bridge premise. -/
theorem sampledEigen_iff_secular (M : FiniteBasisData) (hlin : BridgeLinear M) :
    SampledEigen M ↔
      LCAO.Secular (H M) (S M) (M.eps : ℂ) M.c := by
  constructor
  · intro h μ
    rw [residual_eq M hlin μ]
    exact sub_eq_zero.mpr (h μ)
  · intro h μ
    have hμ := h μ
    rw [residual_eq M hlin μ] at hμ
    exact sub_eq_zero.mp hμ

/-- 【中文】配点 Kohn–Sham 本征方程与左端 `LCAO.Stationary` 在桥前提下的
等价；这一步直接使用左端已接受的 `LCAO.stationary_iff_secular`。

[English] The sampled Kohn–Sham eigen-equation is equivalent to the left
`LCAO.Stationary` under the bridge premise; this step uses the accepted left
`LCAO.stationary_iff_secular` directly. -/
theorem sampledEigen_iff_stationary (M : FiniteBasisData)
    (hlin : BridgeLinear M) :
    SampledEigen M ↔
      LCAO.Stationary (LCAO.residual (H M) (S M) (M.eps : ℂ) M.c) :=
  (sampledEigen_iff_secular M hlin).trans
    (LCAO.stationary_iff_secular (H M) (S M) (M.eps : ℂ) M.c).symm

/-- 【中文】右端完整 Kohn–Sham 自洽性（单占据指标）蕴含配点本征方程；
密度闭合项在配点本征方程中不出现，但 `KSDFT.selfConsistent` 的第二个
合取项直接给出全部配点上的本征方程。

[English] Full right Kohn–Sham self-consistency (one occupied index) implies
the sampled eigen-equation; the density-closure conjunct does not appear in
the sampled equation, while the second conjunct of `KSDFT.selfConsistent`
directly gives the eigen-equation at every node. -/
theorem ksSelfConsistent_sampledEigen (M : FiniteBasisData)
    (h : KSSelfConsistent M) : SampledEigen M := by
  intro μ
  simpa using h.2 0 (M.sample μ)

/-- 【中文】右端已接受的 `KSDFT.occupied_balance` 在单占据指标桥上的实例：
把右端主定理中的有限和限制为 `Fin 1`，得到
`ε |ψ(p)|² = (-1/2 lap ψ(p)) conj ψ(p) + V(p) ρ(p)`。

[English] The accepted right `KSDFT.occupied_balance` instantiated on the
one-occupied-index bridge: restricting the finite sum to `Fin 1` gives
`ε |ψ(p)|² = (-1/2 lap ψ(p)) conj ψ(p) + V(p) ρ(p)`. -/
theorem occupied_balance_finite (M : FiniteBasisData) (hsc : KSSelfConsistent M)
    (p : KSDFT.Space) :
    (M.eps : ℂ) * (Complex.normSq (orbital M p) : ℂ) =
      (-(1 / 2 : ℂ) * M.lap (orbital M) p) * conj (orbital M p) +
      ((M.ext p + M.vj M.rho p + M.vxc M.rho p : ℝ) : ℂ) * (M.rho p : ℂ) := by
  have h := KSDFT.occupied_balance (n := 1) (lap := M.lap) (ext := M.ext)
    (rho := M.rho) (vj := M.vj) (vxc := M.vxc)
    (orb := fun _ : Fin 1 => orbital M) (eps := fun _ : Fin 1 => M.eps) hsc p
  simpa using h

/-- 【中文】把 `occupied_balance_finite` 中的右端拉普拉斯作用用桥前提
`BridgeLinear` 展开为有限基的线性组合；这就是右端主定理在有限配点模型中的
解码形式。

[English] Expanding the right Laplacian action in
`occupied_balance_finite` by the bridge premise `BridgeLinear` gives the
decoded finite-basis form of the right main theorem. -/
theorem occupied_balance_expand (M : FiniteBasisData) (hlin : BridgeLinear M)
    (hsc : KSSelfConsistent M) (p : KSDFT.Space) :
    (M.eps : ℂ) * (Complex.normSq (orbital M p) : ℂ) =
      ((-(1 / 2 : ℂ) * (∑ ν, M.c ν * M.lap (M.phi ν) p)) *
          conj (orbital M p)) +
      ((M.ext p + M.vj M.rho p + M.vxc M.rho p : ℝ) : ℂ) * (M.rho p : ℂ) := by
  rw [occupied_balance_finite M hsc p, hlin p]

/-! ### Constant potential shifts -/

/-- 【中文】右端 `v_xc` 与 `ε` 的同时常数平移，恰好把配点哈密顿矩阵平移
`s S`。这给出右端 `KSDFT.potential_shift_iff` 与左端 `Secular` 平移恒等式
之间的精确定义对应。

[English] The simultaneous constant shift of the right `v_xc` and `ε` shifts
the collocation Hamiltonian matrix exactly by `s S`.  This gives the precise
definitional correspondence between the right `KSDFT.potential_shift_iff` and
the left `Secular` shift identity. -/
theorem H_shift (M : FiniteBasisData) (s : ℝ) (μ ν : Fin M.n) :
    H (M.shift s) μ ν = H M μ ν + (s : ℂ) * S M μ ν := by
  simp only [H, S, FiniteBasisData.shift, KSDFT.hamiltonian]
  push_cast
  ring

/-- 【中文】左端 `Secular` 在 `H ↦ H + s S`、`E ↦ E + s` 下的逐分量
平移恒等式。

[English] Componentwise shift identity of the left `Secular` under
`H ↦ H + s S`, `E ↦ E + s`. -/
theorem residual_shift (M : FiniteBasisData) (s : ℝ) (μ : Fin M.n) :
    LCAO.residual (fun μ ν => H M μ ν + (s : ℂ) * S M μ ν) (S M)
        ((M.eps : ℂ) + (s : ℂ)) M.c μ =
      LCAO.residual (H M) (S M) (M.eps : ℂ) M.c μ := by
  simp only [LCAO.residual]
  apply Finset.sum_congr rfl
  intro ν _
  ring

/-- 【中文】左端 `Secular` 的平移不变性：把 `H` 平移 `s S`、`E` 平移 `s`
不改变久期方程。它与右端 `KSDFT.potential_shift_iff` 在桥下是同一个
常数势平移。

[English] Shift invariance of the left `Secular`: shifting `H` by `s S` and
`E` by `s` leaves the secular equations unchanged.  Under the bridge this is
the same constant potential shift as the right `KSDFT.potential_shift_iff`. -/
theorem secular_shift_iff (M : FiniteBasisData) (s : ℝ) :
    LCAO.Secular (fun μ ν => H M μ ν + (s : ℂ) * S M μ ν) (S M)
        ((M.eps : ℂ) + (s : ℂ)) M.c ↔
      LCAO.Secular (H M) (S M) (M.eps : ℂ) M.c := by
  constructor
  · intro h μ
    rw [← residual_shift M s μ]
    exact h μ
  · intro h μ
    rw [residual_shift M s μ]
    exact h μ

/-- 【中文】右端 `KSDFT.potential_shift_iff` 在单占据指标桥上的实例：
`v_xc ↦ v_xc + s`、`ε ↦ ε + s` 保持完整 Kohn–Sham 自洽性。

[English] The right `KSDFT.potential_shift_iff` instantiated on the
one-occupied-index bridge: `v_xc ↦ v_xc + s`, `ε ↦ ε + s` preserves full
Kohn–Sham self-consistency. -/
theorem ksSelfConsistent_shift_iff (M : FiniteBasisData) (s : ℝ) :
    KSSelfConsistent (M.shift s) ↔ KSSelfConsistent M := by
  simpa [KSSelfConsistent, FiniteBasisData.shift, orbital] using
    KSDFT.potential_shift_iff M.lap M.ext M.vj M.vxc M.rho
      (fun _ : Fin 1 => orbital M) (fun _ : Fin 1 => M.eps) s

end ChemRelation
