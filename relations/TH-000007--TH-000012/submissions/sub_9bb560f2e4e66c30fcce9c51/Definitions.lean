/-
  ChemRelation — bridge definitions for the relation exploration between
  TH-000007 (Kramers Rate Theory, namespace `Kramers`) and TH-000012
  (Smoluchowski Diffusion, namespace `Smoluchowski`).

  Investigated relation (candidate space fixed below):

      Kramers high-friction rate comparison
          ──(shared Boltzmann factor / barrier-point identification)──▶
      Smoluchowski local detailed balance at the barrier point.

  What the two accepted interfaces actually share, and what they do not:

  * The left interface is *pure algebra* of two rates,
    `k_H = (ω₀ω_b/(2πγ))·exp(−βE_b)` and `k_TST = (ω₀/(2π))·exp(−βE_b)`,
    plus the ordering criterion `k_H < k_TST ↔ ω_b < γ`. It has no current,
    no potential, no derivative and no density.
  * The right interface is *pure local calculus* of a one-dimensional
    probability current, `J(x) = −D[p'(x) + βp(x)V'(x)]`, plus the pointwise
    equivalence `J(x) = 0 ↔ p'(x)+βp(x)V'(x) = 0` and the fact that the
    Gibbs/Boltzmann density `x ↦ exp(−βV(x))` has zero current. It has no
    rate, no barrier, no frequency and no damping.
  * The only common formal objects are the strictly positive inverse thermal
    energy `β` and the exponential (Boltzmann) factor `exp(−β·energy)`.

  This module therefore records the missing cross-theory data explicitly, as
  structures whose fields are hypotheses (no instance is postulated
  unconditionally):

  * `bridgePremise M V xb` (bridge B1) — the barrier-height identification
    `V(x_b) = E_b`: the Smoluchowski potential takes, at the marked point
    `x_b`, exactly the Kramers barrier height.
  * `BarrierBridge` (bridges B1–B2) — a Kramers model `M`, a differentiable
    potential `V`, a marked point `x_b`, a nonzero diffusion coefficient `D`,
    and the identification `V(x_b) = M.Eb`. The shared `β` (bridge B2) needs
    no separate hypothesis: the *same* field `M.beta` is used on both sides.
  * `BarrierBridge.density` — the right-theory object attached to the bridge,
    namely the Gibbs/Boltzmann density `Smoluchowski.boltzmannDensity M.beta V`.

  Bridge B3 of the report — the physical reading of the Kramers
  high-friction (spatial-diffusion) regime as *the* Smoluchowski diffusion
  limit — is deliberately **not** used anywhere: no theorem below treats the
  two rate formulas as derived from the Smoluchowski current. It is recorded
  only as an open premise gap, so that no unproved physics enters a proof.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- 桥前提 B1（中文）：Kramers 模型的势垒高度 `E_b` 在标定点 `x_b` 处被
Smoluchowski 外势取值 `V(x_b)` 精确实现，即 `V(x_b) = E_b`。这是 `Prop`
值定义，在 Lean 中作为显式假设进入每个使用它的定理，而不是公理。

Bridge premise B1: the Kramers barrier height `E_b` is realised exactly by the
value of the Smoluchowski potential at the marked point `x_b`, i.e.
`V(x_b) = E_b`. This is a `Prop`-valued definition and enters every theorem
that uses it as an explicit hypothesis, never as a postulated principle. -/
def bridgePremise (M : Kramers.KramersModel) (V : ℝ → ℝ) (xb : ℝ) : Prop :=
  V xb = M.Eb

/-- 桥数据（中文）：把左端的 Kramers 模型与右端的 Smoluchowski 构型
（外势 `V`、标定点 `x_b`、非零扩散系数 `D`）绑在一起，并携带两个桥前提：
B1 为势垒高度识别 `V(x_b) = E_b`（字段 `barrierHeight`）；B2 为共享同一
逆热能 `β`（无需额外假设，因为两侧的字面符号都是字段 `M.beta`）。

Bridge data: binds the left Kramers model to a right Smoluchowski
configuration (potential `V`, marked point `x_b`, nonzero diffusion
coefficient `D`) and carries the two bridge premises: B1 is the barrier-height
identification `V(x_b) = E_b` (field `barrierHeight`); B2 is the shared inverse
thermal energy `β`, which needs no extra hypothesis because both sides
literally use the single field `M.beta`. -/
structure BarrierBridge where
  /-- 左端 Kramers 模型。The left-endpoint Kramers model. -/
  M : Kramers.KramersModel
  /-- 右端 Smoluchowski 外势。The right-endpoint Smoluchowski potential. -/
  V : ℝ → ℝ
  /-- 标定点（势垒点）。The marked point (barrier point). -/
  xb : ℝ
  /-- 右端扩散系数。The right-endpoint diffusion coefficient. -/
  D : ℝ
  /-- `D ≠ 0`（右端 A1）。`D ≠ 0` (right-endpoint A1). -/
  D_ne : D ≠ 0
  /-- 外势处处可微（右端 A4）。The potential is differentiable everywhere
  (right-endpoint A4). -/
  V_diff : Differentiable ℝ V
  /-- 桥前提 B1：`V(x_b) = E_b`。Bridge premise B1: `V(x_b) = E_b`. -/
  barrierHeight : V xb = M.Eb

namespace BarrierBridge

/-- 桥数据满足桥前提 B1（中文，定义展开）。

The bridge data satisfy bridge premise B1 (definitional unfolding). -/
theorem bridgePremise_holds (B : BarrierBridge) :
    bridgePremise B.M B.V B.xb :=
  B.barrierHeight

/-- 桥所携带的右端对象（中文）：Kramers 参数下的 Gibbs/Boltzmann 密度
`x ↦ exp(−β V(x))`，即右端接口的 `Smoluchowski.boltzmannDensity`。

The right-theory object carried by the bridge: the Gibbs/Boltzmann density
`x ↦ exp(−βV(x))` at the Kramers parameters, i.e. the right interface's
`Smoluchowski.boltzmannDensity`. -/
noncomputable def density (B : BarrierBridge) : ℝ → ℝ :=
  Smoluchowski.boltzmannDensity B.M.beta B.V

/-- 该密度处处严格为正（中文）：右端 `boltzmannDensity_pos`。

The density is strictly positive everywhere: the right interface's
`boltzmannDensity_pos`. -/
theorem density_pos (B : BarrierBridge) (x : ℝ) : 0 < B.density x := by
  simpa [density] using Smoluchowski.boltzmannDensity_pos B.M.beta B.V x

/-- 该密度处处可微（中文）：右端 `boltzmannDensity_differentiableAt`
与外势可微性。

The density is differentiable everywhere: the right interface's
`boltzmannDensity_differentiableAt` together with differentiability of the
potential. -/
theorem density_differentiable (B : BarrierBridge) (x : ℝ) :
    DifferentiableAt ℝ B.density x := by
  simpa [density] using
    Smoluchowski.boltzmannDensity_differentiableAt (β := B.M.beta) (V := B.V)
      (B.V_diff x)

/-- 桥前提的作用（中文）：在标定点上，右端 Boltzmann 密度恰是两条 Kramers
速率共用的指数 Boltzmann 因子 `exp(−βE_b)`。这是桥前提 B1 与共享 `β`
（B2）的唯一计算内容。

Effect of the bridge premise: at the marked point the right-endpoint Boltzmann
density is exactly the exponential Boltzmann factor `exp(−βE_b)` shared by the
two Kramers rates. This is the entire computational content of bridge B1
together with the shared `β` (B2). -/
theorem density_eq_expFactor (B : BarrierBridge) :
    B.density B.xb = Real.exp (-(B.M.beta * B.M.Eb)) := by
  have h : B.density B.xb = Real.exp (-(B.M.beta * B.V B.xb)) := rfl
  rw [h, B.barrierHeight]

end BarrierBridge

end ChemRelation
