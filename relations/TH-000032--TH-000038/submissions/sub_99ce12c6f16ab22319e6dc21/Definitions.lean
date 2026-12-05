/-
  ChemRelation — relation-level definitions for the exploration of the relation
  between

  * TH-000032 "Kasha Rule" (Kasha 规则, namespace `Kasha`, version 3),
    interface copy `Proofs/LeftInterface.lean`, and
  * TH-000038 "Stern-Volmer Quenching" (Stern–Volmer 猝灭理论, namespace
    `SternVolmer`, version 3), interface copy `Proofs/RightInterface.lean`.

  ## What the two accepted artifacts say

  * left (Kasha): a level system `L : Kasha.LevelSystem N` carries, for every
    level `n : Fin N`, a radiative rate `L.rad n ≥ 0`, an internal-conversion
    rate `L.ic n ≥ 0` and a positive total decay `L.totalDecay n =
    L.rad n + L.ic n`.  The *emission contribution* of a level is its
    intrinsic quantum yield `Kasha.LevelSystem.emissionContribution L n =
    L.rad n / L.totalDecay n`; the *upper-level emission yield* is
    `∑` of those contributions over the levels strictly above the lowest
    emitting level `s`.  The accepted card-level theorem
    `Kasha.LevelSystem.upperYield_eq_zero_iff` says that this yield vanishes
    iff every level above `s` has zero radiative rate.
  * right (Stern–Volmer): with an intrinsic decay rate `k0 ≠ 0`, a quenching
    rate constant `kq` and a quencher concentration `q`, the total decay rate
    is `k0 + kq q`, so the model intensity ratio is
    `SternVolmer.sternVolmerRatio k0 kq q = (k0 + kq q)/k0 = 1 + K_SV q`
    (accepted theorem `SternVolmer.sternVolmer_ratio_eq`).

  ## The bridge / 桥

  Both cards describe the *same physical object* — the decay of one excited
  state through competing channels — but from two different angles: the left
  card splits the decay of a level into a radiative and an
  internal-conversion channel and asks which fraction radiates; the right card
  adds one more (non-radiative) channel to the decay and asks by how factor the
  total decay rate grows.  Composing them says exactly how much dynamic
  quenching lowers the fluorescence quantum yield of a Kasha level, and that
  the Kasha *criterion* itself is untouched by it.

  No Theory Card states this composition, so it is not read off either side.
  It is carried by the explicit bridge premises below, which are hypotheses of
  the relation theorems (never global assumptions) and are recorded in
  `report.json.bridge_premises` and `report.json.premise_gaps`.

  Bridge premises / 桥前提:

  * **B1** — dynamic quenching of an excited level is modelled as one extra
    *non-radiative* first-order channel of rate `kq q`, added to the level's
    own decay channels; it does not change the radiative rate `L.rad`.  This
    is exactly the right card's "purely dynamic quenching of a single
    fluorophore population" read on the left card's level model, and it is
    realised by the definition of `quenchedSystem`.
  * **B2** — `kq ≥ 0`; **B3** — `q ≥ 0`; so the extra channel rate
    `kq q` is a nonnegative first-order rate constant.  These are the fields
    `bridgePremise.kq_nonneg` and `bridgePremise.q_nonneg`.
  * **B4** — all levels of the ladder share one total decay rate, so that a
    single Stern–Volmer constant `K_SV = kq/k0` applies to the whole ladder.
    This is only needed for the *upper-yield* scaling theorem; it is the
    structure `uniformDecayPremise` and is never used by the per-level
    theorem.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No shared kernel module is needed beyond the interfaces themselves; only
  minimal `Mathlib.*` modules are imported, never the umbrella `Mathlib`.
-/
import Proofs.LeftInterface
import Proofs.RightInterface
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ChemRelation

open Kasha
open SternVolmer

noncomputable section

variable {N : ℕ}

/-- 桥前提 `bridgePremise`（中文）：动态猝灭在 Kasha 的能级体系上打开一条附加的
一级非辐射通道。

字段：
* `kq`：双分子猝灭速率常数（M⁻¹·s⁻¹）；
* `q`：猝灭剂浓度（mol·L⁻¹）；
* `kq_nonneg`（桥前提 B2）：`kq ≥ 0`；
* `q_nonneg`（桥前提 B3）：`q ≥ 0`。

由 B2、B3，伪一级猝灭速率 `kq·q` 是一条非负的一级速率常数，可以作为一条附加的
非辐射通道。桥前提 B1（猝灭不改变辐射率、且对每个能级贡献同一条附加通道）由
`quenchedSystem` 的定义承载。

The bridge premise `bridgePremise`: dynamic quenching opens one extra
first-order non-radiative channel on the Kasha level system.  The fields are the
bimolecular quenching rate constant `kq`, the quencher concentration `q`, and
their nonnegativity (bridge premises B2 and B3), so that the pseudo-first-order
rate `kq·q` is a nonnegative first-order rate constant usable as an extra
non-radiative channel.  Bridge premise B1 (quenching leaves the radiative rates
untouched and contributes the same extra channel to every level) is carried by
the definition of `quenchedSystem`. -/
structure bridgePremise where
  /-- 猝灭速率常数 `kq`（双分子猝灭速率常数，M⁻¹·s⁻¹）。

  The bimolecular quenching rate constant `kq` (M⁻¹·s⁻¹). -/
  kq : ℝ
  /-- 猝灭剂浓度 `q`（mol·L⁻¹）。

  The quencher concentration `q` (mol·L⁻¹). -/
  q : ℝ
  /-- 桥前提 B2：`kq ≥ 0`。

  Bridge premise B2: `kq ≥ 0`. -/
  kq_nonneg : 0 ≤ kq
  /-- 桥前提 B3：`q ≥ 0`。

  Bridge premise B3: `q ≥ 0`. -/
  q_nonneg : 0 ≤ q

namespace bridgePremise

/-- 伪一级猝灭速率（中文）：`kq·q`，即在固定猝灭剂浓度下动态猝灭对某能级贡献的
附加一级非辐射速率常数（s⁻¹）。

The pseudo-first-order quenching rate: `kq·q`, the extra first-order
non-radiative rate constant (s⁻¹) that dynamic quenching contributes to a level
at the fixed quencher concentration. -/
def quenchRate (B : bridgePremise) : ℝ :=
  B.kq * B.q

/-- 伪一级猝灭速率非负（中文）：由桥前提 B2、B3。

The pseudo-first-order quenching rate is nonnegative: by bridge premises B2
and B3. -/
theorem quenchRate_nonneg (B : bridgePremise) : 0 ≤ B.quenchRate :=
  mul_nonneg B.kq_nonneg B.q_nonneg

end bridgePremise

/-- 均匀总衰变率前提（中文，桥前提 B4）：能级体系中所有能级的总衰变率都等于参考
能级 `s` 的总衰变率。于是整个能级梯共享同一个本征衰变率 `k0`，也就共享同一个
Stern–Volmer 常数 `K_SV = kq/k0`。

The uniform-total-decay premise (bridge premise B4): every level of the ladder
has the same total decay rate as the reference level `s`.  The whole ladder
then shares one intrinsic decay rate `k0`, hence one Stern–Volmer constant
`K_SV = kq/k0`.  This premise is needed only by the upper-yield scaling
theorem; the per-level theorem does not use it. -/
structure uniformDecayPremise (L : Kasha.LevelSystem N) (s : Fin N) where
  /-- 桥前提 B4：所有能级的总衰变率都等于 `s` 的总衰变率。

  Bridge premise B4: every level has the total decay rate of `s`. -/
  uniform : ∀ m : Fin N, Kasha.LevelSystem.totalDecay L m = Kasha.LevelSystem.totalDecay L s

/-- 猝灭后的能级体系（中文）：在能级体系 `L` 上施加桥前提 B1——每个能级获得一条速率
为 `kq·q` 的附加一级非辐射通道，而辐射率保持不变。

桥前提 B2、B3 保证 `kq·q ≥ 0`，因此 `ic' n = ic n + kq·q` 仍是非负速率；卡片左
侧的总衰变率正性假设也保持成立（`rad n + ic n + kq·q ≥ rad n + ic n > 0`）。
因此猝灭后的体系仍然是左卡片模型类 `Kasha.LevelSystem N` 的成员——这正是桥的
良定义性（模型闭合性）。

The quenched level system: the bridge premise B1 is applied to `L` — every
level acquires one extra first-order non-radiative channel of rate `kq·q`,
while the radiative rates are unchanged.  Bridge premises B2 and B3 make
`kq·q ≥ 0`, so the nonnegativity and the positive-total-decay hypothesis of
the left card survive; the quenched system is again a member of the left card's
model class `Kasha.LevelSystem N`.  This is the well-definedness (model
closure) of the bridge. -/
def quenchedSystem (L : Kasha.LevelSystem N) (B : bridgePremise) : Kasha.LevelSystem N where
  rad := L.rad
  ic := fun n => L.ic n + B.kq * B.q
  rad_nonneg := L.rad_nonneg
  ic_nonneg := fun n => add_nonneg (L.ic_nonneg n) B.quenchRate_nonneg
  total_pos := fun n => by
    have h := L.total_pos n
    have hk : 0 ≤ B.kq * B.q := mul_nonneg B.kq_nonneg B.q_nonneg
    linarith

/-- 猝灭后的总衰变率（中文）：`rad_n + ic_n + kq·q`，即左卡片的总衰变率加上桥前提
B1 的附加通道。

The quenched total decay rate: `rad_n + ic_n + kq·q`, the left card's total
decay rate plus the extra channel of bridge premise B1. -/
def quenchedTotalDecay (L : Kasha.LevelSystem N) (B : bridgePremise) (n : Fin N) : ℝ :=
  Kasha.LevelSystem.totalDecay L n + B.kq * B.q

/-- 猝灭后的发射贡献（中文）：能级 `n` 在猝灭剂存在时的发射贡献
`rad_n / (rad_n + ic_n + kq·q)`。它是左卡片的发射贡献被 Stern–Volmer 因子
缩小后的结果（见 `Proofs.quenchedContribution_mul_eq`）。

The quenched emission contribution: the emission contribution of level `n` in
the presence of the quencher, `rad_n / (rad_n + ic_n + kq·q)`.  It is the left
card's emission contribution reduced by the Stern–Volmer factor (see
`Proofs.quenchedContribution_mul_eq`). -/
def quenchedEmissionContribution (L : Kasha.LevelSystem N) (B : bridgePremise) (n : Fin N) : ℝ :=
  L.rad n / quenchedTotalDecay L B n

/-- 猝灭不改变辐射率（中文）：动态猝灭是非辐射通道，故 `(quenchedSystem L B).rad`
与左卡片的 `L.rad` 相同。这是桥前提 B1 的直接后果。

Dynamic quenching does not change the radiative rates: the quenched system has
the same `rad` as the left card's `L.rad`.  This is a direct consequence of
bridge premise B1. -/
theorem quenchedSystem_rad (L : Kasha.LevelSystem N) (B : bridgePremise) :
    (quenchedSystem L B).rad = L.rad := rfl

/-- 猝灭只增加非辐射通道（中文）：每个能级的内转换率增加同一个伪一级猝灭速率
`kq·q`。这是桥前提 B1 的直接后果。

Dynamic quenching only adds a non-radiative channel: every level's
internal-conversion rate grows by the same pseudo-first-order rate `kq·q`.
This is a direct consequence of bridge premise B1. -/
theorem quenchedSystem_ic (L : Kasha.LevelSystem N) (B : bridgePremise) (n : Fin N) :
    (quenchedSystem L B).ic n = L.ic n + B.kq * B.q := rfl

/-- 猝灭后能级的发射贡献（中文）：`(quenchedSystem L B).emissionContribution n`
等于 `quenchedEmissionContribution L B n`。

The emission contribution of a quenched level: `(quenchedSystem L B).emissionContribution n`
equals `quenchedEmissionContribution L B n`. -/
theorem quenchedSystem_emissionContribution (L : Kasha.LevelSystem N) (B : bridgePremise)
    (n : Fin N) :
    (quenchedSystem L B).emissionContribution n = quenchedEmissionContribution L B n := by
  have hrad : (quenchedSystem L B).rad n = L.rad n := rfl
  have hic : (quenchedSystem L B).ic n = L.ic n + B.kq * B.q := rfl
  unfold Kasha.LevelSystem.emissionContribution Kasha.LevelSystem.totalDecay
  rw [hrad, hic]
  unfold quenchedEmissionContribution quenchedTotalDecay
  have h3 : L.rad n + (L.ic n + B.kq * B.q)
      = Kasha.LevelSystem.totalDecay L n + B.kq * B.q := by
    unfold Kasha.LevelSystem.totalDecay
    ring
  rw [h3]

/-- 猝灭后的高能级发射产额（中文）：`(quenchedSystem L B).upperYield s` 等于各高能级
猝灭后发射贡献之和 `∑_{n > s} quenchedEmissionContribution L B n`。

The quenched upper-level emission yield: `(quenchedSystem L B).upperYield s` is
the sum of the quenched emission contributions over the levels above `s`. -/
theorem quenchedSystem_upperYield (L : Kasha.LevelSystem N) (B : bridgePremise) (s : Fin N) :
    (quenchedSystem L B).upperYield s
      = Finset.sum (Kasha.upperLevels s) (fun n => quenchedEmissionContribution L B n) := by
  unfold Kasha.LevelSystem.upperYield
  apply Finset.sum_congr rfl
  intro n _
  exact quenchedSystem_emissionContribution L B n

end

end ChemRelation
