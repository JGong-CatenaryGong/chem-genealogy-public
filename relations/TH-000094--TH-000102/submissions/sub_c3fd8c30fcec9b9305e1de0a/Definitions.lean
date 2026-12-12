/-
  TH-000094 ⟷ TH-000102 — 关系工件 / relation artifact
  Jaynes–Cummings 缀饰态（左）与 Manley–Rowe 光子通量（右）

  `Definitions.lean`：桥接载体与符号映射。
  Bridge carriers and the symbol mapping.

  关系思路：两边共有一个「激发在通道间转移、总数不变」的记账结构。
  右侧把它写成三波光子记账 `MANLEY.cascade`（`n₁−k, n₂−k, n₃+k`，不变量 `n₁+n₃`、`n₂+n₃`、`n₁−n₂`）；
  左侧把它写成二维不变子空间上发射体 ⇄ 模的交换（`JC.coupling c` 为 `c·σ_x`，`JC.prob_sum` 为布居归一）。
  桥接点：冻结第二个泵浦（`n₂ = 0`）后，右侧的三波记账投影成两通道交换，
  与左侧的激发数记账一一对应。

  Idea: both artifacts share one bookkeeping structure — an excitation moves between
  channels and the total count is invariant. The right side writes it as three-wave
  photon bookkeeping (`MANLEY.cascade`, invariants `n₁+n₃`, `n₂+n₃`, `n₁−n₂`); the left
  side writes it as an emitter ⇄ mode exchange on the two-dimensional invariant subspace
  (`JC.coupling` is `c·σ_x`, `JC.prob_sum` is the population normalisation). The bridge:
  freezing the second pump (`n₂ = 0`) projects the three-wave bookkeeping onto the
  two-channel exchange that matches the left side's excitation counting.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

namespace ChemRelation

/-- 两通道激发账本：通道 1 为发射体，通道 2 为腔模。 / Two-channel excitation ledger:
    channel 1 is the emitter, channel 2 the cavity mode. -/
abbrev Exchange : Type := ℤ × ℤ

/-- 一次 `k` 事件交换：通道 1 失去 `k` 个激发，通道 2 得到 `k` 个。
    One exchange of `k` events: channel 1 loses `k` excitations, channel 2 gains `k`. -/
def exchange (k : ℤ) (s : Exchange) : Exchange := (s.1 - k, s.2 + k)

/-- 两通道激发总数 `n_e + n_m`。 / Total excitation count `n_e + n_m`. -/
def exchangeSum (s : Exchange) : ℤ := s.1 + s.2

/-- 把右理论的三波记账冻结在 `n₂ = 0` 后投影到两通道 `(n₁, n₃)`。
    The right theory's three-wave bookkeeping, frozen at `n₂ = 0`, projected onto the two
    channels `(n₁, n₃)`. -/
def twoChannel (k ne nm : ℤ) : Exchange :=
  ((MANLEY.cascade k ne 0 nm).1, (MANLEY.cascade k ne 0 nm).2.2)

/-- 通道 1 的激发占比 `n_e/(n_e+n_m)`：左侧布居的离散对应物。
    The excited fraction `n_e/(n_e+n_m)`, the discrete counterpart of the left side's
    population. -/
def excitedFraction (s : Exchange) : ℝ := (s.1 : ℝ) / ((s.1 : ℝ) + (s.2 : ℝ))

/-- 一次 `k` 事件交换的能量账 `(ω_mode − ω_atom)·k`：共振（`ω_mode = ω_atom`）时为零。
    The energy booked by one exchange of `k` events, `(ω_mode − ω_atom)·k`; it vanishes at
    resonance. -/
def exchangeEnergy (wAtom wMode : ℝ) (k : ℤ) : ℝ := (wMode - wAtom) * (k : ℝ)

end ChemRelation
