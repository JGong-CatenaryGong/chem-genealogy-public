/-
  `Statements.lean`：关系命题（`Prop` 值定义）与主结果 `ChemRelation.Result`。
  Relation statements as `Prop`-valued definitions, plus the main result
  `ChemRelation.Result`. 证明在 `Proofs.lean` / `Theory.lean`。
-/
import Definitions

noncomputable section

namespace ChemRelation

/-! ## ① 桥接恒等：三波记账冻结一个泵浦即两通道交换 / Bridge identity -/

/-- 冻结 `n₂ = 0` 的三波记账与两通道交换是同一个记账。
    The three-wave bookkeeping frozen at `n₂ = 0` is the two-channel exchange. -/
def twoChannelStatement : Prop :=
  ∀ (k ne nm : ℤ), twoChannel k ne nm = exchange k (ne, nm)

/-- 交换事件确实移动激发，不是把结论写进定义。
    An exchange really moves excitations; the invariant is not definitional. -/
def exchangeMovesStatement : Prop :=
  ∀ (k ne nm : ℤ), k ≠ 0 → exchange k (ne, nm) ≠ (ne, nm)

/-- 右理论的求和不变（`MANLEY.cascade_invariants`）投影到两通道后给出激发总数守恒。
    The right side's sum invariant (`MANLEY.cascade_invariants`), projected onto two
    channels, yields conservation of the total excitation count. -/
def countInvariantStatement : Prop :=
  ∀ (k ne nm : ℤ), exchangeSum (exchange k (ne, nm)) = exchangeSum (ne, nm)

/-- 转移的激发占比正好是 `k/(n_e+n_m)`。
    The transferred excited fraction is exactly `k/(n_e+n_m)`. -/
def fractionShiftStatement : Prop :=
  ∀ (k ne nm : ℤ), ((ne : ℝ) + (nm : ℝ)) ≠ 0 →
    excitedFraction (ne, nm) - excitedFraction (exchange k (ne, nm))
      = (k : ℝ) / ((ne : ℝ) + (nm : ℝ))

/-! ## ② 左理论的对应物 / The left side's counterparts -/

/-- 左理论：布居归一 `P_e + P_g = 1`，即两通道记账的连续形式。
    Left theory: population normalisation `P_e + P_g = 1`, the continuous form of the
    two-channel bookkeeping. -/
def jcPopulationStatement : Prop :=
  ∀ (g : ℝ) (n : ℕ) (t : ℝ), JC.excitedProb g n t + JC.groundProb g n t = 1

/-- 左理论：缀饰态劈裂 `λ₊ − λ₋ = 2ℏg√(n+1)`，即交换的能量尺度。
    Left theory: the dressed-state splitting `λ₊ − λ₋ = 2ℏg√(n+1)`, the energy scale of
    the exchange. -/
def jcSplittingStatement : Prop :=
  ∀ (hbar g : ℝ) (n : ℕ), hbar ≠ 0 → 0 < g →
    JC.spectralSplitting hbar g n = 2 * hbar * g * Real.sqrt ((n : ℝ) + 1)

/-! ## ③ 能量账与前提的载荷 / Energy bookkeeping and the load-bearing premise -/

/-- 共振（`ω_mode = ω_atom`）时交换在能量上是中性的。
    At resonance (`ω_mode = ω_atom`) the exchange is energy-neutral. -/
def energyNeutralityStatement : Prop :=
  ∀ (w : ℝ) (k : ℤ), exchangeEnergy w w k = 0

/-- 失配且确有交换时能量账非零——与右理论「失配使总光强不驻定」同构。
    With mismatch and a real exchange the energy booked is nonzero — the mirror image of
    the right theory's "mismatch makes the total intensity non-stationary". -/
def mismatchEnergyStatement : Prop :=
  ∀ (wAtom wMode : ℝ) (k : ℤ), k ≠ 0 → wAtom ≠ wMode →
    exchangeEnergy wAtom wMode k ≠ 0

/-! ## ④ 主结果 / The main result -/

/-- **主结果**：在 `k > 0`、`n_e + n_m > 0`、`ℏ > 0`、`g > 0` 下，右侧的三波光子记账
    冻结一个泵浦后就是左侧的激发交换，其求和不变给出激发总数守恒、转移占比
    `k/(n_e+n_m)`、左理论的布居归一与 `2ℏg√(n+1)` 劈裂。
    **Main result**: for `k > 0`, `n_e + n_m > 0`, `ℏ > 0`, `g > 0`, the right side's
    three-wave photon bookkeeping with one pump frozen *is* the left side's excitation
    exchange; its sum invariant yields conservation of the total count, the transferred
    fraction `k/(n_e+n_m)`, the left side's population normalisation and the `2ℏg√(n+1)`
    splitting. -/
def Result (k : ℤ) (ne nm : ℤ) (hbar g : ℝ) (n : ℕ) (t : ℝ) : Prop :=
  0 < k → 0 < (ne : ℝ) + (nm : ℝ) → 0 < hbar → 0 < g →
    twoChannel k ne nm = exchange k (ne, nm) ∧
    exchange k (ne, nm) ≠ (ne, nm) ∧
    exchangeSum (exchange k (ne, nm)) = exchangeSum (ne, nm) ∧
    excitedFraction (ne, nm) - excitedFraction (exchange k (ne, nm))
        = (k : ℝ) / ((ne : ℝ) + (nm : ℝ)) ∧
    (JC.excitedProb g n t + JC.groundProb g n t = 1) ∧
    JC.spectralSplitting hbar g n = 2 * hbar * g * Real.sqrt ((n : ℝ) + 1) ∧
    0 < JC.spectralSplitting hbar g n

/-- 具体见证（非空）：`k = 1` 把 `(3,0)` 变成 `(2,1)`，总数仍为 3，占比转移 `1/3`，
    左理论的真空劈裂在 `ℏ = 1, g = 1/2, n = 0` 时为 `1`。
    A concrete, non-empty witness: `k = 1` turns `(3,0)` into `(2,1)`, the count stays 3,
    the fraction shifts by `1/3`, and the left side's vacuum splitting is `1` at
    `ℏ = 1, g = 1/2, n = 0`. -/
def witnessStatement : Prop :=
  twoChannel 1 3 0 = ((2 : ℤ), (1 : ℤ)) ∧
  exchangeSum (exchange 1 ((3 : ℤ), (0 : ℤ))) = 3 ∧
  excitedFraction ((3 : ℤ), (0 : ℤ)) - excitedFraction (exchange 1 ((3 : ℤ), (0 : ℤ)))
      = 1 / 3 ∧
  JC.spectralSplitting 1 (1 / 2) 0 = 1

end ChemRelation
