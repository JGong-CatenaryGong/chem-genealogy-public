/-
  ChemRelation — relation-level definitions for the exploration of the relation
  between

  * TH-000088 "Thomas–Reiche–Kuhn Oscillator-Strength Sum Rule" (namespace
    `TRK`, version 3), interface copy `Proofs/LeftInterface.lean`, and
  * TH-000096 "Fluorescence Phasor Universal Semicircle" (namespace
    `PHASOR`, version 3), interface copy `Proofs/RightInterface.lean`.

  ## What is compared / 比较对象

  The left card states the Thomas–Reiche–Kuhn sum rule
  $\sum_m f_{mn}=1$ for oscillator strengths
  $f_{mn}=2m_e(E_m-E_n)|x_{mn}|^2/\hbar^2$, under the explicit
  `TRK.CanonicalCommutator` hypothesis.  The right card states that a
  single-exponential fluorescence decay has the phasor
  $g=1/(1+(\omega\tau)^2)$, $s=\omega\tau/(1+(\omega\tau)^2)$ on the
  universal semicircle, and that a finite nonnegative normalized mixture of
  such phasors lies in the convex hull and in the closed disk
  `PHASOR.phasorDisk`.

  Neither card contains the other's parameters.  The only relation explored
  here is the following *conditional composition*: at a ground state `n0`
  (so that every $E_k-E_{n0}\ge 0$), the oscillator strengths $f_{k n0}$ are
  nonnegative weights that sum to one by the left card; if each labelled
  channel is further assigned a single-exponential phasor with a positive
  lifetime and a common nonnegative modulation frequency, then the
  oscillator-strength-weighted phasor lies in the universal disk by the
  right card's mixture theorem.  The bridge is carried explicitly by
  `OscillatorPhasorBridge`; it is never a global axiom.

  ## What is not claimed / 不声称的内容

  The identification of ground-state *absorption* oscillator strengths with
  *fluorescence intensity fractions* is a modelling choice, not a physical
  law, and is not established by either card.  No unconditional implication,
  model equivalence or result equivalence is claimed.  In particular, for an
  excited state `n != n0` the oscillator strengths can be negative, so the
  right card's nonnegative-mixture hypothesis fails; the boundary lemmas in
  `Proofs.lean` exhibit this concretely.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- Ground-state oscillator-strength weight (Chinese): the left card's
oscillator strength $f_{k n_0}$ out of the designated ground state $n_0$.
基态振子强度权重：左端卡片中从指定基态 $n_0$ 到末态 $k$ 的振子强度
$f_{k n_0}$。 -/
noncomputable def oscillatorWeight {N : ℕ} (me hbarSq : ℝ) (E : Fin N → ℝ)
    (x : Fin N → Fin N → ℝ) (n0 : Fin N) (k : Fin N) : ℝ :=
  TRK.oscillatorStrength me hbarSq E x k n0

/-- Explicit bridge `OscillatorPhasorBridge` (Chinese): carries every premise
needed to compose the two cards.

* `n0` is the designated ground state and `ground_le` states $E_{n_0}\le E_k$
  for every final state $k$; this is what makes the oscillator strengths
  $f_{k n_0}$ nonnegative.
* `canonical` is the left card's explicit `TRK.CanonicalCommutator`
  hypothesis at `n0`, from which the sum rule $\sum_k f_{k n_0}=1$ follows.
* `me_pos` and `hbarSq_pos` make the normalisation and the sign of the
  oscillator strengths meaningful.
* `w` is the weight family, `weight_eq` records the bridge identification
  $w_k=f_{k n_0}$.
* `component` is the phasor family, `component_eq` records the bridge
  identification $p_k=\text{singlePhasor}(\tau_k,\omega)$.
* `tau_pos` and `omega_nonneg` are the right card's positivity and sign
  conventions for the single-exponential phasor.

The bridge fields are ordinary structure fields, so every theorem that uses
the bridge has them as explicit hypotheses.  They are never global axioms.

显式桥 `OscillatorPhasorBridge`：承载组合两张卡片所需的全部前提。

* `n0` 是指定基态，`ground_le` 声明对所有末态 $k$ 有 $E_{n_0}\le E_k$；
  这保证振子强度 $f_{k n_0}$ 非负。
* `canonical` 是左端卡片在 `n0` 处的显式 `TRK.CanonicalCommutator`
  假设，求和定则 $\sum_k f_{k n_0}=1$ 由它推出。
* `me_pos` 与 `hbarSq_pos` 使归一化与振子强度的符号有意义。
* `w` 是权重族，`weight_eq` 记录桥识别 $w_k=f_{k n_0}$。
* `component` 是相量族，`component_eq` 记录桥识别
  $p_k=\text{singlePhasor}(\tau_k,\omega)$。
* `tau_pos` 与 `omega_nonneg` 是右端卡片对单指数相量的正性与符号约定。

桥前提都是普通结构字段；使用桥的定理把它们作为显式假设，绝不作为全局公理。 -/
structure OscillatorPhasorBridge where
  /-- Number of states in the finite basis. / 有限基的态数。 -/
  N : ℕ
  /-- Electron mass parameter $m_e$. / 电子质量参数 $m_e$。 -/
  me : ℝ
  /-- Squared reduced Planck constant parameter $\hbar^2$. / 约化普朗克常数平方参数 $\hbar^2$。 -/
  hbarSq : ℝ
  /-- $m_e>0$. / $m_e>0$。 -/
  me_pos : 0 < me
  /-- $\hbar^2>0$. / $\hbar^2>0$。 -/
  hbarSq_pos : 0 < hbarSq
  /-- Energy levels. / 能级。 -/
  E : Fin N → ℝ
  /-- Position matrix elements. / 位置矩阵元。 -/
  x : Fin N → Fin N → ℝ
  /-- Designated ground state. / 指定基态。 -/
  n0 : Fin N
  /-- Ground-state hypothesis $E_{n_0}\le E_k$ for every $k$. / 基态假设：对所有 $k$ 有 $E_{n_0}\le E_k$。 -/
  ground_le : ∀ k, E n0 ≤ E k
  /-- The left card's canonical double-commutator hypothesis at `n0`. / 左端卡片在 `n0` 处的正则双对易子假设。 -/
  canonical : TRK.CanonicalCommutator me hbarSq E x n0
  /-- Lifetime of each labelled channel. / 各标记通道的寿命。 -/
  τ : Fin N → ℝ
  /-- Every lifetime is strictly positive. / 每个寿命严格为正。 -/
  τ_pos : ∀ k, 0 < τ k
  /-- Common modulation angular frequency. / 公共调制角频率。 -/
  ω : ℝ
  /-- The modulation angular frequency is nonnegative. / 调制角频率非负。 -/
  ω_nonneg : 0 ≤ ω
  /-- Bonded weight family. / 桥接的权重族。 -/
  w : Fin N → ℝ
  /-- Bonded phasor family. / 桥接的相量族。 -/
  component : Fin N → PHASOR.Phasor
  /-- Bridge identification $w_k=f_{k n_0}$. / 桥识别 $w_k=f_{k n_0}$。 -/
  weight_eq : ∀ k, w k = TRK.oscillatorStrength me hbarSq E x k n0
  /-- Bridge identification $p_k=\text{singlePhasor}(\tau_k,\omega)$. / 桥识别 $p_k=\text{singlePhasor}(\tau_k,\omega)$。 -/
  component_eq : ∀ k, component k = PHASOR.singlePhasor (τ k) ω

/-- The composite phasor of a bridge (Chinese): the right card's finite
nonnegative mixture of the component phasors, with the bridge weights.
桥的复合相量：以桥权重对分量相量作右端卡片的有限非负混合。 -/
noncomputable def bridgePhasor (B : OscillatorPhasorBridge) : PHASOR.Phasor :=
  PHASOR.mixturePhasor B.w B.component

end ChemRelation
