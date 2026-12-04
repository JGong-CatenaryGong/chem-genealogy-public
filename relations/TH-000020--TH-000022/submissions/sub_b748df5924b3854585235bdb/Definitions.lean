/-
  ChemRelation — relation-level definitions for the `resultEquivalence`
  exploration between TH-000020 (Quasi-Steady-State Approximation / QSSA,
  namespace `QSSA`) and TH-000022 (Uncompetitive Inhibition, namespace
  `UNCOMP`).

  Both accepted interfaces describe single-site substrate-saturation rate
  laws over the same substrate concentration coordinate.  The relation
  investigated here is the exact, bridge-conditional identity of the two
  rate-law families:

  * the uninhibited QSSA/Michaelis–Menten rate
    `QSSA.Mechanism.qssaRate M S` and the uncompetitive rate at `α = 1`
    coincide for every mechanism and every `S ≥ 0` (bridge B1/B2);
  * every uncompetitive rate with `α > 0` is a QSSA/Michaelis–Menten rate
    after the apparent-parameter reparametrization
    `V_max = V/α`, `K_m = K/α` (bridge B3);
  * for `α > 1` the two rates are strictly separated at every `S > 0`,
    so the equivalence fails outside the bridge slice and the theories are
    observationally distinguishable there.

  The bridge structures below are explicit hypotheses, never axioms.  The
  helper `mechanismOf` is a formal realisation only: it constructs a Lean
  `QSSA.Mechanism` with prescribed positive `(V_max, K_m)`; it is not a
  claim that the constructed rate constants are the physically correct ones
  for an inhibited enzyme.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
  No forbidden proof construct is used.
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

open ChemLean.Kernel

/-- Bridge premise B1 (shared substrate coordinate).  The two interfaces are
compared at the same nonnegative substrate concentration `S`.  Both accepted
interfaces use `S` as a bare real in mol/L; this structure records the
nonnegativity domain used by both rate-law theorems.

桥前提 B1（共享底物坐标）：两个接口在同一非负底物浓度 `S` 上比较；两侧均把
`S` 作为 mol/L 的裸实数使用，本结构记录双方速率律定理共同使用的非负定义域。 -/
structure SharedSubstrate where
  /-- 底物浓度（mol/L）。Substrate concentration (mol/L). -/
  S : ℝ
  /-- 非负性。Nonnegativity. -/
  S_nonneg : 0 ≤ S

/-- Bridge premise B2 (uninhibited parameter match).  At zero inhibitor the
right-hand uncompetitive parameters are identified with the left-hand
mechanism parameters: `V = V_max`, `K = K_m`, `α = 1`.

桥前提 B2（未抑制参数匹配）：零抑制剂时把右端反竞争参数与左端机理参数对应，
`V = V_max`、`K = K_m`、`α = 1`。 -/
structure UninhibitedMatch (M : QSSA.Mechanism) where
  /-- 右端最大速率参数。Right-hand maximum-velocity parameter. -/
  V : ℝ
  /-- 右端 Michaelis 常数参数。Right-hand Michaelis-constant parameter. -/
  K : ℝ
  /-- 右端反竞争因子。Right-hand uncompetitive factor. -/
  alpha : ℝ
  /-- 匹配 `V = V_max`。Match `V = V_max`. -/
  V_eq : V = M.Vmax
  /-- 匹配 `K = K_m`。Match `K = K_m`. -/
  K_eq : K = M.Km
  /-- 零抑制剂 `α = 1`。Zero inhibitor, `α = 1`. -/
  alpha_eq : alpha = 1
  /-- 正最大速率。Positive maximum velocity. -/
  V_pos : 0 < V
  /-- 正 Michaelis 常数。Positive Michaelis constant. -/
  K_pos : 0 < K
  /-- 正反竞争因子。Positive uncompetitive factor. -/
  alpha_pos : 0 < alpha

/-- Bridge premise B3 (apparent-parameter reparametrization).  A left-hand
mechanism whose `V_max` and `K_m` are the apparent parameters `V/α` and
`K/α` of the right-hand uncompetitive law.

桥前提 B3（表观参数重参数化）：左端机理的 `V_max` 与 `K_m` 恰为右端反竞争
速率律的表观参数 `V/α` 与 `K/α`。 -/
structure ApparentParameterMatch (M : QSSA.Mechanism) where
  /-- 右端最大速率参数。Right-hand maximum-velocity parameter. -/
  V : ℝ
  /-- 右端 Michaelis 常数参数。Right-hand Michaelis-constant parameter. -/
  K : ℝ
  /-- 右端反竞争因子。Right-hand uncompetitive factor. -/
  alpha : ℝ
  /-- `α > 0`。`α > 0`. -/
  alpha_pos : 0 < alpha
  /-- `V_max = V/α`。`V_max = V/α`. -/
  Vmax_eq : M.Vmax = V / alpha
  /-- `K_m = K/α`。`K_m = K/α`. -/
  Km_eq : M.Km = K / alpha

/-- A formal QSSA/Michaelis–Menten mechanism with prescribed positive
`V_max = V/α` and `K_m = K/α`.  Concretely
`k₁ = α/K`, `k₋₁ = 0`, `k₂ = 1`, `E_T = V/α`; then
`K_m = (0+1)/(α/K) = K/α` and `V_max = 1·(V/α) = V/α`.

This is a Lean-level existence construction used to show that the
uncompetitive rate family is contained in the QSSA rate family.  It is **not**
a claim that these rate constants are physically realised by any particular
inhibited enzyme.

构造一个形式化的 QSSA/米氏机理，使 `V_max = V/α`、`K_m = K/α`（取
`k₁ = α/K`、`k₋₁ = 0`、`k₂ = 1`、`E_T = V/α`）。该构造仅用于证明反竞争速率族
包含于 QSSA 速率族，**不**声称这些速率常数对应任何真实受抑制酶。 -/
noncomputable def mechanismOf (V K alpha : ℝ) (hV : 0 < V) (hK : 0 < K)
    (hα : 0 < alpha) : QSSA.Mechanism where
  k1 := alpha / K
  k1_pos := div_pos hα hK
  km1 := 0
  km1_nonneg := le_refl 0
  k2 := 1
  k2_pos := one_pos
  ET := V / alpha
  ET_pos := div_pos hV hα

end ChemRelation
