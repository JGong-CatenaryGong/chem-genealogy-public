import Proofs

/-!
# FIRSTORDER — theory document
-/

set_option linter.defProp false

namespace FIRSTORDER

/-- Aggregated bundle of proved claims. -/
structure Bundle where
  ode : ∀ C0 k : ℝ, odeStatement C0 k
  log_law : ∀ C0 k : ℝ, logLawStatement C0 k
  half_life_shift : ∀ C0 k : ℝ, halfLifeShiftStatement C0 k
  universality : ∀ k : ℝ, halfLifeUniversalityStatement k
  uniqueness : ∀ C0 k : ℝ, uniquenessStatement C0 k
  mean_residence : ∀ k : ℝ, meanResidenceStatement k

theorem composed_bundle : Bundle :=
  { ode := ode_statement
    log_law := log_law_statement
    half_life_shift := half_life_shift_statement
    universality := half_life_universality_statement
    uniqueness := uniqueness_statement
    mean_residence := mean_residence_statement }

def theory_summary : String :=
  "一阶速率方程：C(t) = C₀e^{-kt} 解 dC/dt = -kC 且 C(0) = C₀；ln(C/C₀) = -kt；" ++
  "半衰期 t_{1/2} = ln2/k 与 C₀ 无关，任意起点 t₀ 后 C(t₀+t_{1/2}) = C(t₀)/2；" ++
  "满足同一定律与初值的解唯一；指数停留时间均值为 1/k。 / First-order rate law: C(t) = C₀e^{-kt} " ++
  "solves dC/dt = -kC with C(0) = C₀; ln(C/C₀) = -kt; the half-life t_{1/2} = ln2/k is independent of " ++
  "C₀ and C(t₀+t_{1/2}) = C(t₀)/2 from any start; the solution with the same law and initial value is " ++
  "unique; the mean exponential residence time is 1/k."

end FIRSTORDER
