/-
  Entry module for TH-000199: Finite Continuous-Time Markov Chains and
  Kolmogorov Equations (v1).

  有限连续时间 Markov 链与 Kolmogorov 方程（TH-000199）入口模块。

  Main results:
  * `CTMC.expQ_stochastic`:
      for a rate matrix `Q` and `t ≥ 0`, `expQ t Q` is a row-stochastic matrix.
  * `CTMC.expQ_joint_solution`:
      `P(t) = expQ t Q` satisfies `P(0) = I` and both Kolmogorov equations
      `P'(t) = P(t) Q` and `P'(t) = Q P(t)`.
  * `CTMC.expQ_add`:
      the semigroup law `P(t+s) = P(t)P(s)`.
  * `CTMC.expQ_ode_solution_unique`:
      the solution of the forward Kolmogorov ODE with initial condition `I`
      is unique and equals `expQ t Q`.
  * `CTMC.rowEvolution_hasDerivAt'`:
      a row probability vector evolves as `p(t) = p(0) expQ t Q` and satisfies
      `p'(t) = p(t) Q`.
  * `CTMC.irreducible_stationary_convergence`:
      for irreducible `Q` over a finite nonempty state space, there is a unique
      strictly positive stationary distribution `π` with `π Q = 0`, and
      `expQ t Q i j → π j` as `t → ∞`.
  * `CTMC.irreducible_stationary_exists`, `CTMC.irreducible_stationary_unique`,
    `CTMC.irreducible_stationary_pos`, `CTMC.irreducible_expQ_tendsto`:
      component corollaries of the irreducible stationary convergence theorem.
-/
import Statements
import Proofs
