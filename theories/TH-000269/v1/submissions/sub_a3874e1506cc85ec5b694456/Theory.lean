import Statements

/-!
# Gamow α-decay Coulomb-barrier exponent (TH-000269)

Formalization of the Gamow alpha-decay Coulomb-barrier WKB model:

* `AGamow.gamow_action_eq_closed_form` — primary theorem: the barrier-integral definition of the
  Gamow action equals the closed-form WKB exponent factor
  `(κ/ħ)√(2μ/E)[arccos √δ − √(δ(1−δ))]`;
* `AGamow.gamow_barrier_integral` — exact evaluation of the Coulomb-barrier integral
  `∫_R^{κ/E} √(κ/r − E) dr`;
* `AGamow.gamowBracket_tendsto_pi_div_two` — the shape factor tends to `π/2` as `δ → 0⁺`;
* `AGamow.gamow_asymptotic_exponent_eq` — the asymptotic exponent equals `√(E_G/E)`;
* `AGamow.gamow_leading_exponent_limit` — conditional WKB consequence for `-ln T`;
* `AGamow.gamow_action_pos`, `AGamow.gamowBracket_pos`, `AGamow.gamowBracket_lt_pi_div_two` —
  strict-positivity and boundedness checks (non-triviality witnesses).
-/
