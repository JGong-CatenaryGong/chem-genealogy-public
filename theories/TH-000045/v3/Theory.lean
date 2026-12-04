import Statements
import Proofs

namespace BET

open ChemLean.Kernel

noncomputable section

/-- 入口重述：在同一组正性假设下同时给出等温式–线性化等价与参数反解。
Entry-point restatement: under one set of positivity hypotheses it gives both the
isotherm--linearization equivalence and the parameter recovery. -/
theorem bet_adsorption_isotherm {Vm C : ℝ} (hVm : 0 < Vm) (hC : 0 < C)
    (V : ℝ → ℝ) :
    (SatisfiesBET Vm C V ↔ SatisfiesLinearizedBET Vm C V) ∧
      Vm = 1 / (betSlope Vm C + betIntercept Vm C) ∧
      C = 1 + betSlope Vm C / betIntercept Vm C :=
  ⟨bet_isotherm_iff_linearized hVm hC V, bet_recover_parameters hVm hC⟩

end

end BET
