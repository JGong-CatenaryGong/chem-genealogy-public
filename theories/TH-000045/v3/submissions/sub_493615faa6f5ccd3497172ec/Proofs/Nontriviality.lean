import Proofs.Main
import Mathlib.Tactic.NormNum

namespace BET

open ChemLean.Kernel

noncomputable section

/-- 具体非平凡点：取 $V_m=1$、$C=2$、$x=1/2$，等温值为 $4/3$，线性化值为 $3/4$。
Concrete nonzero point: with $V_m=1$, $C=2$, and $x=1/2$, the isotherm value is $4/3$
and the linearized value is $3/4$. -/
theorem witness_point :
    betIsotherm 1 2 (1 / 2) = 4 / 3 ∧
    linearizedOrdinate (betIsotherm 1 2 (1 / 2)) (1 / 2) = 3 / 4 := by
  constructor
  · norm_num [betIsotherm]
  · calc
      linearizedOrdinate (betIsotherm 1 2 (1 / 2)) (1 / 2)
          = betLinear 1 2 (1 / 2) :=
        bet_linearization (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      _ = 3 / 4 := by norm_num [betLinear, betSlope, betIntercept]

/-- 具体反解：$V_m=1$、$C=2$ 给出 $s=b=1/2$，反解回到 $V_m=1$、$C=2$。
Concrete recovery: $V_m=1$, $C=2$ give $s=b=1/2$, and recovery returns $V_m=1$, $C=2$. -/
theorem witness_recover_values :
    (1 : ℝ) = 1 / (betSlope 1 2 + betIntercept 1 2) ∧
    (2 : ℝ) = 1 + betSlope 1 2 / betIntercept 1 2 :=
  bet_recover_parameters (by norm_num) (by norm_num)

/-- 具体往返：$s=b=1/2$ 反解为 $V_m=1$、$C=2$，再由它们算回同一 $s,b$。
Concrete round trip: $s=b=1/2$ recover $V_m=1$, $C=2$, which reproduce the same $s,b$. -/
theorem witness_roundtrip_values :
    betSlope (recoverVm (1 / 2) (1 / 2)) (recoverC (1 / 2) (1 / 2)) = 1 / 2 ∧
    betIntercept (recoverVm (1 / 2) (1 / 2)) (recoverC (1 / 2) (1 / 2)) = 1 / 2 :=
  bet_slope_intercept_roundtrip (by norm_num) (by norm_num)

/-- 具体重构：由 $s=b=1/2$ 重构的 $V(1/2)$ 等于反解参数下的 BET 值 $4/3$。
Concrete reconstruction: the value $V(1/2)$ reconstructed from $s=b=1/2$ equals
the BET value $4/3$ at the recovered parameters. -/
theorem witness_reconstruct_value :
    betIsotherm (recoverVm (1 / 2) (1 / 2)) (recoverC (1 / 2) (1 / 2)) (1 / 2) = 4 / 3 := by
  rw [← bet_reconstruct (s := 1 / 2) (b := 1 / 2) (x := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [recoverVm, recoverC]

end

end BET
