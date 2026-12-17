/-
  Helper lemmas for the conditional composition between TH-000234 (RIMCONF)
  and TH-000010 (RACI).

  The main bridge facts proved here are definitional alignments of the two
  rate formulas on finite barriers:

  * `rateConstant_coe_eq_nonradiativeRate`: for a finite barrier `b`, the
    RIMCONF rate constant with `(A, k_B, T)` equals the RACI nonradiative rate
    with the same parameters;
  * `domainRate_eq_raci_of_barrier`: under `AccessBridge`, a RIMCONF domain
    rate equals the RACI nonradiative rate at the bridged real barrier.

  此处证明的主桥事实是有限势垒上两个速率公式的定义性对齐；在
  `AccessBridge` 下，左侧域速率等于右侧在桥接实数势垒处的非辐射速率。
-/
import Definitions

noncomputable section

namespace ChemRelation

/-- On a finite real barrier, the RIMCONF rate constant and the RACI
nonradiative rate are the same explicit expression.

  在有限实数势垒上，RIMCONF 速率常数与 RACI 非辐射速率是同一个显式表达式。 -/
lemma rateConstant_coe_eq_nonradiativeRate (A kB T b : ℝ) :
    RIMCONF.rateConstant A kB T (b : WithTop ℝ) =
      RACI.nonradiativeRate A b kB T := by
  rw [RIMCONF.rateConstant_coe]
  unfold RACI.nonradiativeRate
  rw [neg_div]

/-- The RACI shared-parameter rate is the card's nonradiative rate at the
same barrier.

  RACI 共享参数速率就是卡片非辐射速率在同一势垒处的值。 -/
lemma shared_rate_eq (p : RACI.SharedParams) (b : ℝ) :
    p.rate b = RACI.nonradiativeRate p.Anr b p.kB p.T := rfl

/-- The RACI shared-parameter quantum yield is the card's two-channel yield
at the same barrier.

  RACI 共享参数量子产额就是卡片双通道产额在同一势垒处的值。 -/
lemma shared_yieldAt_eq (p : RACI.SharedParams) (b : ℝ) :
    p.yieldAt b =
      RACI.quantumYield p.kr
        (RACI.nonradiativeRate p.Anr b p.kB p.T) := rfl

/-- Under `AccessBridge`, a left-hand domain rate on a finite bridged barrier
equals the right-hand nonradiative rate.  The left prefactor `A`, Boltzmann
constant `kB`, and temperature `T` are identified with the RACI shared ones by
`B.A_eq`, `B.kB_eq`, and `B.T_eq`.

  在 `AccessBridge` 下，左端在有限桥接势垒上的域速率等于右端非辐射速率；
  左侧 `A`、`kB`、`T` 由 `B.A_eq`、`B.kB_eq`、`B.T_eq` 识别为 RACI 共享参数。 -/
lemma domainRate_eq_raci_of_barrier {Q : Type*}
    (M : RIMCONF.ConfinementModel Q) (A kB T : ℝ)
    (p : RACI.SharedParams) (B : AccessBridge M A kB T p)
    {D : Set Q} {b : ℝ}
    (hD : RIMCONF.domainBarrier M D = (b : WithTop ℝ)) :
    RIMCONF.domainRate M A kB T D =
      RACI.nonradiativeRate p.Anr b p.kB p.T := by
  unfold RIMCONF.domainRate
  rw [hD]
  rw [rateConstant_coe_eq_nonradiativeRate]
  rw [B.A_eq, B.kB_eq, B.T_eq]

end ChemRelation
