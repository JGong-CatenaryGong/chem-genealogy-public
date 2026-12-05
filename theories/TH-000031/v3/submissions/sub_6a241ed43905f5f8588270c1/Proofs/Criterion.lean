/-
  Theory TH-000031 — Internal Conversion versus Intersystem Crossing
  内转换与系间窜越 / Proofs/Criterion.lean — 核心速率比较引理
  Core rate-comparison lemma

  【中文】本模块把核心指数比较引理实例化到卡片双通道模型，得到对数比值形式的
  实质判据 `kIC_lt_kISC_iff_logRatio`：
  $k_{IC}<k_{ISC}$ 当且仅当
  $B_S(x)-B_I(x)<(k_BT)\ln\!\big(\mathrm{HSO}^2A_S/A_I\big)$。
  面向卡片的阈值形式与等价形式在 `Statements.lean` 中给出。

  [English] This module instantiates the core exponential comparison lemma at the
  card's two-channel model, yielding the substantive log-ratio criterion
  `kIC_lt_kISC_iff_logRatio`:
  $k_{IC}<k_{ISC}$ if and only if
  $B_S(x)-B_I(x)<(k_BT)\ln\!\big(\mathrm{HSO}^2A_S/A_I\big)$.
  The card-facing threshold form and equivalent forms are given in `Statements.lean`.
-/
import Proofs.Core

namespace ICvsISC
namespace TwoChannelModel

/-- 【中文】对数比值形式的判据：$k_{IC}<k_{ISC}$ 当且仅当
$$B_S(x)-B_I(x)<(k_BT)\ln\frac{\mathrm{HSO}^2A_S}{A_I}.$$
这是核心指数比较引理在卡片两个速率常数上的直接实例化；注意左端是
$B_S-B_I$（即势垒降低量 $B_I-B_S$ 的相反数）。

[English] Criterion in log-ratio form: $k_{IC}<k_{ISC}$ if and only if
$$B_S(x)-B_I(x)<(k_BT)\ln\frac{\mathrm{HSO}^2A_S}{A_I}.$$
This is the direct instantiation of the core exponential comparison lemma at the card's
two rate constants; note that the left-hand side is $B_S-B_I$ (the negative of the
barrier reduction $B_I-B_S$). -/
theorem kIC_lt_kISC_iff_logRatio (M : TwoChannelModel) (x : ℝ) :
    M.kIC x < M.kISC x ↔
      M.barrierISC x - M.barrierIC x <
        M.k_B * M.T * Real.log ((M.HSO ^ 2 * M.A_S) / M.A_I) := by
  rw [kIC_eq, kISC_eq]
  exact exp_neg_div_lt_iff M.A_I_pos (mul_pos (pow_pos M.HSO_pos 2) M.A_S_pos)
    (mul_pos M.k_B_pos M.T_pos)

end TwoChannelModel
end ICvsISC
