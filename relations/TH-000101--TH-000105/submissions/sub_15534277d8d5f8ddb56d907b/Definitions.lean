/-
  Relation between TH-000101 (Kramers–Kronig causal optical-response relations)
  and TH-000105 (Fano discrete–continuum interference lineshape).

  Candidate interface alignments are recorded explicitly below.  The Fano
  profile `F_q(ε) = D^2 (q+ε)^2/(1+ε^2)` is a real, continuum-normalized
  intensity; the Kramers–Kronig interface describes a complex susceptibility
  `χ(ω) = χ'(ω) + i χ''(ω)` with an analytic upper-half-plane continuation,
  a decay condition, and real-frequency conjugate symmetry.  A possible bridge
  must therefore identify one real component of `χ` (or the whole real-frequency
  value of `χ`) with a rescaled Fano profile.  The three predicates below are
  those candidate component identifications; they are hypotheses to be tested,
  not consequences of either accepted artifact.

  关系：TH-000101（Kramers–Kronig 因果光学响应关系）与 TH-000105（Fano 离散态-
  连续谱干涉线型）。

  下文显式记录候选接口对齐。Fano 线型 `F_q(ε)` 是实值、以连续谱归一的强度；
  Kramers–Kronig 接口描述复极化率 `χ(ω)=χ'(ω)+iχ''(ω)`，并带有上半复平面解析
  延拓、衰减条件与实频共轭对称。因而候选桥必须把 `χ` 的某个实部分（或 `χ` 在实频
  处的整体取值）识别为经过非零缩放的 Fano 线型。下面三个谓词正是这些候选分量
  识别；它们是被检验的假设，而不是任一已接受工件的推论。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

namespace ChemRelation

/-- **Candidate bridge A (absorption component).**  With a nonzero real frequency
rescale `lam`, the Fano profile is identified with the Kramers–Kronig absorption
part `χ''`.  This is a candidate interface alignment, not a theorem.

  **候选桥 A（吸收分量）。** 取非零实频率缩放 `lam`，把 Fano 线型识别为
  Kramers–Kronig 吸收部分 `χ''`。这是候选接口对齐，不是定理。 -/
def AbsorptionProfileBridge (D q lam : ℝ) (χ : KKR.Susceptibility) : Prop :=
  ∀ ω : ℝ, χ.chi_im ω = FANO.profile D q (lam * ω)

/-- **Candidate bridge B (dispersion component).**  With a nonzero real frequency
rescale `lam`, the Fano profile is identified with the Kramers–Kronig dispersion
part `χ'`.

  **候选桥 B（色散分量）。** 取非零实频率缩放 `lam`，把 Fano 线型识别为
  Kramers–Kronig 色散部分 `χ'`。 -/
def DispersionProfileBridge (D q lam : ℝ) (χ : KKR.Susceptibility) : Prop :=
  ∀ ω : ℝ, χ.chi_re ω = FANO.profile D q (lam * ω)

/-- **Candidate bridge C (complete real-frequency value).**  With a nonzero real
frequency rescale `lam`, the Fano profile is identified with the full real-frequency
value of the complex susceptibility, `χ(ω) = F_q(lam ω)`.

  **候选桥 C（完整实频值）。** 取非零实频率缩放 `lam`，把 Fano 线型识别为复
  极化率在实频处的整体取值 `χ(ω) = F_q(lam ω)`。 -/
def RealProfileBridge (D q lam : ℝ) (χ : KKR.Susceptibility) : Prop :=
  ∀ ω : ℝ, χ.chi (ω : ℂ) = (FANO.profile D q (lam * ω) : ℂ)

/-- Assemble a susceptibility from a pair of real functions on the real axis,
extending them to the complex plane through the real part.  This is only a
bookkeeping device for concrete witnesses; it is not claimed to be analytic.

  由实轴上的一对实函数构造极化率，通过实部延拓到复平面。这只是具体见证的记账
  工具，不声称其解析。 -/
def ofComponents (f g : ℝ → ℝ) : KKR.Susceptibility where
  chi := fun z => (f z.re : ℂ) + Complex.I * (g z.re : ℂ)
  chi_re := f
  chi_im := g
  chi_ofReal := by
    intro ω
    simp

end ChemRelation
