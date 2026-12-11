import Proofs.LeftInterface
import Proofs.RightInterface

/-!
# Bridge SB ⟷ FANO: definitions

The left theory (TH-000100, Strickler–Berg) converts a broad absorption band into a
radiative rate through the inverse-cube spectral average
`SB.avgInvCube nu F = (∑ i, F i / (nu i)^3) / ∑ i, F i` of a normalized emission shape
`F` over vibronic components `nu i`.

The right theory (TH-000105, Fano) provides the shape of a band distorted by
discrete–continuum interference: `FANO.profile D q ε = D^2 (q + ε)^2 / (1 + ε^2)` in the
reduced energy `ε = 2 (E - E_r) / Γ`, with an exact zero at `ε = -q`
(`FANO.profile_zero`), a maximum `D^2 (1 + q^2)` at `ε = 1/q`
(`FANO.profile_at_inv`), and the symmetric antiresonance `D^2 ε^2 / (1 + ε^2)` at `q = 0`.

**Bridge premise B1 (Fano-shaped band weights).** The Strickler–Berg shape weights of the
components are the Fano profile evaluated at each component's reduced energy. This is a
modelling choice of the bridge — neither card states it — and it is what makes the two
interfaces comparable at all.

**Bridge premise B2 (a component at the interference zero).** One vibronic component sits
exactly at `ε = -q`, where the Fano profile vanishes. The right theory proves that zero is
exact (`FANO.profile_zero`), so this premise is discharged by the right interface rather
than assumed.

**Bridge premise B3 (nonvanishing surviving weight).** The component that survives carries a
nonzero profile weight; otherwise the left theory's normalized average `SB.avgInvCube` has
a vanishing denominator and its `SB.ShapeWeights` predicate fails.
-/

namespace ChemRelation

open ChemLean.Kernel

/-- Bridge premise B1, as a function: the shape-weight vector of a band whose components sit
at reduced energies `eps` in a Fano profile with parameters `D`, `q`.

桥前提 B1 的函数形式：分量位于约化能量 `eps` 处、Fano 参数为 `D`、`q` 的谱带的形权向量。 -/
noncomputable def fanoShape {N : ℕ} (D q : ℝ) (eps : Fin N → ℝ) : Fin N → ℝ :=
  fun i => FANO.profile D q (eps i)

/-- Bridge premise B2, as a predicate: component `j` sits at the interference zero `ε = -q`.

桥前提 B2 的谓词形式：第 `j` 个分量位于干涉零点 `ε = -q`。 -/
def AtInterferenceZero {N : ℕ} (q : ℝ) (eps : Fin N → ℝ) (j : Fin N) : Prop :=
  eps j = -q

/-- Bridge premise B3, as a predicate: component `j` carries a nonzero Fano weight.

桥前提 B3 的谓词形式：第 `j` 个分量带有非零 Fano 权重。 -/
def NonzeroFanoWeight {N : ℕ} (D q : ℝ) (eps : Fin N → ℝ) (j : Fin N) : Prop :=
  FANO.profile D q (eps j) ≠ 0

/-- The Strickler–Berg inverse-cube average of a Fano-shaped band.

Fano 形谱带的 Strickler–Berg 逆三次方平均。 -/
noncomputable def fanoAvg {N : ℕ} (D q : ℝ) (nu eps : Fin N → ℝ) : ℝ :=
  SB.avgInvCube nu (fanoShape D q eps)

/-- The Strickler–Berg band rate of a Fano-shaped band.

Fano 形谱带的 Strickler–Berg 带速率。 -/
noncomputable def fanoBandRate {N : ℕ} (kappa n gl gu D q : ℝ) (nu eps bandInt : Fin N → ℝ) :
    ℝ :=
  SB.bandRate kappa n gl gu nu (fanoShape D q eps) bandInt

/-- Bridge premise B4, as a predicate: the Fano shape is admissible as a Strickler–Berg shape,
i.e. it satisfies `SB.ShapeWeights`.

桥前提 B4 的谓词形式：Fano 形谱形可作为 Strickler–Berg 谱形，即满足 `SB.ShapeWeights`。 -/
def AdmissibleFanoShape {N : ℕ} (D q : ℝ) (eps : Fin N → ℝ) : Prop :=
  SB.ShapeWeights (fanoShape D q eps)

end ChemRelation
