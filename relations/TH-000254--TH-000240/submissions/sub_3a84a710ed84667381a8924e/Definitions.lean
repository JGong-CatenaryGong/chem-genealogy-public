/-
  Definitions for the relation between TH-000254 (AIEMORPH) and TH-000240
  (FRENKEL2).  The right monomer rate is the left reference radiative rate,
  and the right parallel bright `+` rate is the left aggregated radiative rate.
  A single external nonradiative rate is shared by the two environments.

  TH-000254（AIEMORPH）与 TH-000240（FRENKEL2）关系的定义。右侧单体速率作为
  左侧参考辐射速率，右侧平行亮 `+` 态速率作为左侧聚集辐射速率；两个环境共享
  一个外生非辐射速率。
-/
import Proofs.LeftInterface
import Proofs.RightInterface

noncomputable section

namespace ChemRelation

/-- Canonical left radiative-rate family on a one-element morphology type.
At `ref` it is the right monomer rate; at `agg` it is the right parallel bright
`+` rate. / 单元素形态类型上的规范左侧辐射速率族：`ref` 取右侧单体速率，
`agg` 取右侧平行亮 `+` 态速率。 -/
def parallelBrightKr (kappa : ℝ) (mu : FRENKEL2.Dipole) :
    Unit → AIEMORPH.Env → ℝ :=
  fun _ s =>
    match s with
    | AIEMORPH.Env.ref => FRENKEL2.monomerRate kappa mu
    | AIEMORPH.Env.agg =>
        FRENKEL2.radiativeRate kappa (FRENKEL2.muPlus mu mu)

/-- The same total nonradiative rate `n` in the reference and aggregated
environments. / 参考与聚集环境共享同一个总非辐射速率 `n`。 -/
def sharedKnr (n : ℝ) : Unit → AIEMORPH.Env → ℝ :=
  fun _ _ => n

/-- **Explicit bridge premise.**  The Frenkel proportionality constant and the
monomer squared dipole are strictly positive, as required for a genuinely
bright channel, and the shared total nonradiative rate is strictly positive.
The rate mapping itself is fixed by `parallelBrightKr` and `sharedKnr`.

**显式桥前提。** Frenkel 比例常数与单体偶极平方严格为正（保证真正的亮通道），
共享总非辐射速率也严格为正。速率映射本身由 `parallelBrightKr` 与 `sharedKnr`
固定。 -/
def bridgePremise (kappa : ℝ) (mu : FRENKEL2.Dipole) (n : ℝ) : Prop :=
  0 < kappa ∧ 0 < FRENKEL2.dipoleNormSq mu ∧ 0 < n

/-- Proposition packaged by the primary relation theorem.  The first conjunct
transfers the right bright-rate doubling to the left response.  The next two
conjuncts are the strict response and discriminant signs obtained from the
left criterion.  The final two conjuncts record that the parallel dark channel
vanishes and therefore cannot satisfy strict radiative-rate positivity.

主关系定理打包的命题。第一项把右侧亮通道速率加倍迁移到左侧响应；随后两项是由
左侧判据得到的严格响应符号与判别式符号；最后两项记录平行暗通道为零，因而不能
满足辐射速率严格正性。 -/
def ResultStatement (kappa : ℝ) (mu : FRENKEL2.Dipole) (n : ℝ) : Prop :=
  (AIEMORPH.responseAt (parallelBrightKr kappa mu) (sharedKnr n) () =
      AIEMORPH.delta (2 * FRENKEL2.monomerRate kappa mu) n
        (FRENKEL2.monomerRate kappa mu) n) ∧
  (0 < AIEMORPH.responseAt (parallelBrightKr kappa mu) (sharedKnr n) ()) ∧
  (0 < AIEMORPH.discriminantAt (parallelBrightKr kappa mu) (sharedKnr n) ()) ∧
  (FRENKEL2.radiativeRate kappa (FRENKEL2.muMinus mu mu) = 0) ∧
  (¬ 0 < FRENKEL2.radiativeRate kappa (FRENKEL2.muMinus mu mu))

end ChemRelation
