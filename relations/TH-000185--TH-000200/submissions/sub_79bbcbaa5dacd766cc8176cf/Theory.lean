/-
  ChemRelation — Theory.lean (entry file)

  【中文】关系包入口：
    左端点  TH-000185 v1  MORSE  （Morse 振子能谱与非谐性能级间距，sub_b0d4d0992e36ced65143bcaf）
    右端点  TH-000200 v1  ROTOR  （刚性转子与转动能谱，sub_13bf053bf9eae693a9813cef）
    关系类型  conditionalComposition（条件组合）
    主声明  `ChemRelation.Result`（Statements.lean）

  内容概要：在共享二原子参数映射（μ := R.reducedMass，r_e := R.re，ħ := R.hbar）下，
  刚性转子的结构字段与 `reducedMass_pos`/`hbar_pos` 证出 MORSE 主定理所需的三个正性前提，
  从而把 `MORSE.Result` 的全部结论迁移到该共享参数；两套能级都是半整数量子数的二次多项式，
  二阶有限差为异号常数且满足精确比值律 (a r_e)² · Δ²_J E = − Δ²_v ε；一阶差是斜率异号的
  仿射序列（Morse 间距递减、转子步长递增）；不存在常数 c 使两套间距序列逐项成比例，
  天真的常数缩放识别被排除。未主张任何模型等价/结果等价，也未引入转动-振动耦合的物理桥前提。

  【English】Relation package entry:
    LEFT   TH-000185 v1  MORSE  (Morse Oscillator Energy Spectrum and Anharmonic
                                Level Spacing, sub_b0d4d0992e36ced65143bcaf)
    RIGHT  TH-000200 v1  ROTOR  (Rigid Rotor and Rotational Energy Spectrum,
                                sub_13bf053bf9eae693a9813cef)
    relation_kind  conditionalComposition
    primary declaration  `ChemRelation.Result` (Statements.lean)

  Summary: under the shared diatomic symbol map (μ := R.reducedMass, r_e := R.re,
  ħ := R.hbar), the rigid-rotor structure and its `reducedMass_pos`/`hbar_pos` discharge
  the three positivity hypotheses required by the MORSE main theorem, transporting all
  conclusions of `MORSE.Result` to the shared parameters; both ladders are quadratic in
  the half-integer quantum number, their second finite differences are constants of
  opposite sign obeying the exact ratio law (a r_e)² · Δ²_J E = − Δ²_v ε; the first
  differences are affine sequences with opposite slopes (Morse spacing decreasing,
  rotor step increasing); no constant c makes the two spacing sequences proportional
  term-by-term, ruling out the naive constant-rescaling identification.  No model or
  result equivalence is claimed, and no physical ro-vibrational coupling bridge premise
  is introduced.
-/
import Statements
import Proofs