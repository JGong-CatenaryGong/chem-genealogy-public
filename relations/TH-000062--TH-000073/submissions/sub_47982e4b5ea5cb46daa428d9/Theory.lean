/-
  ChemRelation — Theory.lean
  Root module of the relation artifact.

  【中文】关系：TH-000062 Mulliken布居分析 × TH-000073 Kohn–Sham密度泛函理论。
  候选空间是有限实 LCAO 表示下的 Kohn–Sham 密度。主结果 `ChemRelation.Result`
  证明 Mulliken 总布居等于右端密度的布居泛函值（总电子数），并把每个
  Mulliken 基函数布居识别为右端密度的一个基函数分片的布居；
  边界引理 `ChemRelation.basisRotation_distinguishes` 证明逐基函数/逐原子
  布居依赖基组，不能由密度唯一决定。未使用 `sorry`、`admit`、自定义公理，
  也未全量 `import Mathlib`。

  【English】Relation: TH-000062 Mulliken Population Analysis × TH-000073
  Kohn–Sham Density-Functional Theory.  The candidate space is a Kohn–Sham density
  in a finite real LCAO representation.  The main result `ChemRelation.Result` proves
  that the Mulliken total population equals the population-functional value of the
  right density (the total electron number), and identifies each Mulliken
  basis-function population with the population of one basis-resolved piece of the
  right density.  The boundary lemma `ChemRelation.basisRotation_distinguishes` proves
  that per-basis/per-atom populations depend on the basis and are not uniquely
  determined by the density.  No `sorry`, `admit` or custom axiom is used, and there
  is no full `import Mathlib`.
-/
import Statements
