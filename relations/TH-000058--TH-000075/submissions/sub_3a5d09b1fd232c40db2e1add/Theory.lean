/-
  Relation artifact — TH-000058 (BASIS) × TH-000075 (PESStat), entry module.

  关系工件 —— TH-000058（BASIS）× TH-000075（PESStat），入口模块。

  【中文】本包在“单模二次势能面模型 ↔ 一维 Gaussian 原初”的候选空间内，证明左侧基组理论
  与右侧势能面驻点分类理论之间的条件组合关系：左侧 Gaussian 指数的正性假设（解析可积性
  的假设）经显式桥前提 `ChemRelation.bridgePremise` 合成右侧的正定性、局部极小点与实谐振
  频率；零指数与负指数分别是右侧的零模（两类皆不成立）与虚频率（非极小点）边界；1s Slater
  轨道不在指数解码的像中（可区分性）。主声明为 `ChemRelation.Result`。

  [English] Within the candidate space "one-mode quadratic potential-energy-surface model ↔
  one-dimensional Gaussian primitive", this package proves a conditional composition between
  the left basis-set theory and the right stationary-point classification theory: the
  positivity hypothesis of the left Gaussian exponent (the hypothesis of analytic
  integrability) composes, through the explicit bridge premise
  `ChemRelation.bridgePremise`, into right-hand positive definiteness, a local minimum and a
  real harmonic frequency; the zero and negative exponents are respectively the right-hand
  zero mode (neither class) and the imaginary-frequency regime (not a minimum); the 1s Slater
  orbital is not in the image of the exponential decoding (distinguishability). The main
  declaration is `ChemRelation.Result`.

  Module layout / 模块结构:
  * `Proofs.LeftInterface` / `Proofs.RightInterface` — verbatim interface copies of the two
    accepted endpoints (`BASIS` / `PESStat`);
  * `Definitions` — the symbol map, the decoding map, the bridged model and the explicit
    bridge premise `ChemRelation.bridgePremise`;
  * `Proofs` — the technical lemmas;
  * `Statements` — `ChemRelation.Result`, the compatibility-boundary and exclusion lemmas and
    the concrete witnesses.

  Toolchain: leanprover/lean4:v4.36.0 (Mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Proofs
import Statements
