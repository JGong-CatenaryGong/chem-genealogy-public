/-
  Potential-energy-surface stationary-point classification (TH-000075), theory
  root.

  The package formalizes the card's classification of stationary points of a
  potential-energy surface by Hessian eigenvalues, in the quadratic
  normal-mode model around a stationary geometry: positive definite Hessian ⇒
  local minimum; nonsingular Hessian with exactly one negative eigenvalue and
  the rest positive ⇒ first-order saddle point (conventional transition state);
  negative eigenvalues ⇒ imaginary harmonic frequencies; zero or additional
  negative modes ⇒ a separate classification; stationarity alone decides
  nothing.  See `Statements.lean` for the primary declaration
  `PESStat.stationaryPointClassification`.

  势能面驻点分类（TH-000075）理论根文件。

  本包形式化卡片用 Hessian 本征值对势能面驻点的分类，采用驻点几何附近的二次
  简正模模型：正定 Hessian ⇒ 局部极小点；非奇异且恰有一个负本征值、其余为正的
  Hessian ⇒ 一阶鞍点（常规过渡态）；负本征值 ⇒ 虚谐振频；零模或更多负模 ⇒ 需
  另行分类；仅有驻点条件不能判定任何东西。主声明见 `Statements.lean` 中的
  `PESStat.stationaryPointClassification`。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Proofs
import Statements
