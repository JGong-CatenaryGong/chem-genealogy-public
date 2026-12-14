/-
  ChemRelation — Proofs.lean
  Aggregate proof module.

  【中文】证明模块汇总：
  `Proofs.Composition`（条件组合：定义层与 BP-2L 层，Stokes 位移的解码）→
  `Proofs.Boundary`（排除点、偶极排序、e₀₀ 对比、零偶极、相容性边界）→
  `Proofs.Witnesses`（具体见证的饱和性与厄米性）。

  【English】Import chain: `Proofs.Composition` (the conditional composition and the decoding of
  the Stokes shift) → `Proofs.Boundary` (exclusion point, dipole ordering, e₀₀ contrast, zero
  dipole, compatibility boundary) → `Proofs.Witnesses` (saturation and hermiticity of the
  concrete witnesses).
-/
import Proofs.Composition
import Proofs.Boundary
import Proofs.Witnesses
