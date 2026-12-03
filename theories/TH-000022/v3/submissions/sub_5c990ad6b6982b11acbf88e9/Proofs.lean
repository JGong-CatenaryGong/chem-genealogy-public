/-
  Theory TH-000022 — Uncompetitive Inhibition (反竞争性抑制)
  Proof aggregator / 证明聚合模块.

  Re-exports the algebraic core (`Proofs.Basic`), the rapid-equilibrium
  mechanism derivation (`Proofs.Mechanism`) and the concrete witnesses
  (`Proofs.Examples`).  `Statements` imports only this module.

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Proofs.Basic
import Proofs.Mechanism
import Proofs.Examples
