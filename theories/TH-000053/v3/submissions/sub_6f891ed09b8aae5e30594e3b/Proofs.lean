import Proofs.Derivation
import Proofs.Properties
import Proofs.Variational
import Proofs.Checks

/-!
  Theory TH-000053 — Hartree–Fock Self-Consistent-Field Theory
  Proofs module / 证明模块汇总.

  【中文】本模块汇总四个证明子模块：
  * `Proofs.Derivation` — Fock 算符 $\hat{f}=\hat{h}+\sum_{j}(\hat{J}_{j}-\hat{K}_{j})$ 的结构代数；
  * `Proofs.Properties` — 本征轨道代数、SCF 迭代与自洽解、桥前提解包；
  * `Proofs.Variational` — HF 能量上界与相关能；
  * `Proofs.Checks` — 二维具体模型与两个变分实例的非空性/非平凡性检验。

  [English] This module aggregates the four proof submodules:
  * `Proofs.Derivation` — structural algebra of the Fock operator
    $\hat{f}=\hat{h}+\sum_{j}(\hat{J}_{j}-\hat{K}_{j})$;
  * `Proofs.Properties` — eigen-orbital algebra, SCF iteration and self-consistent solutions, unpacking of
    the bridge premise;
  * `Proofs.Variational` — the HF energy upper bound and the correlation energy;
  * `Proofs.Checks` — non-vacuity / nontriviality checks via a concrete two-dimensional model and two
    variational instances.
-/
