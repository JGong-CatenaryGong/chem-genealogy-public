import Proofs.Entropy
import Proofs.RaoultLaw
import Proofs.Mixing
import Proofs.Checks

/-!
# 证明汇总 / Aggregator of the proof modules

【中文】本模块汇总各证明模块，供 `Statements.lean` 陈述层引用：
* `Proofs.Entropy`：概率向量的 `∑ x_i ln x_i ≤ 0` 与严格版本、`∑ n_i ln x_i` 的对应结论、
  混合熵/混合 Gibbs 自由能的符号与严格性、退化情形；
* `Proofs.RaoultLaw`：Raoult 定律的显式推导（`ln` 单射）、化学势的严格单调性与
  `x → 0⁺` 的 `-∞` 极限；
* `Proofs.Mixing`：混合热力学的显式（结构无关）形式及其严格版本；
* `Proofs.Checks`：具体数值见证、退化情形与 `x_i > 0` 假设必要性的反例。

[English] This module aggregates the proof modules for the statement layer `Statements.lean`:
* `Proofs.Entropy`: `∑ x_i ln x_i ≤ 0` for probability vectors and its strict version, the
  transfer to `∑ n_i ln x_i`, signs and strictness of the entropy/Gibbs energy of mixing, and
  the degenerate case;
* `Proofs.RaoultLaw`: the explicit derivation of Raoult's law (injectivity of `ln`), strict
  monotonicity of the chemical potential, and its `-∞` limit as `x → 0⁺`;
* `Proofs.Mixing`: structure-free explicit forms of the mixing laws and their strict versions;
* `Proofs.Checks`: concrete numeric witnesses, the degenerate case, and a counterexample
  showing that the hypothesis `x_i > 0` cannot be dropped.
-/
