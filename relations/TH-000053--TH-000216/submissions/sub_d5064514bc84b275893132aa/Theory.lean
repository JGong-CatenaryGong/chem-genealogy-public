/-
Entry module for the TH-000053 v3 ↔ TH-000216 v1 relation package (`ChemRelation`).

Layers:
* `Proofs/LeftInterface.lean`  — read-only copy of TH-000053 v3
  (Hartree–Fock Self-Consistent-Field Theory, `HFSCF`).
* `Proofs/RightInterface.lean` — read-only copy of TH-000216 v1
  (Selected-CI Second-Order Determinant Selection Criterion, `SCI`).
* `Definitions.lean` — bridge vocabulary: the Rayleigh datum `RayleighHFDatum`, its
  `HFSCF.HFRayleigh` realization `rayleighHFRayleigh`, the full-CI coordinate
  operator `ciOperator`, and the concrete `modelSingleDatum`.
* `Statements.lean` — relation theorems (`iInf_rayleigh_span_singleton`,
  `hf_bound_chain`, `hf_bound_via_sci_span`, `inner_ciOperator`,
  `rayleigh_ciOperator`, the `modelSingle` witness) and the packaged
  `ChemRelation.Claim` / `ChemRelation.Result`.
* `Proofs.lean` — non-vacuity corollaries, projections of `Result`, and the
  `#print axioms` audit trail.

本包给出 TH-000053（Hartree–Fock 自洽场理论，HFSCF）与 TH-000216（Selected-CI
二阶行列式选择判据，SCI）之间的**条件组合（conditionalComposition）**结论。

HF 的变分上界 `HFSCF.HFRayleigh.hf_energy_ge_exact : E_exact ≤ E_HF` 在 Rayleigh
桥数据 `D = (E, T, hf)`（`energy = T.rayleighQuotient`、`Eexact = ⨅_{x≠0} R_T(x)`、
`IsDeterminant = {hf}`）下被实现为 `HFSCF.HFRayleigh E`（`rayleighHFRayleigh D`），
并且恰是 SCI 的子空间变分定理 `SCI.variational_selected_subspace_ge_ground` 在一维
子空间 `span ℝ {hf}` 上的实例：`iInf_rayleigh_span_singleton` 证明该子空间上的
Rayleigh 下确界等于 `R_T(hf) = E_HF`。对任何包含 HF 射线的非平凡子空间 `S`，
`SCI.variational_enlargement_le` 与上述等式合成链
`E_exact ≤ E_S ≤ E_HF`（`hf_bound_chain`）。对 `SCI.FullCIModel` 的坐标模型，
`ciOperator` 把全 CI Hamiltonian 实现为 Euclid 空间上的连续线性算子，满足
`⟪v, T v⟫ = quadForm (e v)`、`‖v‖² = dot (e v)`、`R_T(v) = quadForm/dot`
（`inner_ciOperator`、`norm_sq_ciOperator`、`rayleigh_ciOperator`）。

在具体见证 `modelSingleDatum`（`SCI.modelSingle`，$E_P=0, H_{II}=-3, V=2$）上：
`E_exact = -4`、`E_HF = 0`、`correlationEnergy = -4 < 0`，而 `ePT2 = 4/3 > 0`。
HF 的相关能恒非正（`HFSCF.HFRayleigh.correlationEnergy_nonpos`），而 SCI 的二阶估计
可以为正且不是界（`SCI.ePT2_not_a_bound`）；因此候选识别 `E_corr = E_PT2` 被反驳
（`modelSingleDatum_corr_ne_ePT2`），两理论在“相关能/二阶修正”这一量上可严格区分。
-/
import Proofs