import Proofs

/-!
# ChemRelation — theory document

`conditionalComposition` between TH-000061 (Slater–Condon rules) and TH-000076
(Hellmann–Feynman theorem).

The left endpoint gives the diagonal determinant energy as a sum of one- and
two-electron integrals and its derivative integral form. The right endpoint,
through the exact-state derivative core `expectation_hasDerivAt`, identifies
the derivative of an energy curve with the expectation of the parameter
derivative of the operator. Matching those expectations with the Slater–Condon
matrix elements yields the derivative of a single-determinant energy as the
explicit Slater–Condon derivative sum.
-/

namespace ChemRelation

/-- Bundle of the relation results and the concrete witness. -/
structure Bundle where
  result : ResultStatement
  witness : witnessStatement

/-- All fields are supplied by checked theorems in `Proofs.lean`. -/
def bundle : Bundle :=
  { result := Result
    witness := witness }

/-- Bilingual summary of the relation and its boundary. -/
def theory_summary : String :=
  "在共享的二次量子化矩阵元/参数导数框架内证明 `conditionalComposition`：左端 TH-000061 的" ++
  "`SCOND.me_diag` 把单个占据集 `S` 的行列式能量 `SCOND.me h w S S` 写成 " ++
  "`∑_{i∈S} h_{ii} + ∑_{i∈S}∑_{j∈S, i<j} ⟨ij‖ij⟩`；对参数依赖的积分 `h(t), w(t)`，" ++
  "`scondEnergy_hasDerivAt` 证明能量导数等于使用导数积分 `dh, dw` 的同一 Slater–Condon 矩阵元。" ++
  "右端 TH-000076 的精确态导数核心 `HellmannFeynmanConfiguration.expectation_hasDerivAt` 表明，" ++
  "当参数依赖算符族 `A(λ)` 有参数导数 `dA` 且期望值曲线与能量曲线在邻域一致时，" ++
  "`dE = ⟨ψ|dA|ψ⟩`。组合桥把 `⟨ψ|A(t)|ψ⟩` 与 `scondEnergy h w S t`、`⟨ψ|dA|ψ⟩` 与 " ++
  "`SCOND.me dh dw S S` 对齐，故 `scondHfComposition` 推出行列式能量导数等于用导数积分写出的 " ++
  "Slater–Condon 对角和。见证取一个自旋轨道行列式 `S={0}`、`h(t)_{pq}=t`、`w(t)=0`：" ++
  "能量为 `t`，导数在 `t=0` 为 `1`，导数积分矩阵元为 `1`，标量 HF 算符 `t•I` 的导数期望也是 `1`。" ++
  "该关系只针对单一行列式的对角 Slater–Condon 能量与抽象算符导数期望；" ++
  "不证明多行列式全 CI 哈密顿量由 `SCOND.me` 拼装后的自伴性，也不直接实例化" ++
  "`HellmannFeynmanConfiguration`（其 `translationInvariant` 字段会强制算符族关于参数为常数），" ++
  "而是复用其已证导数核心并显式保留期望匹配桥前提。" ++
  " / A `conditionalComposition` is proved inside the shared second-quantized matrix-element/parameter-" ++
  "derivative framework: the left TH-000061 theorem `SCOND.me_diag` writes the determinant energy " ++
  "`SCOND.me h w S S` as `∑_{i∈S} h_{ii} + ∑_{i∈S}∑_{j∈S, i<j} ⟨ij‖ij⟩`; for parameter-dependent " ++
  "integrals `h(t), w(t)`, `scondEnergy_hasDerivAt` proves that the energy derivative is the same " ++
  "Slater–Condon matrix element built from the derivative integrals `dh, dw`. The right TH-000076 " ++
  "exact-state derivative core `HellmannFeynmanConfiguration.expectation_hasDerivAt` states that when a " ++
  "parameter-dependent operator family `A(λ)` has parameter derivative `dA` and the expectation curve " ++
  "equals the energy curve near the parameter, `dE = ⟨ψ|dA|ψ⟩`. The composition bridge aligns " ++
  "`⟨ψ|A(t)|ψ⟩` with `scondEnergy h w S t` and `⟨ψ|dA|ψ⟩` with `SCOND.me dh dw S S`, so " ++
  "`scondHfComposition` yields that the determinant-energy derivative equals the explicit diagonal " ++
  "Slater–Condon sum of derivative integrals. The witness uses the one-spin-orbital determinant " ++
  "`S={0}`, `h(t)_{pq}=t`, and `w(t)=0`: the energy is `t`, its derivative at `t=0` is `1`, the " ++
  "derivative-integral matrix element is `1`, and the scalar HF operator `t•I` has derivative " ++
  "expectation `1`. The relation addresses only a single determinant's diagonal Slater–Condon energy " ++
  "and an abstract operator-derivative expectation; it does not prove self-adjointness of the full " ++
  "multi-determinant CI Hamiltonian assembled from `SCOND.me`, nor does it directly instantiate " ++
  "`HellmannFeynmanConfiguration` (whose `translationInvariant` field forces the operator family to be " ++
  "constant in the parameter); instead it reuses the proved derivative core with the expectation-matching " ++
  "bridge kept explicit."

end ChemRelation
