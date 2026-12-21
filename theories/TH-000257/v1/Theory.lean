import Definitions
import Statements
import Proofs

/-!
# Second-order reduced density matrix (2-RDM) (TH-000257, RDM2)

This artifact formalizes the spin-free real-space 2-RDM of the theory card in
an abstract product configuration space `(X × X) × Y`, where the first factor
carries the two distinguished electron coordinates and `Y` represents the
remaining `N - 2` electrons.

The 2-RDM kernel is defined by integrating out the remaining coordinates,

`γ₂(r₁,r₂,r₁',r₂') = N(N-1) ∫ Ψ*(r₁',r₂',y) Ψ(r₁,r₂,y) dy`,

its diagonal is the pair density, and the first-order reduced density matrix
is the contraction over the second coordinate.  The main theorem
`RDM2.pairDensity_trace` proves the trace normalization

`∫∫ γ₂(r₁,r₂) dr₁dr₂ = N(N-1)`

from the L²-normalization of `Ψ`, using Fubini's theorem.  The auxiliary
theorems prove positivity of the pair density, the Pauli hole
`γ₂(r,r) = 0` for pair-exchange antisymmetric wavefunctions, exchange
symmetry and Hermiticity of the kernel, and the electron-number sum rule
`∫ γ₁(r,r) dr = N`.

For a finite, not necessarily orthonormal, one-particle basis `χ` of
`EuclideanSpace ℂ (Fin n)`, the module defines the overlap matrix `S`, the
dual basis `χ̃^μ` (by the Riesz representation of the algebraic dual basis,
equivalently the `S⁻¹`-combination), and the tensor-product bases
`χ_μ ⊗ χ_ν` and `χ̃^μ ⊗ χ̃^ν`.  The theorem
`RDM2.twoRDM_basis_expansion` proves the finite-basis contraction formula

`G = ∑_{μνλκ} ⟨χ_μ ⊗ χ_ν, G (χ_λ ⊗ χ_κ)⟩ |χ̃^μ ⊗ χ̃^ν⟩⟨χ̃^λ ⊗ χ̃^κ|`.

The artifact does not require the basis to be orthonormal or complete in the
full one-particle space; it works in the finite-dimensional span of the given
basis.  The linearly dependent case (pseudoinverse or removal of redundant
functions) is not formalized.  No numerical lengths or energies are assigned,
so the atomic-unit convention (`RDM2.atomicUnitsConvention`, bohr and
hartree) is recorded but not used in numerical evaluations.

中文摘要：本工件在抽象乘积配置空间 `(X × X) × Y` 上形式化无自旋实空间
二阶约化密度矩阵：通过对余下电子坐标积分定义 2-RDM 核，对角元为电子对
密度，一阶约化密度矩阵由对第二个坐标的收缩得到。主定理
`RDM2.pairDensity_trace` 由 L² 归一化与 Fubini 定理证明
`∫∫ γ₂ = N(N-1)`。辅助定理证明电子对密度非负、交换反对称波函数的
Pauli 空穴 `γ₂(r,r)=0`、核的交换对称性与 Hermite 性，以及
`∫ γ₁(r,r) dr = N`。对有限（不要求正交或完备的）单粒子基 `χ`，定义了
重叠矩阵 `S`、对偶基 `χ̃^μ` 与张量积基，并通过
`RDM2.twoRDM_basis_expansion` 证明有限基收缩公式。工件不处理线性相关基
（伪逆或删去冗余函数），也不赋予数值长度或能量；原子单位约定
（bohr 与 hartree）由 `RDM2.atomicUnitsConvention` 记录。
-/
