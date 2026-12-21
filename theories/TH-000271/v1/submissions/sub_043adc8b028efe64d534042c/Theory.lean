import Definitions
import Statements
import Proofs

/-!
# Onsager Reciprocal Symmetry and Entropy-Production Positivity, TH-000271

This artifact separates two restrictions on a finite real phenomenological
matrix.  The reciprocity premise `L.IsSymm` records the result of microscopic
reversibility and equilibrium-fluctuation regression.  Independently, the
second-law premise `0 ≤ entropyProduction L X` for every real force vector proves
that `(L + Lᵀ)/2` is positive semidefinite.  The proof uses the exact equality
between the quadratic forms of `L` and its symmetric part; it does not derive
reciprocity from positivity.

The matrix `positiveNonsymmetricMatrix` is a concrete counterexample to any
converse inference: its entropy production is nonnegative and its symmetric
part is positive semidefinite, but it is not symmetric.  `DimensionalPairing`
and the shared kernel unit records express `J K⁻¹ s⁻¹` and componentwise units.
No nonlinear response, magnetic-field, Coriolis, odd-variable, or nonconjugate
parameterization result is claimed.

本工件区分有限实唯象矩阵受到的两类限制。倒易前提 `L.IsSymm` 记录微观可逆性与平衡涨落回归
给出的结果；独立地，对所有实力向量的第二定律前提 `0 ≤ entropyProduction L X` 证明
`(L + Lᵀ)/2` 半正定。证明使用 `L` 与其对称部分二次型完全相等这一恒等式，并不由非负性
推导倒易性。

矩阵 `positiveNonsymmetricMatrix` 是反向推断的具体反例：其熵产生非负、对称部分半正定，
但矩阵本身不对称。`DimensionalPairing` 与共享 kernel 单位记录表达 `J K⁻¹ s⁻¹` 和逐分量单位。
本工件不声称非线性响应、磁场、Coriolis 耦合、奇变量或非共轭参数化方面的结论。
-/
