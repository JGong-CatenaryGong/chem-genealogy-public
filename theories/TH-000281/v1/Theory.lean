import Definitions
import Statements
import Proofs

/-!
# Cahn–Hilliard Spinodal Dispersion and Fastest-Growing Mode (TH-000281)

This artifact formalizes the card's half-gradient-energy dispersion convention
as `growthRate`, proves the exact instability band and the unique positive
fastest-growing wavenumber, and evaluates the peak growth rate.  The main proof
is an ordered-field argument based on factorization and completing the square.

The normal-mode formula is a card-specified interface; this artifact does not
reconstruct the variational derivative or the Fourier calculation from the PDE.
The dimensional interface also exposes the card's printed $\mathrm{J\,m}$
gradient-coefficient label and proves that it differs from the
$\mathrm{J\,m^{-1}}$ dimension required by additive and dispersion consistency.

本工件以 `growthRate` 形式化卡片的半梯度能色散约定，证明精确的失稳区间、
唯一正最快增长波数以及峰值增长率。主证明使用有序域上的因式分解与配方法。

简正模公式是卡片给定的接口；本工件不重新构造从 PDE 出发的变分导数或 Fourier 计算。
量纲接口同时保留卡片印刷的 $\mathrm{J\,m}$ 梯度系数标注，并证明它不同于
加和一致性与色散一致性所要求的 $\mathrm{J\,m^{-1}}$ 量纲。
-/
