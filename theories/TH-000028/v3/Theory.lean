/-
  Theory TH-000028 — Förster Resonance Energy Transfer (FRET)
  Root module.

  The artifact formalizes the card's Förster efficiency law
  `E(R) = 1/(1+(R/R₀)^6)` for a positive Förster radius `R₀`, the exact value
  `E(R₀) = 1/2`, and the statement that `R₀` is the unique 50 % transfer
  distance on the physical domain `R ≥ 0`.  It also records the strict decrease
  of the efficiency with distance, its `(0,1]` bounds, and the weak-coupling
  rate reading `E = k_T/(k_T+k_D)` with `k_T = k_D (R₀/R)^6`.

  The weak dipole–dipole coupling, the spectral overlap integral, and the
  orientation factor are absorbed into `R₀`, exactly as the card states;
  coherent and multichromophore effects are outside the scope of this model.
  Kernel-1.0.0 is used for the SI length/dimensionless tags through
  `ChemLean.Kernel.Dimensions`; no FRET-specific kernel interface exists, so
  the FRET functions are local provisional definitions.

  理论卡 TH-000028 —— Förster 共振能量转移（FRET），根模块。

  本工件形式化理论卡的 Förster 效率规律
  `E(R) = 1/(1+(R/R₀)^6)`（正 Förster 半径 `R₀`）、精确值 `E(R₀) = 1/2`，
  以及“`R₀` 是物理定义域 `R ≥ 0` 上唯一 50% 转移距离”的陈述；同时记录效率
  随距离严格下降、取值位于 `(0,1]`，以及弱耦合速率读法
  `E = k_T/(k_T+k_D)`，其中 `k_T = k_D (R₀/R)^6`。

  弱偶极—偶极耦合、光谱重叠积分和取向因子按理论卡吸收进 `R₀`；相干与
  多发色团效应不在本模型范围内。kernel-1.0.0 通过
  `ChemLean.Kernel.Dimensions` 提供 SI 长度/无量纲标签；kernel 没有 FRET
  专用接口，因此 FRET 函数是本地临时定义。
-/
import Definitions
import Proofs
import Statements
