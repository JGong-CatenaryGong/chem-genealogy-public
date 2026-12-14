/-
  ChemLean.DWF — Debye–Waller Thermal Diffraction Attenuation
  Aggregator of the proof modules.

  【中文】本模块按依赖顺序汇总证明模块，供陈述层 `Statements.lean` 引用：
  * `Proofs.Characteristic`：Gaussian 特征函数、平均振幅分解、协方差导出与二阶矩；
  * `Proofs.Intensity`：相干强度衰减主恒等式与强度因子的正性/上界/严格性；
  * `Proofs.Isotropic`：各向同性分支（$U=s\,\mathbf 1$、$\langle u_\parallel^2\rangle$）
    与 $\mathrm{cm^{-1}}\to\mathrm{m^{-1}}$ 单位换算；
  * `Proofs.Checks`：$\mathbf q=0$、标准 Gaussian 等具体实例与非平凡性检查。

  [English] This module aggregates the proof modules in dependency order for the statement layer
  `Statements.lean`:
  * `Proofs.Characteristic`: the Gaussian characteristic function, the mean-amplitude
    factorization, the exported covariance and the second moment;
  * `Proofs.Intensity`: the primary coherent-intensity attenuation identity and positivity,
    upper bound and strictness of the intensity factor;
  * `Proofs.Isotropic`: the isotropic branch ($U=s\,\mathbf 1$,
    $\langle u_\parallel^2\rangle$) and the $\mathrm{cm^{-1}}\to\mathrm{m^{-1}}$ unit conversion;
  * `Proofs.Checks`: concrete instances ($\mathbf q=0$, the standard Gaussian) and
    non-triviality checks.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide` or `unsafe`.
-/
import Proofs.Characteristic
import Proofs.Intensity
import Proofs.Isotropic
import Proofs.Checks
