/-
  ChemLean.DWF — Debye–Waller Thermal Diffraction Attenuation
  Root module of the formalization artifact.

  【中文】本工件形式化理论卡 TH-000212（Debye–Waller 热衍射衰减）v1。

  **模型**：单原子相干衍射模型，原子位移 $\mathbf u$ 服从零均值 Gaussian 分布
  （协方差矩阵 $U=\langle\mathbf u\mathbf u^{T}\rangle$，以 $\mathrm{m^2}$ 计），
  散射矢量 $\mathbf q$ 以 $\mathrm{m^{-1}}$ 计；结构振幅取可乘形式
  $F(\mathbf q,\mathbf u)=F_0(\mathbf q)e^{i\mathbf q\cdot\mathbf u}$，
  其中 $F_0(\mathbf q)$ 为静态结构因子。在 Lean 中位移分布取 Mathlib 的
  `multivariateGaussian 0 U`，$U$ 的半正定性是显式假设（协方差矩阵必然半正定）。

  **主结果**（`ChemLean.DWF.debyeWaller`）：
  * $\langle F(\mathbf q,\mathbf u)\rangle
      =F_0(\mathbf q)\langle e^{i\mathbf q\cdot\mathbf u}\rangle$；
  * $\langle e^{i\mathbf q\cdot\mathbf u}\rangle
      =e^{-\mathbf q^{T}U\mathbf q/2}
      =e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle/2}$；
  * $I_{\mathrm{coh}}(\mathbf q)/I_0(\mathbf q)
      =|\langle F\rangle/F_0|^2=e^{-\mathbf q^{T}U\mathbf q}$（$F_0(\mathbf q)\ne0$）；
  * $0<e^{-\mathbf q^{T}U\mathbf q}\le1$，且 $\mathbf q^{T}U\mathbf q>0$ 时严格小于 $1$。
  各向同性分支（`ChemLean.DWF.debyeWaller_isotropic`）给出
  $\langle(\mathbf q\cdot\mathbf u)^2\rangle=q^2\langle u_\parallel^2\rangle$、
  振幅因子 $e^{-q^2\langle u_\parallel^2\rangle/2}$ 与强度因子
  $e^{-q^2\langle u_\parallel^2\rangle}$（$U=s\,\mathbf 1$ 时 $s=\langle u_\parallel^2\rangle$）。
  由于特征函数是纯相位因子的平均值，衰减只改变强度、不改变由 $F_0(\mathbf q)$ 决定的
  Bragg 峰位。

  **未声称**：非谐/非 Gaussian 无序、非弹性与漫散射贡献、Williamson–Hall 等峰宽模型；
  多原子求和与晶格动力学（声子）的微观推导。详见 `report.json`。

  [English] This artifact formalizes theory card TH-000212 (Debye–Waller thermal diffraction
  attenuation) v1.

  **Model**: the single-atom coherent-diffraction model, with atomic displacement $\mathbf u$
  drawn from a zero-mean Gaussian law (covariance matrix
  $U=\langle\mathbf u\mathbf u^{T}\rangle$ in $\mathrm{m^2}$) and reciprocal scattering vector
  $\mathbf q$ in $\mathrm{m^{-1}}$; the structure amplitude is multiplicative,
  $F(\mathbf q,\mathbf u)=F_0(\mathbf q)e^{i\mathbf q\cdot\mathbf u}$, with $F_0(\mathbf q)$ the
  static structure factor. In Lean the displacement law is Mathlib's
  `multivariateGaussian 0 U`, and positive semidefiniteness of $U$ is an explicit hypothesis
  (automatic for a covariance matrix).

  **Main results** (`ChemLean.DWF.debyeWaller`):
  * $\langle F(\mathbf q,\mathbf u)\rangle
      =F_0(\mathbf q)\langle e^{i\mathbf q\cdot\mathbf u}\rangle$;
  * $\langle e^{i\mathbf q\cdot\mathbf u}\rangle
      =e^{-\mathbf q^{T}U\mathbf q/2}
      =e^{-\langle(\mathbf q\cdot\mathbf u)^2\rangle/2}$;
  * $I_{\mathrm{coh}}(\mathbf q)/I_0(\mathbf q)
      =|\langle F\rangle/F_0|^2=e^{-\mathbf q^{T}U\mathbf q}$ (for $F_0(\mathbf q)\ne0$);
  * $0<e^{-\mathbf q^{T}U\mathbf q}\le1$, strictly below $1$ when
    $\mathbf q^{T}U\mathbf q>0$.
  The isotropic branch (`ChemLean.DWF.debyeWaller_isotropic`) gives
  $\langle(\mathbf q\cdot\mathbf u)^2\rangle=q^2\langle u_\parallel^2\rangle$, the amplitude
  factor $e^{-q^2\langle u_\parallel^2\rangle/2}$ and the intensity factor
  $e^{-q^2\langle u_\parallel^2\rangle}$ (with $s=\langle u_\parallel^2\rangle$ when
  $U=s\,\mathbf 1$). Because the characteristic function averages a pure phase factor, the
  attenuation changes only the intensity and not the Bragg peak positions fixed by
  $F_0(\mathbf q)$.

  **Not claimed**: anharmonic / non-Gaussian disorder, inelastic and diffuse-scattering
  contributions, peak-broadening models such as Williamson–Hall, and a microscopic
  multi-atom / phonon derivation. See `report.json`.

  **Module layout / 模块结构**:
  * `Definitions`: the card's objects (`ChemLean.DWF.quadForm`, `amplitudeFactor`,
    `intensityFactor`, `meanAmplitude`, `coherentIntensityRatio`, `staticIntensity`,
    `coherentIntensity`, `isotropicCovariance`, `parallelVariance`, `invCmScattering`) and their
    elementary algebra;
  * `Proofs.Characteristic`: Gaussian characteristic function, amplitude factorization,
    exported covariance and second moment;
  * `Proofs.Intensity`: the primary coherent-intensity attenuation identity and bounds;
  * `Proofs.Isotropic`: isotropic branch and $\mathrm{cm^{-1}}\to\mathrm{m^{-1}}$ conversion;
  * `Proofs.Checks`: concrete instances ($\mathbf q=0$, standard Gaussian) and non-triviality;
  * `Proofs`: aggregator of the proof modules;
  * `Statements`: the primary theorem `ChemLean.DWF.debyeWaller`, the isotropic branch
    `ChemLean.DWF.debyeWaller_isotropic` and the unit-convention theorem
    `ChemLean.DWF.debyeWaller_invCm`.

  No full `import Mathlib`; no `sorry`, `admit`, custom axiom, `native_decide` or `unsafe`.
-/
import Definitions
import Proofs
import Statements
