/-
  Theory TH-000023 — WH（Williamson–Hall 分析 / Williamson–Hall Analysis）
  Root module of the formalization artifact. / 形式化工件的根模块。

  Theory Card (statement_en): For the Williamson-Hall model with crystallite size D>0, microstrain
  ε, shape factor K>0, wavelength λ_X, and x=sinθ, the normalized peak width is
  y=Kλ_X/D+4εx. Therefore the slope is 4ε and the intercept is Kλ_X/D. The card states this linear
  decomposition under the assumptions of a single-phase sample, isotropic strain, and negligible
  instrumental broadening; it does not claim that every diffraction profile follows the same line.

  理论卡（statement_zh）：对 Williamson–Hall 模型，设晶粒尺寸 D>0、微应变 ε、形状因子 K>0、
  波长 λ_X，并令 x=sinθ，则归一化峰宽为 y=Kλ_X/D+4εx。因此斜率为 4ε、截距为 Kλ_X/D。
  该卡在单相样品、各向同性应变和仪器展宽可忽略的假设下陈述这一线性分解，不声称每个衍射峰都落在
  同一直线上。

  Module layout / 模块布局：
  * `Definitions` — `WHModel`（晶粒尺寸、形状因子、波长、微应变及显式正性字段）、`sinTheta`、
    斜率 `slope`、截距 `intercept`、kernel `AffineResponse` 包装 `affine` 与归一化峰宽
    `normalizedWidth`。
  * `Proofs.Core` — 仿射分解、$x=\sin\theta$ 版本、两点割线斜率、$y(0)$ 截距、由截距反解 $D$、
    由斜率反解 $\varepsilon$、截距/斜率唯一性、原始参数解包定理与主定理
    `intercept_determines_size_and_slope_determines_strain`。
  * `Proofs.Checks` — 显式见证模型（$D=2,K=1,\lambda_X=1,\varepsilon=1/2$）与非平凡性检查。
  * `Proofs` — 证明模块汇总。
  * `Statements` — 公开陈述层：卡片各条款对应的定理接口。

  Scope notes / 范围说明：
  * 卡片明确限定该线性分解只在单相样品、各向同性应变、仪器展宽可忽略的模型假设下成立，
    并明确不声称每个衍射峰都落在同一直线上。本工件只形式化卡片给出的直线关系及其斜率/截距
    的代数反解，不声称数据拟合、峰形或任意衍射谱满足该直线。
  * $K>0$ 与 $D>0$ 由卡片明确给出；$\lambda_X>0$ 作为物理波长的正性显式写入 `WHModel.lambdaX_pos`。
    $\varepsilon$ 按带符号实数处理，卡片未要求 $\varepsilon\ge 0$，本工件不额外假设。
  * 归一化峰宽 $y$ 是无量纲量（如 $\beta\cos\theta$ 或与之成比例的归一化宽度），$D$ 与
    $\lambda_X$ 取同一长度单位（例如 nm）；不涉及数值单位换算或热力学参考态。
  * 复用 kernel：`ChemLean.Kernel.Response` 的 `AffineResponse`、`AffineResponse.two_point_slope`、
    `AffineResponse.response_zero` 直接用于斜率/截距的结构性结论；未新增 kernel 缺口。
-/
import Statements
