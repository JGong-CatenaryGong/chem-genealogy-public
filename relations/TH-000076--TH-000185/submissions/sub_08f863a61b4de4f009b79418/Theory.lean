/-
Entry module for the TH-000076 ↔ TH-000185 relation package (`ChemRelation`).

Layers:
* `Proofs/LeftInterface.lean`  — read-only copy of TH-000076 v3
  (Hellmann–Feynman Theorem, `ChemLean.Theory.HellmannFeynman`).
* `Proofs/RightInterface.lean` — read-only copy of TH-000185 v1
  (Morse Oscillator Energy Spectrum and Anharmonic Level Spacing, `MORSE`).
* `Definitions.lean` — bridge vocabulary: the Morse ground-level curve
  `MorseGroundCurve` along the well depth `D_e` and the identification
  predicate `IdentifiesMorseGroundCurve` (`BR-ID`).
* `Statements.lean` — the relation statements (`left_config_uninhabited`,
  `morseGroundCurve_*`, `no_hf_morse_identification`, the concrete witness)
  and the packaged `ChemRelation.Claim` / `ChemRelation.Result`.
* `Proofs.lean` — non-vacuity corollaries, projections of `Result`, and the
  `#print axioms` audit trail.

本包给出 TH-000076（Hellmann–Feynman 定理）与 TH-000185（Morse 振子能谱与非谐性
能级间距）之间的**可区分性（distinguishability）**结论：左侧接口的配置类型
`HellmannFeynmanConfiguration` 是空类型（`translationInvariant` 对 `Z`、`Vc` 的
全称量化与 `eigen` 的单位范数条件矛盾，`ChemRelation.left_config_uninhabited`），
故左侧全部主定理空真；右侧由 `MORSE.witness` / `MORSE.Result_proof` 给出非空具体
见证，且 Morse 基态能级曲线沿 `D_e` 非常值（`3/8 ≠ 7/8`，在 `D_e = 1/2` 处导数
`1/2`）。因此「把 Morse 能级曲线识别为 HF 配置本征值曲线」的候选桥 `BR-ID` 被反驳
（`ChemRelation.no_hf_morse_identification`），两理论在候选空间内可严格区分。
-/
import Proofs
