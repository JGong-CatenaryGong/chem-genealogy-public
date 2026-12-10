/-
  Theory TH-000146 — Laue Symmetry and Reflection-Orbit Counting
  Root module.

  理论卡 TH-000146 —— 拉埃对称性与反射轨道计数，根模块。

  Theory card (English): Crystallographic point operations permute
  reciprocal-lattice reflections while preserving their intensities.
  Orbit–stabilizer counting then gives reflection multiplicities, and adding
  inversion produces the Laue symmetry of the diffraction pattern.

  Theory card (Chinese): 晶体点群操作置换倒易点阵反射并保持其强度。由
  轨道-稳定子定理可得反射多重性，而加入反演操作后形成衍射图样的 Laue
  对称性。

  Main formalized results:

  1. `LAUE.structureFactor_smul_of_permutes` and
     `LAUE.intensity_smul_of_permutes`: a point operation that permutes the
     atoms with preserved (real) scattering factors leaves the structure
     factor `F(G) = Σ_j f_j exp(i⟪G, r_j⟫)` and hence the intensity
     `I(G) = |F(G)|²` invariant.
  2. `LAUE.intensity_const_on_orbit`: intensity is constant on a point-group
     reflection orbit.
  3. `LAUE.orbit_multiplicity` and
     `LAUE.orbit_card_eq_card_div_stabilizer`: the orbit–stabilizer count
     `|O_G| · |Stab_G| = |G|` and the card's multiplicity formula
     `|O_G| = |G| / |Stab_G|`.
  4. `LAUE.friedel_structureFactor` and `LAUE.friedel_intensity`: with real
     scattering factors Friedel conjugation gives `F(-G) = conj F(G)` and
     `I(-G) = I(G)`, even when the space group lacks inversion.
  5. `LAUE.laue_intensity_invariant`, `LAUE.laue_orbit_multiplicity_two`:
     the point group extended by inversion is `G × C₂`, it has order `2|G|`,
     the same orbit–stabilizer count holds for it, and with real factors the
     full Laue group preserves the intensity.
  6. `LAUE.friedel_intensity_fails_for_complex_factors`: an explicit two-atom
     model with non-real (anomalous) factors where the intensities at `G` and
     `-G` differ, so the card's real-factor hypothesis is essential.

  The formalization counts geometrically equivalent reflections only.  It
  makes no claim about independent data with identical systematic errors or
  occupancies, and the anomalous-contrast caveat is represented by the
  separating theorem in item 6.

  主要形式化结果：

  1. `LAUE.structureFactor_smul_of_permutes` 与
     `LAUE.intensity_smul_of_permutes`：置换原子且保持（实）散射因子的点操作
     保持结构因子 `F(G) = Σ_j f_j exp(i⟪G, r_j⟫)`，从而保持强度
     `I(G) = |F(G)|²`。
  2. `LAUE.intensity_const_on_orbit`：强度在点群反射轨道上为常数。
  3. `LAUE.orbit_multiplicity` 与 `LAUE.orbit_card_eq_card_div_stabilizer`：
     轨道-稳定子计数 `|O_G| · |Stab_G| = |G|` 与卡片的多重性公式
     `|O_G| = |G| / |Stab_G|`。
  4. `LAUE.friedel_structureFactor` 与 `LAUE.friedel_intensity`：实散射因子
     下 Friedel 共轭给出 `F(-G) = conj F(G)` 与 `I(-G) = I(G)`，即使空间群
     不含反演。
  5. `LAUE.laue_intensity_invariant`、`LAUE.laue_orbit_multiplicity_two`：
     点群加入反演后为 `G × C₂`，阶为 `2|G|`，同样的轨道-稳定子计数成立；
     实因子下整个拉埃群保持强度。
  6. `LAUE.friedel_intensity_fails_for_complex_factors`：非实（反常）因子的
     显式两原子模型在 `G` 与 `-G` 处强度不同，故卡片的实因子假设不可省。

  本形式化只计数几何等价反射，不声称它们具有相同的系统误差或占位率；
  反常散射对比度的注意事项由第 6 项的分隔定理论证。

  Toolchain: leanprover/lean4:v4.36.0 (mathlib v4.36.0), kernel-1.0.0.
-/
import Definitions
import Proofs
import Statements
