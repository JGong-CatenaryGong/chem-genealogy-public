/-
TH-000149 — Wiener Index and the Tree Edge-Cut Identity (WIENER)

Root module.  The primary theorem `Wiener.wiener_edge_cut_identity` proves that the
sum of unit-edge distances over unordered vertex pairs of a finite tree equals the
sum over edges of the product of the two component sizes obtained by deleting that
edge.  The proof uses unique tree paths, bridge separation, and a bijection between
crossing unordered pairs and the Cartesian product of the two cut sides.

The companion theorem `Wiener.forestIndex_eq_sum_componentWiener` formalizes the
card's disconnected-pair-free forest convention by summing the Wiener contribution
of each connected component.  Concrete checks on the three-vertex path give the
nonzero value $4$ on both sides of the tree identity.

理论卡编号 TH-000149 —— 树的 Wiener 指标与切边恒等式（WIENER），根模块。

主定理 `Wiener.wiener_edge_cut_identity` 证明：有限树在所有无序顶点对上的单位边
距离之和，等于逐边求和“删除该边后两个分量顶点数之积”。证明使用树的唯一路径、
桥的分离性质，以及跨界无序点对与两侧顶点集笛卡尔积之间的双射。

伴随定理 `Wiener.forestIndex_eq_sum_componentWiener` 通过逐连通分量求和，形式化
理论卡中省略跨分量点对的森林指标约定。三顶点路径的具体检查给出树恒等式两侧的
非零值 $4$。
-/

import Statements
import Proofs.Nontriviality
