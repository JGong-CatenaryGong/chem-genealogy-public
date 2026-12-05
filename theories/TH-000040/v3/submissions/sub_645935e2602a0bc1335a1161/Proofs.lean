import Proofs.Basic
import Proofs.Symmetry
import Proofs.Checks

/-!
# 证明汇总 / Aggregator of the proof modules

【中文】本模块汇总各证明模块，供 `Statements.lean` 陈述层引用：
* `Proofs.Basic`：过渡态坐标的几何性质——$q^‡\in(0,1)$、关键恒等式
  $\sqrt{k_r}q^‡=\sqrt{k_p}(1-q^‡)$、$q^‡$ 处两条抛物线能量相等、$(0,1)$ 内过渡态的唯一性；
* `Proofs.Symmetry`：核心代数刻画——$q^‡=1/2$ 当且仅当 $k_r=k_p$，以及方向性
  $q^‡<1/2$ 当且仅当 $k_p<k_r$；
* `Proofs.Checks`：具体数值见证——对称模型 $k_r=k_p=1$ 有 $\beta=1/2$，不对称模型
  $k_r=1,k_p=4$ 有 $\beta=2/3\ne1/2$。

[English] This module aggregates the proof modules for the statement layer
`Statements.lean`:
* `Proofs.Basic`: geometric properties of the transition-state coordinate —
  $q^‡\in(0,1)$, the key identity $\sqrt{k_r}q^‡=\sqrt{k_p}(1-q^‡)$, equality of the two
  parabola energies at $q^‡$, and uniqueness of the transition state in $(0,1)$;
* `Proofs.Symmetry`: the core algebraic characterization — $q^‡=1/2$ if and only if
  $k_r=k_p$, and the direction $q^‡<1/2$ if and only if $k_p<k_r$;
* `Proofs.Checks`: concrete numerical witnesses — the symmetric model $k_r=k_p=1$ has
  $\beta=1/2$, and the asymmetric model $k_r=1,k_p=4$ has $\beta=2/3\ne1/2$.
-/
