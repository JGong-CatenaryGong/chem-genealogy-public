import Proofs.Wick
import Proofs.Vacuum

open Classical

/-!
# Wick's theorem: main statements

This file collects the canonical statements of the formalization. All supporting
combinatorics and algebraic lemmas live in the `Proofs/` files.

# Wick 定理：主陈述

本文件汇集形式化的规范陈述。所有组合与代数辅助引理位于 `Proofs/` 下的文件。
-/

namespace WICK
variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℂ A] [FermionCAR ι A]

/-- Fermionic Wick identity: the product of a word of creation/annihilation
operators equals the sum over all partial matchings of the signed contraction
product times the normal-ordered product of the unpaired operators.

费米子 Wick 恒等式：产生/湮灭算符串的乘积等于对所有部分匹配求和，每一项是带符号的
收缩乘积乘以未配对算符的正规编序乘积。 -/
theorem wick_identity (w : List (Gen ι)) :
    wordOp (A := A) w = wickSum w :=
  wick_identity_proof (A := A) w

variable [FermionVacuum ι A]

/-- Wick's theorem for the vacuum expectation: only perfect matchings survive.

真空期望的 Wick 定理：只有完美匹配的项存活。 -/
theorem vacuum_wick (w : List (Gen ι)) :
    FermionVacuum.expect ι (wordOp (A := A) w) =
      ∑ M : Matching w.length,
        if M.IsPerfect then (Matching.matchingSign M : ℂ) * contractionProduct w M else 0 :=
  vacuum_wick_proof (A := A) w

/-- Vacuum expectation written as a sum over perfect matchings.

写为完美匹配求和的真空期望。 -/
theorem vacuum_wick_perfect (w : List (Gen ι)) :
    FermionVacuum.expect ι (wordOp (A := A) w) =
      ∑ M : {M : Matching w.length // M.IsPerfect},
        (Matching.matchingSign M.1 : ℂ) * contractionProduct w M.1 :=
  vacuum_wick_perfect_proof (A := A) w

/-- Odd-length vacuum expectations vanish.

奇数长度算符串的真空期望为零。 -/
theorem vacuum_wick_odd (w : List (Gen ι)) (hodd : Odd w.length) :
    FermionVacuum.expect ι (wordOp (A := A) w) = 0 :=
  vacuum_wick_odd_proof (A := A) w hodd

end WICK
