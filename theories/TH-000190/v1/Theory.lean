/-
  Entry module for TH-000190: Bloch Periodic-Potential Eigenfunctions and
  Band Reciprocity (v1).

  Bloch 周期势本征函数与能带倒易周期性（TH-000190）入口模块。

  Main results:
  * `BLOCH.bloch_decomposition_iff`:
      the Bloch boundary condition ψ(r+R)=e^{ik·R}ψ(r) is equivalent to
      ψ(r)=e^{ik·r}u(r) with a cell-periodic factor u(r+R)=u(r).
  * `BLOCH.blochCondition_reciprocal` and
    `BLOCH.bloch_decomposition_reciprocal`:
      for reciprocal G (e^{iG·R}=1 on Λ), wavevectors k and k+G label the same
      Bloch boundary condition, and u transforms by e^{-iG·r}.
  * `BLOCH.sectorSpectrum_reciprocal`:
      the sector energy spectrum is invariant under k ↦ k+G.
  * `BLOCH.bandEnergy_reciprocal`:
      extended-zone band energies obey E_n(k+G)=E_n(k).
  * `BLOCH.bloch_theorem_summary`:
      bundled main theorem combining translation commutation/bijectivity,
      unit-modulus Bloch phases, Bloch decomposition, reciprocal boundary
      equivalence, sector-spectrum invariance and band reciprocity.
-/
import Statements
import Proofs
