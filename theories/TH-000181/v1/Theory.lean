import Definitions
import Statements
import Proofs

/-!
# Gibbs adsorption isotherm and surface-excess derivative (TH-000181)

This artifact formalizes the planar equilibrium Gibbs adsorption equation
`-dγ = ∑ i, Γ_i dμ_i` and its logarithmic activity and ideal-dilute
concentration consequences

`Γ_i = -(R T)^{-1} (∂γ / ∂ ln a_i)_{T, μ_{j≠i}}`,
`Γ_i = -(R T)^{-1} (∂γ / ∂ ln C_i)_{T, p, C_{j≠i}}`,

together with the sign correspondence between the logarithmic slope and the
signed surface excess, and the binary zero-solvent-excess dividing-surface
reduction.

Main declaration: `GIBBSADS.gibbs_adsorption_derivative`.
-/
