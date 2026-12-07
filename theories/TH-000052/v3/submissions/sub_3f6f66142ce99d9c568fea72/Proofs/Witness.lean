import Statements

namespace SD

theorem nonzero_witness (N : ℕ) :
    wave (fun j i : Fin N => if i = j then 1 else 0) id ≠ 0 := by
  have he : orbitalMatrix (fun j i : Fin N => if i = j then 1 else 0) id = 1 := by
    ext i j
    simp [orbitalMatrix, Matrix.one_apply]
  have hp : 0 < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  simp [wave, he, (Real.sqrt_pos.2 hp).ne']

end SD
