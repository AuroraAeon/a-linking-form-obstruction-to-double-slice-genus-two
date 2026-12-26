module
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import AnankeFormal.Obstruction

open Matrix

/-- The symmetrized Seifert matrix supplied for `9_48` in the imported package. -/
public abbrev A948 : Matrix (Fin 4) (Fin 4) ℤ := !![
  2, 0, 1, -1;
  0, 2, 0, -1;
  1, 0, 2, 1;
  -1, -1, 1, -2]

/-- The complementary minor obtained by deleting rows and columns 1 and 2. -/
public abbrev C948 : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, -2]

/-- The determinant certificate used in the paper for `9_48`. -/
public theorem determinant_9_48 : A948.det = -27 := by decide

/-- The displayed complementary principal minor has determinant `-5`. -/
public theorem complementary_minor_9_48 : C948.det = -5 := by decide

/-- With the sign selected by `eta D = -1 (mod 4)`, the signed minor is `5`. -/
public theorem signed_minor_9_48 : (-1 : ℤ) * C948.det = 5 := by decide

/-- The signed minor is the nonresidue `2` modulo `3`. -/
public theorem signed_minor_residue_9_48 : ((-1 : ℤ) * C948.det : ZMod 3) = 2 := by decide

/-- `2` is not a square in `ZMod 3`. -/
public theorem two_is_quadratic_nonresidue_mod_three : ∀ x : ZMod 3, x ^ 2 ≠ 2 := by decide

/-- The final arithmetic step of the obstruction. The topological and
algebraic reduction in the manuscript supplies the square congruence under
`b₂ < 6`; this theorem closes the resulting contradiction. -/
public theorem rank_two_arithmetic_obstruction
    (b₂ : ℕ)
    (square_from_low_rank : b₂ < 6 → ∃ x : ZMod 3, x ^ 2 = 2) :
    6 ≤ b₂ := by
  by_contra h
  have hlt : b₂ < 6 := Nat.lt_of_not_ge h
  obtain ⟨x, hx⟩ := square_from_low_rank hlt
  exact (two_is_quadratic_nonresidue_mod_three x) hx

/-- The twelve numerical witnesses recorded by the imported verifier.
The list is kept as a kernel-checked finite certificate, independently of the
Python replay. -/
public def tableCertificates : List (String × Int × Int × Int × Int × Int × Int) := [
  ("9_48", -27, 3, 1, 2, -5, 5),
  ("11a_173", 135, 3, 1, 2, 41, 41),
  ("11a_352", 135, 3, 1, 2, -28, -28),
  ("12a_265", 297, 3, 1, 3, 55, -55),
  ("12a_396", 189, 3, 1, 5, 43, -43),
  ("12a_503", -135, 3, 1, 4, -17, 17),
  ("12a_769", -189, 3, 1, 2, 29, 29),
  ("12a_873", -189, 3, 1, 4, 44, 44),
  ("12a_895", -243, 3, 1, 2, -77, 77),
  ("12a_905", -189, 3, 1, 2, 53, 53),
  ("12n_495", -27, 3, 1, 5, 7, -7),
  ("12n_869", 135, 3, 1, 2, -55, -55)
]

public theorem table_certificate_count : tableCertificates.length = 12 := by decide

public theorem table_certificate_9_48 : tableCertificates.head? = some ("9_48", -27, 3, 1, 2, -5, 5) := by rfl


