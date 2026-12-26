module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Complementary principal minors

Multiplying by a block triangular matrix replaces the first block of
columns by columns of the scalar matrix. The same identity works over
commutative rings before cancelling the determinant.
-/

public section

namespace Matrix

variable {ι κ R : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
  [CommRing R]

/-- Jacobi's identity for a principal block, with one extra determinant
factor on both sides to allow singular matrices and zero divisors. -/
theorem det_mul_det_toBlocks₁₁_adjugate (A : Matrix (ι ⊕ κ) (ι ⊕ κ) R) :
    A.det * A.adjugate.toBlocks₁₁.det = A.det ^ Fintype.card ι * A.toBlocks₂₂.det := by
  have h := A.mul_adjugate
  conv_lhs at h =>
    arg 1
    rw [← fromBlocks_toBlocks A]
  conv_lhs at h =>
    arg 2
    rw [← fromBlocks_toBlocks A.adjugate]
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_smul, fromBlocks_inj] at h
  have step : A * fromBlocks A.adjugate.toBlocks₁₁ (0 : Matrix ι κ R)
        A.adjugate.toBlocks₂₁ (1 : Matrix κ κ R) =
      fromBlocks (A.det • (1 : Matrix ι ι R)) A.toBlocks₁₂ 0 A.toBlocks₂₂ := by
    conv_lhs =>
      arg 1
      rw [← fromBlocks_toBlocks A]
    simp only [fromBlocks_multiply, h.1, h.2.2.1, smul_zero,
      Matrix.mul_zero, Matrix.mul_one, zero_add]
  have hd := congrArg Matrix.det step
  rwa [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_smul,
    det_one, det_one, mul_one, mul_one] at hd

/-- Jacobi's complementary minor identity for a nonsingular matrix over
a domain. The first block is nonempty. The second may be empty. -/
theorem det_toBlocks₁₁_adjugate [IsDomain R] [Nonempty ι]
    (A : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (hA : A.det ≠ 0) :
    A.adjugate.toBlocks₁₁.det = A.det ^ (Fintype.card ι - 1) * A.toBlocks₂₂.det := by
  apply mul_left_cancel₀ hA
  rw [det_mul_det_toBlocks₁₁_adjugate, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel Fintype.card_pos]

end Matrix
