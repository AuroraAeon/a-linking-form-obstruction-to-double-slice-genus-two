module

public import AnankeFormal.Discriminant
public import AnankeFormal.Jacobi
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

public section

namespace Linking

open Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Matrix ι ι ℤ} {e : Fin 2 ⊕ κ ≃ ι} {p : ℕ} {η : ℤ}

/-- The two removed coordinates are the images of the left summand. -/
def removed (e : Fin 2 ⊕ κ ≃ ι) (i : Fin 2) := e (.inl i)

/-- The determinant after deleting those two rows and columns. -/
@[expose] noncomputable def minor (A : Matrix ι ι ℤ) (e : Fin 2 ⊕ κ ≃ ι) : ℤ :=
  (A.submatrix (fun i => e (.inr i)) (fun i => e (.inr i))).det

/-- Arithmetic hypotheses in the two-index test. -/
structure Test (A : Matrix ι ι ℤ) (e : Fin 2 ⊕ κ ≃ ι) (p : ℕ) (η : ℤ) : Prop where
  symm : A.IsSymm
  odd : A.det % 2 = 1
  nonsquare : ¬IsSquare A.det.natAbs
  sign : η = 1 ∨ η = -1
  modFour : (η * A.det) % 4 = 3
  prime : p.Prime
  oddPrime : p % 2 = 1
  cube : p ^ 3 ∣ A.det.natAbs
  divides : p ∣ content A
  exactOnce : ¬p ^ 2 ∣ content A
  nonresidue : ∀ x : ZMod p, x ^ 2 ≠ ((η * minor A e : ℤ) : ZMod p)

theorem Test.ne (T : Test A e p η) : A.det ≠ 0 := by
  have := T.odd
  omega

theorem Test.sign_sq (T : Test A e p η) : η ^ 2 = 1 := by
  rcases T.sign with h | h <;> rw [h] <;> norm_num

theorem jacobi (A : Matrix ι ι ℤ) (hd : A.det ≠ 0) (e : Fin 2 ⊕ κ ≃ ι) :
    (A.adjugate.submatrix (removed e) (removed e)).det = A.det * minor A e := by
  have h := det_toBlocks₁₁_adjugate (A.submatrix e e)
    (by rw [det_submatrix_equiv_self]; exact hd)
  rw [det_submatrix_equiv_self, adjugate_submatrix_equiv_self, Fintype.card_fin] at h
  simpa only [show 2 - 1 = 1 from rfl, pow_one] using! h

/-- Only dimensions below four need separate parity checks. -/
theorem small_rank {n h : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (hs : Q.IsSymm)
    (he : ∀ i, 2 ∣ Q i i) (hd : A.det.natAbs = h ^ 2 * Q.det.natAbs)
    (ho : A.det % 2 = 1) (hn : ¬IsSquare A.det.natAbs) : n = 2 ∨ 4 ≤ n := by
  have hq : ¬2 ∣ Q.det := by
    intro hdv
    have h2 : (2 : ℤ) ∣ A.det := by
      rw [← Int.natAbs_dvd_natAbs, hd]
      exact dvd_mul_of_dvd_right (Int.natAbs_dvd_natAbs.mpr hdv) _
    omega
  by_cases hn4 : 4 ≤ n
  · exact Or.inr hn4
  interval_cases n
  · rw [det_fin_zero] at hd
    apply False.elim (hn ?_)
    exact ⟨h, by simpa [sq] using hd⟩
  · exact False.elim (hq (by rw [det_fin_one]; exact he 0))
  · exact Or.inl rfl
  · exfalso
    apply hq
    obtain ⟨a, ha⟩ := he 0
    obtain ⟨b, hb⟩ := he 1
    obtain ⟨c, hc⟩ := he 2
    rw [det_fin_three, ha, hb, hc, hs.apply 0 1, hs.apply 0 2, hs.apply 1 2]
    exact ⟨4*a*b*c - a*Q 1 2^2 - c*Q 0 1^2 + Q 0 1 * Q 1 2 * Q 0 2 - b*Q 0 2^2,
      by ring⟩

theorem odd_square_mod_four {a : ℤ} (ha : a % 2 = 1) : a ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ := Int.odd_iff.mpr ha
  rw [show (2*k+1)^2 = 4 * (k^2+k) + 1 by ring]
  omega

/-- The sign of the determinant of an even binary form is fixed by its
residue modulo four and the order of the discriminant group. -/
theorem signed_order (T : Test A e p η) {h : ℕ} (Q : Matrix (Fin 2) (Fin 2) ℤ)
    (hs : Q.IsSymm) (he : ∀ i, 2 ∣ Q i i)
    (hd : A.det.natAbs = h ^ 2 * Q.det.natAbs) :
    (h : ℤ) ^ 2 * Q.det = η * A.det := by
  have ha : ((h : ℤ)^2 * Q.det).natAbs = (η * A.det).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, ← hd]
    rcases T.sign with rfl | rfl <;> simp
  have h4 := T.modFour
  rcases Int.natAbs_eq_natAbs_iff.mp ha with hh | hh
  · exact hh
  have hpar : Odd ((h : ℤ) ^ 2 * Q.det) := Int.odd_iff.mpr (by omega)
  obtain ⟨hm,hq⟩ := Int.odd_mul.mp hpar
  rw [sq] at hm
  have hh4 := odd_square_mod_four (Int.odd_iff.mp (Int.odd_mul.mp hm).1)
  obtain ⟨a, ha⟩ := he 0
  obtain ⟨b, hb⟩ := he 1
  have hf : Q.det = 4*(a*b) - (Q 0 1)^2 := by
    rw [det_fin_two, ha, hb, hs.apply 0 1]
    ring
  have hq1 := Int.odd_iff.mp hq
  have hq2 : Odd ((Q 0 1)^2) := Int.odd_iff.mpr (by omega)
  rw [sq] at hq2
  have hb4 := odd_square_mod_four (Int.odd_iff.mp (Int.odd_mul.mp hq2).1)
  have hq4 : Q.det % 4 = 3 := by omega
  have hh3 : ((h : ℤ)^2 * Q.det) % 4 = 3 := by rw [Int.mul_emod, hh4, hq4]; decide
  omega

private theorem rescale {D d h a : ℤ} (hD : D ≠ 0) (hd : d ≠ 0)
    (hv : h ^ 2 * d = η * D) :
    h • h • frac a D = frac (η * a) d := by
  rw [frac_smul, frac_smul]
  unfold frac
  congr 1
  apply (div_eq_div_iff (by exact_mod_cast hD) (by exact_mod_cast hd)).mpr
  push_cast
  exact_mod_cast (show h * (h * a) * d = η * a * D from
    calc
      _ = a * (h ^ 2 * d) := by ring
      _ = _ := by rw [hv]; ring)

private theorem divisibility {d h D : ℤ} [hp : Fact p.Prime]
    (hv : h ^ 2 * d = η * D) (hdp : p ^ 3 ∣ D.natAbs) (hh : ¬ (p : ℤ) ∣ h) :
    (d : ZMod p) = 0 := by
  have hd : (D : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    exact (dvd_pow_self p (by decide : 3 ≠ 0)).trans hdp
  have hh' : (h : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd h p).mp hh
  have hx := congrArg (fun a : ℤ => (a : ZMod p)) hv
  simpa [hd, hh'] using hx

private theorem expand_det (B N : Matrix (Fin 2) (Fin 2) ℤ)
    {s d : ℤ} (hs : s ^ 2 = 1) :
    (s • B + d • N).det = B.det + d *
      (s * (B 0 0 * N 1 1 + B 1 1 * N 0 0 - B 0 1 * N 1 0 - B 1 0 * N 0 1)
        + d * N.det) := by
  simp only [det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (B 0 0 * B 1 1 - B 0 1 * B 1 0) * hs

/-- A binary discriminant pairing on the two multiples of the coordinate
classes forces the forbidden square. The integer error matrix is recovered
from equality in ℚ/ℤ. -/
theorem binary_obstruction (T : Test A e p η) (h : ℕ) (hh : ¬p ∣ h)
    (Q : Matrix (Fin 2) (Fin 2) ℤ) (hQ : Q.IsSymm) (even : ∀ i, 2 ∣ Q i i)
    (order : A.det.natAbs = h ^ 2 * Q.det.natAbs)
    (s : ℤ) (hs : s ^ 2 = 1) (v : Fin 2 → Fin 2 → ℤ)
    (link : ∀ i j, (h : ℤ) • (h : ℤ) •
      value A (Pi.single (removed e i) 1) (Pi.single (removed e j) 1) =
      s • value Q (v i) (v j)) : False := by
  have hp : Fact (p.Prime) := ⟨T.prime⟩
  have hD := signed_order T Q hQ even order
  have hd : Q.det ≠ 0 := by
    intro he
    rw [he, Int.natAbs_zero, mul_zero] at order
    exact Int.natAbs_ne_zero.mpr T.ne order
  let B := A.adjugate.submatrix (removed e) (removed e)
  let P : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => v j i
  let M := s • (Pᵀ * (Q.adjugate * P))
  have he (i j : Fin 2) : Q.det ∣ M i j - η * B i j := by
    have hb := link i j
    rw [value_basis, rescale T.ne hd hD, value, frac_smul] at hb
    rw [← frac_zero hd, ← frac_sub]
    exact sub_eq_zero.mpr hb.symm
  choose f hf using he
  let N : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of f
  have heq : M = η • B + Q.det • N := by
    ext i j
    exact (sub_eq_iff_eq_add'.mp (hf i j))
  have hm : M.det = Q.det * P.det ^ 2 := by
    unfold M
    rw [det_smul, Fintype.card_fin, hs, one_mul, det_mul, det_transpose,
      det_mul, det_adjugate, Fintype.card_fin, show 2 - 1 = 1 from rfl, pow_one]
    ring
  have hB : B.det = Q.det * ((h : ℤ) ^ 2 * (η * minor A e)) := by
    have h1 : η * ((h : ℤ) ^ 2 * Q.det) = A.det := by
      rw [hD, ← mul_assoc, ← sq, T.sign_sq, one_mul]
    rw [show B.det = _ from jacobi A T.ne e]
    conv_lhs => rw [← h1]
    ring
  rw [heq, expand_det B N T.sign_sq, hB, ← mul_add] at hm
  have hh' : (h : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hh
  have hdp := divisibility hD T.cube (mt Int.natCast_dvd_natCast.mp hh)
  have hb (i j : Fin 2) : (B i j : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr
      ((dvd_content A p).mp T.divides (removed e i) (removed e j))
  have hc := congrArg (fun a : ℤ => (a : ZMod p)) (mul_left_cancel₀ hd hm)
  apply T.nonresidue ((P.det : ZMod p) / h)
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hh'), mul_comm _ ((h : ZMod p) ^ 2)]
  simpa only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    hb, hdp, zero_mul, mul_zero, zero_add, add_zero, sub_zero] using hc.symm

end Linking
