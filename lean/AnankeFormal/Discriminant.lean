module

public import AnankeFormal.Primary
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

public section

namespace Linking

open Matrix AddSubgroup

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- A rational number reduced modulo the integers. -/
@[expose] def frac (a d : ℤ) : QZ := ((a : ℚ) / (d : ℚ) : ℚ)

theorem frac_zero {a d : ℤ} (hd : d ≠ 0) : frac a d = 0 ↔ d ∣ a := by
  unfold frac
  rw [AddCircle.coe_eq_zero_iff]
  have h : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  simp only [zsmul_eq_mul, mul_one, eq_div_iff h]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [mul_comm]; exact_mod_cast hn.symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; ring⟩

theorem frac_smul (a d k : ℤ) : k • frac a d = frac (k * a) d := by
  unfold frac
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_mul, mul_div_assoc]

theorem frac_sub (a b d : ℤ) : frac a d - frac b d = frac (a - b) d := by
  unfold frac
  rw [← AddCircle.coe_sub, Int.cast_sub, sub_div]

/-- The integral cokernel of a square matrix. -/
abbrev Coker (A : Matrix ι ι ℤ) := (ι → ℤ) ⧸ (toLin' A).range

/-- The natural projection to the cokernel. -/
@[expose] noncomputable def proj (A : Matrix ι ι ℤ) : (ι → ℤ) →ₗ[ℤ] Coker A :=
  (toLin' A).range.mkQ

theorem proj_surj (A : Matrix ι ι ℤ) : Function.Surjective (proj A) :=
  Submodule.mkQ_surjective _

theorem proj_zero {A : Matrix ι ι ℤ} {v : ι → ℤ} :
    proj A v = 0 ↔ ∃ w, A *ᵥ w = v :=
  Submodule.Quotient.mk_eq_zero _

theorem coker_card {A : Matrix ι ι ℤ} (hd : A.det ≠ 0) :
    Nat.card (Coker A) = A.det.natAbs := by
  let e := LinearEquiv.ofInjective (toLin' A) (mulVec_injective_of_det_ne_zero hd)
  have he := Submodule.natAbs_det_equiv (toLin' A).range e
  rw [← Matrix.det_mulVecLin A]
  exact he.symm

theorem coker_finite {A : Matrix ι ι ℤ} (hd : A.det ≠ 0) : Finite (Coker A) :=
  Nat.finite_of_card_ne_zero ((coker_card hd).symm ▸ Int.natAbs_ne_zero.mpr hd)

@[expose] noncomputable def value (A : Matrix ι ι ℤ) (x y : ι → ℤ) : QZ :=
  frac (x ⬝ᵥ A.adjugate *ᵥ y) A.det

theorem value_symm {A : Matrix ι ι ℤ} (hs : A.IsSymm) (x y : ι → ℤ) :
    value A x y = value A y x := by
  unfold value
  rw [dotProduct_mulVec x, ← mulVec_transpose, hs.adjugate.eq, dotProduct_comm]

theorem value_basis (A : Matrix ι ι ℤ) (i j : ι) :
    value A (Pi.single i 1) (Pi.single j 1) = frac (A.adjugate i j) A.det := by
  rw [value, single_dotProduct, mulVec_single_one, one_mul]
  rfl

theorem value_zero_right {A : Matrix ι ι ℤ} (hd : A.det ≠ 0) (x y : ι → ℤ) :
    value A x (A *ᵥ y) = 0 := by
  rw [value, frac_zero hd, mulVec_mulVec, adjugate_mul, smul_mulVec,
    one_mulVec, dotProduct_smul, smul_eq_mul]
  exact dvd_mul_right _ _

theorem value_nondeg {A : Matrix ι ι ℤ} (hd : A.det ≠ 0) (y : ι → ℤ)
    (h : ∀ x, value A x y = 0) : proj A y = 0 := by
  have hm (i : ι) : A.det ∣ (A.adjugate *ᵥ y) i := by
    have hx := h (Pi.single i 1)
    rwa [value, single_dotProduct, one_mul, frac_zero hd] at hx
  choose v hv using hm
  have he : A.adjugate *ᵥ y = A.det • v := funext hv
  refine proj_zero.mpr ⟨v, ?_⟩
  apply funext
  intro i
  apply mul_left_cancel₀ hd
  have ha := congrArg (fun z => A *ᵥ z) he
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_smul] at ha
  exact congrFun ha.symm i

private noncomputable def rawPair (A : Matrix ι ι ℤ) (x : ι → ℤ) :
    (ι → ℤ) →+ QZ where
  toFun := value A x
  map_zero' := by simp [value, frac]
  map_add' u v := by
    rw [value, value, value, mulVec_add, dotProduct_add]
    unfold frac
    rw [Int.cast_add, add_div, AddCircle.coe_add]

private noncomputable def pairRight {A : Matrix ι ι ℤ} (hd : A.det ≠ 0)
    (x : ι → ℤ) : Coker A →+ QZ :=
  ((toLin' A).range.liftQ (rawPair A x).toIntLinearMap (by
    rintro _ ⟨y, rfl⟩
    exact value_zero_right hd x y)).toAddMonoidHom

private noncomputable def pairLeft {A : Matrix ι ι ℤ} (hd : A.det ≠ 0) :
    (ι → ℤ) →+ Coker A →+ QZ where
  toFun := pairRight hd
  map_zero' := by
    ext z
    obtain ⟨y, rfl⟩ := proj_surj A z
    change value A 0 y = 0
    simp [value, frac]
  map_add' u v := by
    ext z
    obtain ⟨y, rfl⟩ := proj_surj A z
    change value A (u + v) y = value A u y + value A v y
    simp only [value, add_dotProduct, frac, Int.cast_add, add_div, AddCircle.coe_add]

private noncomputable def pairing {A : Matrix ι ι ℤ} (hs : A.IsSymm) (hd : A.det ≠ 0) :
    Coker A →+ Coker A →+ QZ :=
  ((toLin' A).range.liftQ (pairLeft hd).toIntLinearMap (by
    rintro _ ⟨x, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext z
    obtain ⟨y, rfl⟩ := proj_surj A z
    exact (value_symm hs _ _).trans (value_zero_right hd y x))).toAddMonoidHom

/-- The discriminant form on the actual cokernel, with the positive
inverse convention. Changing orientation reverses the pairing. -/
noncomputable def discriminant {A : Matrix ι ι ℤ} (hs : A.IsSymm) (hd : A.det ≠ 0) :
    Form (Coker A) where
  pair := pairing hs hd
  symm x y := by
    obtain ⟨u, rfl⟩ := proj_surj A x
    obtain ⟨v, rfl⟩ := proj_surj A y
    exact value_symm hs u v
  nondeg x h := by
    obtain ⟨u, rfl⟩ := proj_surj A x
    exact value_nondeg hd u (fun y => (value_symm hs y u).trans (h (proj A y)))

theorem discriminant_proj {A : Matrix ι ι ℤ} (hs : A.IsSymm) (hd : A.det ≠ 0)
    (u v : ι → ℤ) :
    (discriminant hs hd).pair (proj A u) (proj A v) = value A u v := by
  change (pairLeft hd u) (proj A v) = _
  rfl

/-- The gcd of all entries of the adjugate. -/
@[expose] noncomputable def content (A : Matrix ι ι ℤ) : ℕ :=
  Finset.univ.gcd fun z : ι × ι => (A.adjugate z.1 z.2).natAbs

theorem dvd_content (A : Matrix ι ι ℤ) (a : ℕ) :
    a ∣ content A ↔ ∀ i j, (a : ℤ) ∣ A.adjugate i j := by
  simp [content, Finset.dvd_gcd_iff, Prod.forall, ← Int.natAbs_dvd_natAbs]

/-- The index of the subgroup generated by a coordinate class divides
every entry in the corresponding column of the adjugate. -/
theorem generator_index {A : Matrix ι ι ℤ} (hd : A.det ≠ 0) (i j : ι) :
    ((zmultiples (proj A (Pi.single j 1))).index : ℤ) ∣ A.adjugate i j := by
  let g := proj A (Pi.single j 1)
  let m := addOrderOf g
  have h : proj A (m • Pi.single j 1) = 0 := by
    rw [map_nsmul]
    exact addOrderOf_nsmul_eq_zero g
  obtain ⟨v, hv⟩ := proj_zero.mp h
  have ha := congrArg (fun z => A.adjugate *ᵥ z) hv
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    mulVec_smul, mulVec_single_one] at ha
  have hb : A.det * v i = (m : ℤ) * A.adjugate i j := by
    simpa [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, col_apply] using congrFun ha i
  have hm := (cyclic_index_factor g).trans (coker_card hd)
  have hdiv : A.det.natAbs ∣ m * (A.adjugate i j).natAbs := by
    have hu := congrArg Int.natAbs hb
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at hu
    exact ⟨_, hu.symm⟩
  have hfin := coker_finite hd
  rw [← hm] at hdiv
  exact Int.natAbs_dvd_natAbs.mp (by
    rw [Int.natAbs_natCast]
    exact Nat.dvd_of_mul_dvd_mul_left (addOrderOf_pos g) hdiv)

theorem small_index {A : Matrix ι ι ℤ} (hd : A.det ≠ 0)
    {p : ℕ} (hc : ¬ p ^ 2 ∣ content A) :
    ∃ g : Coker A, ¬p ^ 2 ∣ (zmultiples g).index := by
  by_contra! h
  apply hc
  rw [dvd_content]
  intro i j
  exact dvd_trans (Int.natCast_dvd_natCast.mpr (h _)) (generator_index hd i j)

/-- Verify an entire adjugate by a single checked matrix product. -/
theorem adjugate_of_mul {A B : Matrix ι ι ℤ} (hd : A.det ≠ 0)
    (h : A * B = A.det • (1 : Matrix ι ι ℤ)) : A.adjugate = B := by
  apply Matrix.mulVec_injective
  funext x
  apply mulVec_injective_of_det_ne_zero hd
  rw [mulVec_mulVec, mulVec_mulVec, mul_adjugate, h]

/-- Every prime satisfying the two divisibility conditions has exactly
one isotropic line in the discriminant form. -/
theorem unique_line {A : Matrix ι ι ℤ} (hs : A.IsSymm) (hd : A.det ≠ 0)
    {p : ℕ} [Fact p.Prime] (hdp : p ^ 3 ∣ A.det.natAbs) (hc : ¬ p ^ 2 ∣ content A) :
    ∃! L : AddSubgroup (Coker A), Nat.card L = p ∧ (discriminant hs hd).Isotropic L := by
  have := coker_finite hd
  obtain ⟨g, hg⟩ := small_index hd hc
  exact (discriminant hs hd).unique_isotropic ((coker_card hd).symm ▸ hdp) g hg

end Linking
