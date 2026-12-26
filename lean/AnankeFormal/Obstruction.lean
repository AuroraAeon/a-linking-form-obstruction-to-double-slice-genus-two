module

public import AnankeFormal.Filling

public section

namespace Linking

open Matrix AddSubgroup

abbrev Lattice (n : ℕ) := Fin n → ℤ

variable {G H H' R R' : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup H']
  [AddCommGroup R] [AddCommGroup R'] {n m r : ℕ}

/-- The homological data of a cut with an even ambient form. The maps
are the middle injection and connecting map in Mayer–Vietoris. -/
structure Cut (W : Filling G H R n) (W' : Filling G H' R' m) (r : ℕ) where
  inc : (Lattice n × Lattice m) →ₗ[ℤ] Lattice r
  connecting : Lattice r →ₗ[ℤ] G
  injective : Function.Injective inc
  atAmbient : ∀ x, connecting x = 0 ↔ ∃ y, inc y = x
  atInterface : ∀ x, W.incl x = 0 ∧ W'.incl x = 0 ↔ ∃ y, connecting y = x
  onto : ∀ a c, ∃ x, W.incl x = a ∧ W'.incl x = c
  ambient : Lattice r → Lattice r → ℤ
  symm : ∀ u v, ambient u v = ambient v u
  even : ∀ u, 2 ∣ ambient u u
  left : ∀ u v, ambient (inc (u, 0)) (inc (v, 0)) = u ⬝ᵥ W.Q *ᵥ v
  right : ∀ u v, ambient (inc (0, u)) (inc (0, v)) = u ⬝ᵥ W'.Q *ᵥ v

namespace Cut

variable {W : Filling G H R n} {W' : Filling G H' R' m} (X : Cut W W' r)

include X in
theorem rank_sum [Finite G] : n + m = r := by
  have he : X.inc.range = X.connecting.ker := by
    ext x
    exact (X.atAmbient x).symm
  have hf : Finite (Lattice r ⧸ X.inc.range) := by
    rw [he]
    exact Finite.of_injective X.connecting.quotKerEquivRange
      X.connecting.quotKerEquivRange.injective
  have hr := (LinearEquiv.ofInjective X.inc X.injective).finrank_eq.trans
    ((Submodule.finiteQuotient_iff X.inc.range).mp hf)
  simpa only [Lattice, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin] using hr

include X in
theorem onto_left : Function.Surjective W.incl := by
  intro a
  obtain ⟨x,h,_⟩ := X.onto a 0
  exact ⟨x,h⟩

include X in
theorem onto_right : Function.Surjective W'.incl := by
  intro a
  obtain ⟨x,_,h⟩ := X.onto 0 a
  exact ⟨x,h⟩

include X in
theorem kernels : W.incl.ker ⊔ W'.incl.ker = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, hy, hz⟩ := X.onto (W.incl x) 0
  exact mem_sup.mpr ⟨x - y, by rw [AddMonoidHom.mem_ker, map_sub, hy, sub_self],
    y, hz, sub_add_cancel _ _⟩

include X in
theorem disjoint {b : Form G} (h₁ : W.Compatible b) (h₂ : W'.Compatible b) :
    Disjoint W.M W'.M := by
  rw [disjoint_iff_inf_le]
  rintro x ⟨hx,hx'⟩
  change x = 0
  apply b.nondeg
  intro y
  have hy : y ∈ W.incl.ker ⊔ W'.incl.ker := by rw [X.kernels]; trivial
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hy
  rw [map_add, W.orthogonal h₁ hx hu, W'.orthogonal h₂ hx' hv, zero_add]

include X in
theorem side_prime_to [Finite G] [Finite H] [Finite H'] {b : Form G}
    (h₁ : W.Compatible b) (h₂ : W'.Compatible b) {p : ℕ} [Fact p.Prime]
    (hd : p ^ 3 ∣ Nat.card G) (g : G) (hi : ¬p ^ 2 ∣ (zmultiples g).index) :
    ¬ p ∣ Nat.card H ∨ ¬ p ∣ Nat.card H' := by
  obtain ⟨L,hL,_,h⟩ := b.isotropic_line hd g hi
  by_contra! ha
  have hle := le_inf (h W.M (W.isotropic h₁) (by rw [W.M_card]; exact ha.1))
    (h W'.M (W'.isotropic h₂) (by rw [W'.M_card]; exact ha.2))
  have hb := le_bot_iff.mp (hle.trans (disjoint_iff_inf_le.mp (X.disjoint h₁ h₂)))
  rw [hb, AddSubgroup.card_bot] at hL
  exact (Fact.out : Nat.Prime p).ne_one hL.symm

include X in
theorem restrict_form {k : ℕ} (P : Matrix (Fin k) (Fin k) ℤ)
    (f : Lattice k → Lattice r)
    (hf : ∀ u v, X.ambient (f u) (f v) = u ⬝ᵥ P *ᵥ v) :
    P.IsSymm ∧ ∀ i, 2 ∣ P i i := by
  have h (i j : Fin k) : X.ambient (f (Pi.single i 1)) (f (Pi.single j 1)) = P i j := by
    rw [hf, single_dotProduct, mulVec_single_one, one_mul]
    rfl
  constructor
  · ext i j
    rw [transpose_apply, ← h, ← h]
    exact X.symm _ _
  · intro i
    rw [← h]
    exact X.even _

end Cut

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Matrix ι ι ℤ} {e : Fin 2 ⊕ κ ≃ ι} {p : ℕ} {η : ℤ}

/-- On a side with index prime to p, lift the two coordinate multiples
through the relative boundary and rule out rank two. -/
theorem Test.no_binary [Finite H] (T : Test A e p η)
    (W : Filling (Coker A) H R n) (hc : W.Compatible (discriminant T.symm T.ne))
    (hq : W.Q.IsSymm) (he : ∀ i, 2 ∣ W.Q i i)
    (hs : Function.Surjective W.incl) (hp : ¬p ∣ Nat.card H) : n ≠ 2 := by
  rintro rfl
  let v : Fin 2 → ι → ℤ := fun i => Pi.single (removed e i) 1
  let h := Nat.card H
  have lifts (i : Fin 2) : ∃ a, W.bd a = (h : ℤ) • proj A (v i) := by
    rw [← W.atBoundary, map_zsmul, natCast_zsmul]
    exact card_nsmul_eq_zero'
  choose a ha using lifts
  obtain ⟨s, hsign, hlink⟩ := hc
  have ho := W.order hs
  rw [coker_card T.ne] at ho
  apply binary_obstruction T h hp W.Q hq he ho s hsign (fun i => W.ev (a i))
  intro i j
  have hb := hlink (a i) (a j)
  rw [ha, ha, map_zsmul (discriminant T.symm T.ne).pair, AddMonoidHom.zsmul_apply,
    map_zsmul, discriminant_proj] at hb
  exact hb

/-- Linking-form obstruction for the integral sequences and pairings of a
cut. No elementary-divisor decomposition or square congruence is an input. -/
theorem Test.obstruction (T : Test A e p η)
    (W : Filling (Coker A) H R n) (W' : Filling (Coker A) H' R' m)
    (X : Cut W W' r) (h₁ : W.Compatible (discriminant T.symm T.ne))
    (h₂ : W'.Compatible (discriminant T.symm T.ne)) : 6 ≤ r := by
  have := coker_finite T.ne
  have : Finite H := Finite.of_surjective _ X.onto_left
  have : Finite H' := Finite.of_surjective _ X.onto_right
  have hp : Fact p.Prime := ⟨T.prime⟩
  have hr := X.rank_sum
  obtain ⟨hs, he⟩ := X.restrict_form W.Q (fun v => X.inc (v, 0)) X.left
  obtain ⟨hs', he'⟩ := X.restrict_form W'.Q (fun v => X.inc (0, v)) X.right
  have hcard := coker_card T.ne
  have hl := small_rank (A := A) W.Q hs he
    (hcard.symm.trans (W.order X.onto_left)) T.odd T.nonsquare
  have hr' := small_rank (A := A) W'.Q hs' he'
    (hcard.symm.trans (W'.order X.onto_right)) T.odd T.nonsquare
  obtain ⟨g, hg⟩ := small_index T.ne T.exactOnce
  rcases X.side_prime_to h₁ h₂ (by rw [hcard]; exact T.cube) g hg with h | h
  · have := T.no_binary W h₁ hs he X.onto_left h
    omega
  · have := T.no_binary W' h₂ hs' he' X.onto_right h
    omega

end Linking
