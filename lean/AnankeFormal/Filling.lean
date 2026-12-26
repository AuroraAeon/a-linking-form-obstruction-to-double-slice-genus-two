module

public import AnankeFormal.Binary
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.GroupTheory.QuotientGroup.Basic

public section

namespace Linking

open Matrix AddSubgroup

variable {G H R : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup R]


/-- The displayed part of the integral sequence of a filling. Here G, H,
R and ℤⁿ denote H₁(Y), H₁(W), H₂(W,Y) and H₂(W), respectively. Evaluation
against absolute classes gives the map to the dual lattice. -/
structure Filling (G H R : Type*) [AddCommGroup G] [AddCommGroup H] [AddCommGroup R]
    (n : ℕ) where
  incl : G →+ H
  bd : R →+ G
  rel : (Fin n → ℤ) →+ R
  ev : R →+ (Fin n → ℤ)
  Q : Matrix (Fin n) (Fin n) ℤ
  mono : Function.Injective rel
  atRel : ∀ a, bd a = 0 ↔ ∃ x, rel x = a
  atBoundary : ∀ x, incl x = 0 ↔ ∃ a, bd a = x
  onto : Function.Surjective ev
  gram : ∀ x, ev (rel x) = Q *ᵥ x
  torsionCard : Nat.card ev.ker = Nat.card H

namespace Filling

variable {n : ℕ} (W : Filling G H R n)

/-- The sign is global on the boundary, including all mixed products. -/
@[expose] def Compatible (b : Form G) : Prop :=
  ∃ s : ℤ, s ^ 2 = 1 ∧ ∀ x y,
    b.pair (W.bd x) (W.bd y) = s • value W.Q (W.ev x) (W.ev y)

/-- The image of the relative torsion in the boundary. -/
@[expose] def M : AddSubgroup G := W.ev.ker.map W.bd

theorem bd_mem (x : R) : W.bd x ∈ W.incl.ker :=
  (W.atBoundary _).mpr ⟨x, rfl⟩

theorem M_le : W.M ≤ W.incl.ker := by
  rintro _ ⟨x, _, rfl⟩
  exact W.bd_mem x

theorem orthogonal {b : Form G} (hc : W.Compatible b)
    {x y : G} (hx : x ∈ W.M) (hy : y ∈ W.incl.ker) : b.pair x y = 0 := by
  obtain ⟨s, _, hs⟩ := hc
  obtain ⟨u, hu, rfl⟩ := AddSubgroup.mem_map.mp hx
  obtain ⟨v, rfl⟩ := (W.atBoundary _).mp hy
  rw [hs, AddMonoidHom.mem_ker.mp hu]
  simp [value, frac]

theorem isotropic {b : Form G} (hc : W.Compatible b) : b.Isotropic W.M :=
  fun _ hx _ hy => W.orthogonal hc hx (W.M_le hy)

/-- Descend evaluation to an epimorphism from the image of the boundary. -/
theorem exists_quotient :
    ∃ f : W.incl.ker →+ Coker W.Q, Function.Surjective f ∧
      (∀ a, f ⟨W.bd a, W.bd_mem a⟩ = proj W.Q (W.ev a)) ∧
      ∀ x : W.incl.ker, f x = 0 ↔ (x : G) ∈ W.M := by
  let g := W.bd.toIntLinearMap.codRestrict W.incl.ker.toIntSubmodule W.bd_mem
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := (W.atBoundary _).mp y.property
    exact ⟨x, Subtype.ext hx⟩
  let q := (proj W.Q).comp W.ev.toIntLinearMap
  have hker : g.ker ≤ q.ker := by
    intro x hx
    have hb : W.bd x = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    obtain ⟨v, rfl⟩ := (W.atRel _).mp hb
    exact proj_zero.mpr ⟨v, (W.gram v).symm⟩
  let f := (g.ker.liftQ q hker).comp (g.quotKerEquivOfSurjective hg).symm.toLinearMap
  have hf (a : R) : f (g a) = proj W.Q (W.ev a) := by
    change g.ker.liftQ q hker ((g.quotKerEquivOfSurjective hg).symm (g a)) = _
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
    rfl
  refine ⟨f.toAddMonoidHom, ?_, hf, ?_⟩
  · intro z
    obtain ⟨w, rfl⟩ := proj_surj W.Q z
    obtain ⟨a, rfl⟩ := W.onto w
    exact ⟨g a, hf a⟩
  · intro x
    constructor
    · obtain ⟨a, rfl⟩ := hg x
      intro hx
      change f (g a) = 0 at hx
      rw [hf, proj_zero] at hx
      obtain ⟨v, hv⟩ := hx
      refine AddSubgroup.mem_map.mpr ⟨a - W.rel v, ?_, ?_⟩
      · rw [AddMonoidHom.mem_ker, map_sub, W.gram, hv, sub_self]
      · rw [map_sub, (W.atRel _).mpr ⟨v, rfl⟩, sub_zero]
        rfl
    · rintro ⟨a, ha, hb⟩
      have hx : x = g a := Subtype.ext hb.symm
      change f x = 0
      rw [hx, hf, AddMonoidHom.mem_ker.mp ha, map_zero]

variable [Finite H]

theorem eval_torsion (x : R) : W.ev x = 0 ↔ ∃ k : ℕ, 0 < k ∧ k • x = 0 := by
  constructor
  · intro hx
    refine ⟨Nat.card W.ev.ker, W.torsionCard.symm ▸ Nat.card_pos (α := H), ?_⟩
    exact congrArg (fun u : W.ev.ker => (u : R))
      (card_nsmul_eq_zero' (x := (⟨x, hx⟩ : W.ev.ker)))
  · rintro ⟨k, hk, h⟩
    have he := congrArg W.ev h
    rw [map_nsmul, map_zero, ← natCast_zsmul (W.ev x) k] at he
    exact (smul_eq_zero_iff_right (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)).mp he

theorem rel_in_ker (v : Fin n → ℤ) (hv : W.ev (W.rel v) = 0) : v = 0 := by
  obtain ⟨k, hk, he⟩ := (W.eval_torsion _).mp hv
  have h : k • v = 0 := W.mono (by rw [map_nsmul, map_zero, he])
  rw [← natCast_zsmul v k] at h
  exact (smul_eq_zero_iff_right (by exact_mod_cast hk.ne' : (k : ℤ) ≠ 0)).mp h

theorem gram_inj : Function.Injective W.Q.mulVec := by
  intro x y he
  exact sub_eq_zero.mp (W.rel_in_ker _ (by rw [W.gram, mulVec_sub, he, sub_self]))

theorem M_card : Nat.card W.M = Nat.card H := by
  let f : W.ev.ker → W.M := fun x =>
    ⟨W.bd x, AddSubgroup.mem_map.mpr ⟨x, x.property, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b h
      have hb : W.bd (a.val - b.val) = 0 :=
        by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val h
      obtain ⟨v, hv⟩ := (W.atRel _).mp hb
      have hz := W.rel_in_ker v (by
        rw [hv, map_sub, AddMonoidHom.mem_ker.mp a.property,
          AddMonoidHom.mem_ker.mp b.property, sub_self])
      rw [hz, map_zero] at hv
      exact Subtype.ext (sub_eq_zero.mp hv.symm)
    · rintro ⟨x, a, ha, hx⟩
      exact ⟨⟨a, ha⟩, Subtype.ext hx⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm.trans W.torsionCard

/-- The determinant and subgroup orders follow from the two exactness
conditions by counting the fibers of the two successive quotients. -/
theorem order (hs : Function.Surjective W.incl) :
    Nat.card G = Nat.card H ^ 2 * W.Q.det.natAbs := by
  obtain ⟨f, hf, _, hk⟩ := W.exists_quotient
  have hq : Nat.card (Coker W.Q) = W.Q.det.natAbs := by
    let e := LinearEquiv.ofInjective W.Q.mulVecLin W.gram_inj
    have he := Submodule.natAbs_det_equiv W.Q.mulVecLin.range e
    rw [← Matrix.det_mulVecLin W.Q]
    exact he.symm
  have ht : Nat.card f.ker = Nat.card W.M := by
    let equiv : f.ker ≃ W.M :=
      { toFun := fun x => ⟨x.val.val, (hk _).mp x.property⟩
        invFun := fun x => ⟨⟨x.val, W.M_le x.property⟩, (hk _).mpr x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Nat.card_congr equiv
  rw [← AddSubgroup.card_ker_mul_card_of_surjective hs,
    ← AddSubgroup.card_ker_mul_card_of_surjective hf, ht, W.M_card, hq]
  ring

/-- The signed isometry on the subquotient, with the boundary class as
the first argument of the quotient map. -/
theorem subquotient [Finite G] {b : Form G} (hc : W.Compatible b)
    (hs : Function.Surjective W.incl) (hQ : W.Q.IsSymm) :
    ∃ (hd : W.Q.det ≠ 0) (s : ℤ)
      (f : (W.incl.ker ⧸ W.M.addSubgroupOf W.incl.ker) ≃+ Coker W.Q),
      s ^ 2 = 1 ∧ ∀ x y : W.incl.ker, b.pair x.val y.val =
        s • (discriminant hQ hd).pair (f x) (f y) := by
  have hd : W.Q.det ≠ 0 := by
    intro he
    have h := W.order hs
    rw [he, Int.natAbs_zero, mul_zero] at h
    exact Nat.card_pos.ne' h
  obtain ⟨f, hf, he, hk⟩ := W.exists_quotient
  have hker : W.M.addSubgroupOf W.incl.ker = f.ker :=
    AddSubgroup.ext fun x => (hk x).symm
  let e := (QuotientAddGroup.quotientAddEquivOfEq hker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective f hf)
  obtain ⟨s, hsign, hval⟩ := hc
  refine ⟨hd, s, e, hsign, ?_⟩
  intro x y
  obtain ⟨u, hu⟩ := (W.atBoundary _).mp x.property
  obtain ⟨v, hv⟩ := (W.atBoundary _).mp y.property
  have hx : (⟨W.bd u, W.bd_mem u⟩ : W.incl.ker) = x := Subtype.ext hu
  have hy : (⟨W.bd v, W.bd_mem v⟩ : W.incl.ker) = y := Subtype.ext hv
  change b.pair x.val y.val = s • (discriminant hQ hd).pair (f x) (f y)
  rw [← hx, ← hy, he, he, discriminant_proj]
  exact hval u v

end Filling

end Linking
