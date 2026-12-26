module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.Ring
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Algebra.Group.Subgroup.Finite

public section

namespace Linking

open AddSubgroup

abbrev QZ := AddCircle (1 : ℚ)

variable {G : Type*} [AddCommGroup G] {p : ℕ}

/-- A nonsingular symmetric linking form on an additive group. -/
structure Form (G : Type*) [AddCommGroup G] where
  pair : G →+ G →+ QZ
  symm : ∀ x y, pair x y = pair y x
  nondeg : ∀ x, (∀ y, pair x y = 0) → x = 0

/-- An isotropic subgroup is one on which the pairing vanishes. -/
@[expose] def Form.Isotropic (b : Form G) (M : AddSubgroup G) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, b.pair x y = 0

private theorem cancel_prime_smul [hp : Fact p.Prime] {x : G} {k : ℕ}
    (hx : p • x = 0) (hk : ¬p ∣ k) (h : k • x = 0) : x = 0 := by
  by_contra hne
  exact hk ((addOrderOf_eq_prime hx hne) ▸
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr h : addOrderOf x ∣ k))

private theorem prime_smul_mem [Fact p.Prime] {x : G} {M : AddSubgroup G} {k : ℕ}
    (hx : p • x = 0) (hk : ¬p ∣ k) (h : k • x ∈ M) : x ∈ M := by
  apply (QuotientAddGroup.eq_zero_iff x).mp
  change (QuotientAddGroup.mk' M) x = 0
  refine cancel_prime_smul (p := p) ?_ hk ?_
  · rw [← map_nsmul, hx, map_zero]
  · rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr h

/-- Adjoining an outside element of order p removes the remaining p from the index. -/
private theorem index_coprime_after_adjoining [hp : Fact p.Prime]
    {L : AddSubgroup G} (hL : ¬p ^ 2 ∣ L.index)
    {x : G} (hx : addOrderOf x = p) (ho : x ∉ L) :
    ¬p ∣ (L ⊔ zmultiples x).index := by
  have hr : L.relIndex (zmultiples x) = p := by
    refine (hp.out.eq_one_or_self_of_dvd _ ?_).resolve_left ?_
    · simpa [Nat.card_zmultiples, hx] using L.relIndex_dvd_card (zmultiples x)
    · exact fun h => ho (zmultiples_le.mp (relIndex_eq_one.mp h))
  have hz := relIndex_mul_index (show L ≤ L ⊔ zmultiples x from le_sup_left)
  rw [relIndex_sup_left, hr] at hz
  intro h
  apply hL
  rw [← hz, sq]
  exact Nat.mul_dvd_mul_left _ h

private theorem orthogonal_generators [Fact p.Prime] (b : Form G) {x g t : G}
    (hi : ¬p ∣ (zmultiples g ⊔ zmultiples x).index)
    (ht : p • t = 0) (hg : b.pair t g = 0) (hx : b.pair t x = 0) : t = 0 := by
  apply b.nondeg
  intro y
  apply cancel_prime_smul (p := p) _ hi
  · rw [← map_nsmul]
    obtain ⟨u, hu, v, hv, eq⟩ := mem_sup.mp
      ((zmultiples g ⊔ zmultiples x).nsmul_index_mem y)
    obtain ⟨a, rfl⟩ := mem_zmultiples_iff.mp hu
    obtain ⟨c, rfl⟩ := mem_zmultiples_iff.mp hv
    rw [← eq, map_add, map_zsmul, map_zsmul, hg, hx, smul_zero, smul_zero, zero_add]
  · rw [b.symm, ← map_nsmul, ht, map_zero]

private theorem torsion_ratio [hp : Fact p.Prime] {u v : QZ}
    (hu : p • u = 0) (hv : p • v = 0) (hne : v ≠ 0) :
    ∃ a c : ℕ, ¬ p ∣ a ∧ a • u = c • v := by
  have : Fact (0 < (1 : ℚ)) := ⟨zero_lt_one⟩
  obtain ⟨a, ha, he⟩ := (AddCircle.nsmul_eq_zero_iff hp.out.pos).mp hv
  obtain ⟨c, _, hd⟩ := (AddCircle.nsmul_eq_zero_iff hp.out.pos).mp hu
  refine ⟨a, c, ?_, ?_⟩
  · intro h
    have haz : a = 0 := by
      by_contra hn
      exact (not_le_of_gt ha) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
    apply hne
    rw [← he, haz]
    simp
  · rw [← he, ← hd, ← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul]
    congr 1
    ring

theorem cyclic_index_factor (g : G) :
    addOrderOf g * (zmultiples g).index = Nat.card G := by
  rw [← Nat.card_zmultiples, card_mul_index]

private theorem square_order [hp : Fact p.Prime] {g : G} (hd : p ^ 3 ∣ Nat.card G)
    (hi : ¬p ^ 2 ∣ (zmultiples g).index) : p ^ 2 ∣ addOrderOf g := by
  rw [← cyclic_index_factor g, pow_succ] at hd
  by_cases h : p ∣ (zmultiples g).index
  · obtain ⟨a, ha⟩ := h
    rw [ha, mul_left_comm, mul_comm (p ^ 2)] at hd
    have hn : ¬p ∣ a := by
      intro h
      apply hi
      rw [ha, sq]
      exact Nat.mul_dvd_mul_left p h
    exact ((hp.out.coprime_iff_not_dvd.mpr hn).pow_left 2).dvd_of_dvd_mul_right
      (Nat.dvd_of_mul_dvd_mul_left hp.out.pos hd)
  · exact ((hp.out.coprime_iff_not_dvd.mpr h).pow_left 2).dvd_of_dvd_mul_right
      ((dvd_mul_right _ _).trans hd)

variable [Finite G]

private theorem line_generator [hp : Fact p.Prime] (g : G) (hm : p ^ 2 ∣ addOrderOf g) :
    ∃ t : G, t ≠ 0 ∧ p • t = 0 ∧ t ∈ zmultiples g ∧
      (∃ z : G, t = p • z) ∧
      ∀ x ∈ zmultiples g, p • x = 0 → x ∈ zmultiples t := by
  obtain ⟨k, hk⟩ := hm
  rw [sq, mul_assoc] at hk
  let t := (p * k) • g
  have ht : p • t = 0 := by
    unfold t
    rw [← mul_smul, ← hk, addOrderOf_nsmul_eq_zero]
  have hn : t ≠ 0 := by
    intro h
    have hkpos : 0 < p * k := by
      have hpos := addOrderOf_pos g
      rw [hk] at hpos
      exact Nat.pos_of_ne_zero fun he => by simp [he] at hpos
    have hle := Nat.le_of_dvd hkpos (addOrderOf_dvd_iff_nsmul_eq_zero.mpr
      (show (p * k) • g = 0 from h))
    rw [hk] at hle
    exact (not_lt_of_ge hle) (by simpa using Nat.mul_lt_mul_of_pos_right hp.out.one_lt hkpos)
  refine ⟨t, hn, ht, (zmultiples g).nsmul_mem (mem_zmultiples g) _, ⟨k • g, mul_smul ..⟩, ?_⟩
  rintro x hx hpx
  obtain ⟨a, rfl⟩ := mem_zmultiples_iff.mp hx
  have hd : (↑(p * k : ℕ) : ℤ) ∣ a := by
    apply Int.dvd_of_mul_dvd_mul_left (show (p : ℤ) ≠ 0 by exact_mod_cast hp.out.ne_zero)
    rw [← Nat.cast_mul, ← hk, addOrderOf_dvd_iff_zsmul_eq_zero, mul_smul]
    simpa using hpx
  obtain ⟨u, rfl⟩ := hd
  exact mem_zmultiples_iff.mpr ⟨u, by rw [mul_comm, mul_smul, natCast_zsmul]⟩

/-- In a nonsingular linking form of order divisible by p³, a cyclic
subgroup of index not divisible by p² determines a unique isotropic line.
Every isotropic subgroup of order divisible by p contains that line. -/
theorem Form.isotropic_line [hp : Fact p.Prime] (b : Form G)
    (hd : p ^ 3 ∣ Nat.card G) (g : G) (hi : ¬p ^ 2 ∣ (zmultiples g).index) :
    ∃ L : AddSubgroup G, Nat.card L = p ∧ b.Isotropic L ∧
      ∀ M : AddSubgroup G, b.Isotropic M → p ∣ Nat.card M → L ≤ M := by
  obtain ⟨t, ht, hpt, htgmem, ⟨z, hz⟩, hline⟩ := line_generator g (square_order hd hi)
  have hot := addOrderOf_eq_prime hpt ht
  have hr (x : G) (hx : p • x = 0) : b.pair t x = 0 := by
    rw [hz, map_nsmul, AddMonoidHom.nsmul_apply, ← map_nsmul, hx, map_zero]
  have hcard : Nat.card (zmultiples t) = p := by rw [Nat.card_zmultiples, hot]
  refine ⟨zmultiples t, hcard, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨a, rfl⟩ := mem_zmultiples_iff.mp hx
    obtain ⟨c, rfl⟩ := mem_zmultiples_iff.mp hy
    rw [map_zsmul b.pair, AddMonoidHom.zsmul_apply, map_zsmul, hr t hpt, smul_zero, smul_zero]
  intro M hM hm
  obtain ⟨u, hu⟩ := exists_prime_addOrderOf_dvd_card' p hm
  let x := (u : G)
  have ho : addOrderOf x = p := (AddSubgroup.addOrderOf_coe u).trans hu
  have hpx : p • x = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ho)
  have hin : x ∈ zmultiples g := by
    by_contra hn
    have hj := index_coprime_after_adjoining hi ho hn
    have htg : b.pair t g ≠ 0 := fun he =>
      ht (orthogonal_generators b hj hpt he (hr x hpx))
    obtain ⟨a, c, ha, he⟩ := torsion_ratio (p := p)
      (u := b.pair x g) (v := b.pair t g)
      (by rw [b.symm, ← map_nsmul, hpx, map_zero])
      (by rw [b.symm, ← map_nsmul, hpt, map_zero]) htg
    have hh : a • x - c • t = 0 := by
      apply orthogonal_generators b hj
      · rw [smul_sub, smul_comm p a, smul_comm p c, hpx, hpt, smul_zero, smul_zero, sub_self]
      · rw [map_sub, AddMonoidHom.sub_apply, map_nsmul, map_nsmul,
          AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, he, sub_self]
      · rw [map_sub, AddMonoidHom.sub_apply, map_nsmul, map_nsmul,
          AddMonoidHom.nsmul_apply, AddMonoidHom.nsmul_apply, hr x hpx,
          hM x u.property x u.property, smul_zero, smul_zero, sub_self]
    apply hn
    apply prime_smul_mem hpx ha
    rw [sub_eq_zero.mp hh]
    exact (zmultiples g).nsmul_mem htgmem _
  have hle := zmultiples_le.mpr (hline x hin hpx)
  have heq := AddSubgroup.eq_of_le_of_card_ge hle (by rw [hcard, Nat.card_zmultiples, ho])
  rw [← heq]
  exact zmultiples_le.mpr u.property

/-- There is exactly one isotropic subgroup of order p. -/
theorem Form.unique_isotropic [hp : Fact p.Prime] (b : Form G)
    (hd : p ^ 3 ∣ Nat.card G) (g : G) (hi : ¬p ^ 2 ∣ (zmultiples g).index) :
    ∃! L : AddSubgroup G, Nat.card L = p ∧ b.Isotropic L := by
  obtain ⟨L, hL, hI, h⟩ := b.isotropic_line hd g hi
  refine ⟨L, ⟨hL,hI⟩, fun M hM => ?_⟩
  exact (AddSubgroup.eq_of_le_of_card_ge (h M hM.2 (dvd_of_eq hM.1.symm))
    (by rw [hM.1, hL])).symm

end Linking
