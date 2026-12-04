import Fpt.References.MilneCasselsTate.KummerTorsionCoefficients

/-! Division of a locally trivial torsor and lifting a Selmer class to a higher level. -/
namespace Fpt.MilneCasselsTate
open Fpt.Kummer Fpt.CharThree Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq

variable {A Z : Type*} [AddCommGroup A] [AddCommGroup Z] (d : A →+ Z)

private def boundaryAt (n : ℕ) : torsionModule A n →+ torsionModule Z n :=
  (d.comp (torsionModule A n).subtype).codRestrict _ fun x => by
    change n • d x.val = 0
    rw [← map_nsmul, show n • x.val = 0 from x.property, map_zero]

/-- First cohomology computed with cochains and coboundaries killed by n. -/
abbrev torsionHOneAt (n : ℕ) := torsionModule Z n ⧸ (boundaryAt d n).range

def forgetAt (n : ℕ) : torsionHOneAt d n →+ HOne d :=
  QuotientAddGroup.map _ _ (torsionModule Z n).subtype (by
    rintro _ ⟨a, rfl⟩
    exact ⟨a.val, rfl⟩)

private def lowerTorsion (m n : ℕ) : torsionModule Z (n*m) →+ torsionModule Z n :=
  ((nsmulAddMonoidHom (α := Z) m).comp (torsionModule Z (n*m)).subtype).codRestrict _ fun x => by
    change n • (m • x.val) = 0
    rw [← mul_nsmul, Nat.mul_comm]
    exact x.property

def lowerLevel (m n : ℕ) : torsionHOneAt d (n*m) →+ torsionHOneAt d n :=
  QuotientAddGroup.map _ _ (lowerTorsion m n) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨lowerTorsion m n a, Subtype.ext (map_nsmul d m a.val)⟩)

theorem forget_lowerLevel (m n : ℕ) (u : torsionHOneAt d (n*m)) :
    forgetAt d n (lowerLevel d m n u) = m • forgetAt d (n*m) u := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ u
  exact map_nsmul (QuotientAddGroup.mk' d.range) m z.val

theorem exists_torsionHOneAt (n : ℕ) (onto : Function.Surjective (nsmulAddMonoidHom (α := A) n))
    (x : HOne d) (hx : n • x = 0) : ∃ t : torsionHOneAt d n, forgetAt d n t = x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [← map_nsmul] at hx
  obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp hx
  obtain ⟨b, hb⟩ := onto a
  let t : torsionModule Z n := ⟨z - d b, by
    change n • (z - d b) = 0
    rw [nsmul_sub, ← map_nsmul, show n • b = a from hb, ha, sub_self]⟩
  refine ⟨QuotientAddGroup.mk' _ t, ?_⟩
  change QuotientAddGroup.mk' d.range (z - d b) = _
  rw [map_sub, show QuotientAddGroup.mk' d.range (d b) = 0 from
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨b, rfl⟩, sub_zero]

/-- A specified Selmer class lifts from level n to level nm exactly when its torsor
class is divisible by m inside the subgroup of locally trivial classes. -/
theorem selmer_lift_iff_division (S : AddSubgroup (HOne d)) (m n : ℕ)
    (onto : Function.Surjective (nsmulAddMonoidHom (α := A) m)) (x : torsionHOneAt d n) :
    (∃ u : torsionHOneAt d (n*m), forgetAt d (n*m) u ∈ S ∧ lowerLevel d m n u = x) ↔
      ∃ y : S, m • y.val = forgetAt d n x := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨_, hu⟩, (forget_lowerLevel d m n u).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    let q := QuotientAddGroup.mk' d.range
    obtain ⟨w, hw⟩ := QuotientAddGroup.mk'_surjective d.range y.val
    have eq : q (m • w - z.val) = 0 := by
      rw [map_sub, map_nsmul, show q w = _ from hw, hy]
      exact sub_self _
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).mp eq
    obtain ⟨b, hb⟩ := onto a
    have step : m • (w - d b) = z.val := by
      rw [nsmul_sub, ← map_nsmul, show m • b = a from hb, ha, sub_sub_cancel]
    let v : torsionModule Z (n*m) := ⟨w - d b, by
      change (n*m) • (w - d b) = 0
      rw [Nat.mul_comm, mul_nsmul, step]
      exact z.property⟩
    refine ⟨QuotientAddGroup.mk' _ v, ?_, ?_⟩
    · change q (w - d b) ∈ S
      rw [map_sub, show q (d b) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr ⟨b, rfl⟩,
        sub_zero, show q w = _ from hw]
      exact y.property
    · exact congrArg (QuotientAddGroup.mk' _) (Subtype.ext step : lowerTorsion m n v = z)

theorem selmer_subtype_lift_iff (S : AddSubgroup (HOne d)) (m n : ℕ)
    (onto : Function.Surjective (nsmulAddMonoidHom (α := A) m)) (x : torsionHOneAt d n) :
    (∃ u : S.comap (forgetAt d (n*m)), lowerLevel d m n u.val = x) ↔
      ∃ y : S, m • y.val = forgetAt d n x := by
  apply Iff.trans _ (selmer_lift_iff_division d S m n onto x)
  exact ⟨fun ⟨u, h⟩ => ⟨u.val, u.property, h⟩, fun ⟨u, hu, h⟩ => ⟨⟨u, hu⟩, h⟩⟩

section Curve
variable {k : Type} [Field k] [CharP k 3] (a b : RatFunc k) (ha : a ≠ 0)
local notation "δ" => geometricCoboundary (shortModel a b)

/-- A class in H¹(K,E[n]) satisfies the Selmer conditions when its image in
H¹(K,E) is trivial at every place. At level two this is the project's Selmer group. -/
def powerSelmer (n : ℕ) := (shaGroup a b).comap (forgetAt δ n)

theorem powerSelmer_two (x : HOneTwo δ) :
    x ∈ powerSelmer a b 2 ↔ x ∈ selmerGroup a b ha := by
  rw [mem_selmerGroup_iff_locally_trivial]
  exact AddSubgroup.mem_iInf

include ha in
theorem powerSelmer_lift_iff (e n : ℕ) (x : torsionHOneAt δ n) :
    (∃ u : powerSelmer a b (n*2^e), lowerLevel δ (2^e) n u.val = x) ↔
      ∃ y : shaGroup a b, (2^e : ℕ) • y.val = forgetAt δ n x :=
  selmer_subtype_lift_iff δ (shaGroup a b) (2^e) n (twoPow_surjective (geometric_doubling a b ha) e) x

end Curve
end
end Fpt.MilneCasselsTate
