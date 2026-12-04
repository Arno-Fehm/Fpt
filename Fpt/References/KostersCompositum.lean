import Fpt.References.KostersTwist
import Mathlib.FieldTheory.Normal.Basic

/-! The joint Frobenius automorphism in Kösters' constant-field
compositum. Automorphisms glue precisely when their restrictions agree
on the common field. -/
namespace Fpt.Kosters
noncomputable section
open IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L]

/-- An automorphism of one normal factor that fixes its intersection
with another intermediate field lifts while fixing that field pointwise. -/
theorem lift_fixing_factor (A B : IntermediateField K L) [Normal K A]
    (a : A ≃ₐ[K] A) (fix : ∀ x : A, (x:L)∈B → a x=x) :
    ∃ g : L ≃ₐ[K] L, AlgEquiv.restrictNormalHom A g=a ∧ ∀ x∈B, g x=x := by
  let r : (L ≃ₐ[K] L) →* (A ≃ₐ[K] A) := AlgEquiv.restrictNormalHom A
  let H := B.fixingSubgroup.map r
  have ha : a∈H := by
    rw [←fixingSubgroup_fixedField H,IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    apply fix
    rw [← IsGalois.fixedField_fixingSubgroup B,mem_fixedField_iff]
    intro g hg
    have h := (mem_fixedField_iff H x).mp hx (r g) ⟨g,hg,rfl⟩
    exact (AlgEquiv.restrictNormalHom_apply A g x).symm.trans (congrArg Subtype.val h)
  obtain ⟨g,hg,eq⟩ := ha
  exact ⟨g,eq,(mem_fixingSubgroup_iff B g).mp hg⟩

/-- The finite Galois fiber-product property of the two restrictions,
including the case of a nontrivial intersection of the two factors. -/
theorem joint_automorphism (A B : IntermediateField K L) [Normal K A] [Normal K B]
    (a : A ≃ₐ[K] A) (b : B ≃ₐ[K] B)
    (agree : ∀ (x : A) (y : B), (x:L)=(y:L) → (a x:L)=(b y:L)) :
    ∃ g : L ≃ₐ[K] L, AlgEquiv.restrictNormalHom A g=a ∧ AlgEquiv.restrictNormalHom B g=b := by
  let r : (L ≃ₐ[K] L) →* (A ≃ₐ[K] A) := AlgEquiv.restrictNormalHom A
  let s : (L ≃ₐ[K] L) →* (B ≃ₐ[K] B) := AlgEquiv.restrictNormalHom B
  let h := b.liftNormal L
  have hh : AlgEquiv.restrictNormalHom B h=b := b.restrict_liftNormal L
  have compat (x : A) (hx : (x:L)∈B) : a x=r h x := by
    apply Subtype.ext
    have hb := congrArg (fun g : B ≃ₐ[K] B => (g ⟨(x:L),hx⟩:L)) hh
    exact (agree x ⟨(x:L),hx⟩ rfl).trans (hb.symm.trans
      ((AlgEquiv.restrictNormalHom_apply B h ⟨_,hx⟩).trans
      (AlgEquiv.restrictNormalHom_apply A h x).symm))
  obtain ⟨u,huA,huB⟩ := lift_fixing_factor A B ((r h)⁻¹*a) (by
    intro x hx
    rw [AlgEquiv.mul_apply,compat x hx]
    exact (r h).symm_apply_apply x)
  have uB : s u=1 := by
    ext x
    exact (AlgEquiv.restrictNormalHom_apply B u x).trans (huB x x.2)
  refine ⟨h*u,?_,?_⟩
  · change r (h*u)=a
    change r u=(r h)⁻¹*a at huA
    rw [map_mul,huA,mul_inv_cancel_left]
  · change s (h*u)=b
    change s h=b at hh
    rw [map_mul,uB,mul_one,hh]

omit [FiniteDimensional K L] [IsGalois K L] in
/-- The order of the joint automorphism is the order of the constant
field factor when that factor's order is divisible by the other one. -/
theorem joint_order (A B : IntermediateField K L) [Normal K A] [Normal K B]
    (full : A ⊔ B=⊤) (g : L ≃ₐ[K] L)
    (dvd : orderOf (AlgEquiv.restrictNormalHom A g) ∣ orderOf (AlgEquiv.restrictNormalHom B g)) :
    orderOf g=orderOf (AlgEquiv.restrictNormalHom B g) := by
  let n := orderOf (AlgEquiv.restrictNormalHom B g)
  apply Nat.dvd_antisymm _ (orderOf_map_dvd _ _)
  apply orderOf_dvd_iff_pow_eq_one.mpr
  change g^n=1
  have hA : AlgEquiv.restrictNormalHom A (g^n)=1 := by
    rw [map_pow]
    exact orderOf_dvd_iff_pow_eq_one.mp dvd
  have hB : AlgEquiv.restrictNormalHom B (g^n)=1 := by rw [map_pow]; exact pow_orderOf_eq_one _
  apply Subgroup.mem_bot.mp
  rw [← fixingSubgroup_top,← full,fixingSubgroup_sup]
  constructor
  · apply (mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    exact (AlgEquiv.restrictNormalHom_apply A (g^n) ⟨x,hx⟩).symm.trans
      (congrArg (fun u : A ≃ₐ[K] A => (u ⟨x,hx⟩:L)) hA)
  · apply (mem_fixingSubgroup_iff _ _).mpr
    intro x hx
    exact (AlgEquiv.restrictNormalHom_apply B (g^n) ⟨x,hx⟩).symm.trans
      (congrArg (fun u : B ≃ₐ[K] B => (u ⟨x,hx⟩:L)) hB)

end
end Fpt.Kosters
