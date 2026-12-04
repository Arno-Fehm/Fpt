import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.Abel

/-! The degree-one Kummer sequence, proved directly on cocycles. For the
usual continuous Galois cochains, A is the geometric points, Z the one-cocycles,
and d sends a point to its coboundary. Only surjectivity of doubling on A
is needed. -/
namespace Fpt.Kummer
noncomputable section
open QuotientAddGroup

variable {A Z : Type*} [AddCommGroup A] [AddCommGroup Z]

abbrev torsionTwo (G : Type*) [AddCommGroup G] := (nsmulAddMonoidHom (α := G) 2).ker
abbrev modTwo (G : Type*) [AddCommGroup G] := G ⧸ (nsmulAddMonoidHom (α := G) 2).range

private theorem classZero {G : Type*} [AddCommGroup G] (S : AddSubgroup G) (g : G) :
    mk' S g = 0 ↔ g ∈ S := eq_zero_iff g

variable (d : A →+ Z)

def boundaryTwo : torsionTwo A →+ torsionTwo Z :=
  (d.comp (torsionTwo A).subtype).codRestrict _ (fun a => by
    change 2 • d a.val = 0
    rw [←map_nsmul,show 2 • a.val = 0 from a.property,map_zero])

abbrev HOne := Z ⧸ d.range
abbrev HOneTwo := torsionTwo Z ⧸ (boundaryTwo d).range

/-- Forget that the values of the cocycle are killed by two. -/
def forget : HOneTwo d →+ HOne d :=
  QuotientAddGroup.map _ _ (torsionTwo Z).subtype (by rintro _ ⟨a,rfl⟩; exact ⟨a.val,rfl⟩)

@[simp] theorem forget_mk (z : torsionTwo Z) :
    forget d (mk' _ z) = mk' _ z.val := rfl

abbrev halves := (torsionTwo Z).comap d

/-- A point b such that d(b) is killed by two represents the rational
point 2b modulo doubling and the Kummer class of its cocycle d(b). -/
private def doublePoint : halves d →+ d.ker :=
  ((nsmulAddMonoidHom (α := A) 2).comp (halves d).subtype).codRestrict _ (fun b => by
    change d (2 • b.val) = 0
    rw [map_nsmul]
    exact b.property)

private def pointClass : halves d →+ modTwo d.ker := (mk' _).comp (doublePoint d)

private def cocycleClass : halves d →+ HOneTwo d :=
  (mk' _).comp ((d.comp (halves d).subtype).codRestrict _ (fun b => b.property))

private theorem pointClass_surj (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2)) :
    Function.Surjective (pointClass d) := by
  intro q
  obtain ⟨a,rfl⟩ := mk'_surjective _ q
  obtain ⟨b,hb⟩ := twice a.val
  change 2 • b = a.val at hb
  have hd : 2 • d b = 0 := by rw [←map_nsmul,hb]; exact a.property
  let s : halves d := ⟨b,hd⟩
  have e : doublePoint d s = a := Subtype.ext hb
  exact ⟨s,congrArg (mk' _) e⟩

private theorem classKernel : (pointClass d).ker = (cocycleClass d).ker := by
  ext b
  change mk' _ (doublePoint d b) = 0 ↔
    mk' (boundaryTwo d).range (⟨d b.val,b.property⟩ : torsionTwo Z) = 0
  rw [mk'_apply,mk'_apply,eq_zero_iff,eq_zero_iff]
  constructor
  · rintro ⟨a,ha⟩
    have e : 2 • a.val = 2 • b.val := congrArg Subtype.val ha
    have ht : 2 • (b.val-a.val) = 0 := by rw [nsmul_sub,e,sub_self]
    refine ⟨⟨b.val-a.val,ht⟩,Subtype.ext ?_⟩
    change d (b.val-a.val) = d b.val
    rw [map_sub,show d a.val = 0 from a.property,sub_zero]
  · rintro ⟨v,hv⟩
    have e : d v.val = d b.val := congrArg Subtype.val hv
    have hp : d (b.val-v.val) = 0 := by rw [map_sub,e,sub_self]
    refine ⟨⟨b.val-v.val,hp⟩,Subtype.ext ?_⟩
    change 2 • (b.val-v.val) = 2 • b.val
    rw [nsmul_sub,show 2 • v.val = 0 from v.property,sub_zero]

private def pointEquiv (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2)) :
    modTwo d.ker ≃+ (cocycleClass d).range :=
  (quotientKerEquivOfSurjective (pointClass d) (pointClass_surj d twice)).symm.trans
    ((quotientAddEquivOfEq (classKernel d)).trans (quotientKerEquivRange (cocycleClass d)))

/-- The Kummer injection from rational points modulo doubling. -/
def delta (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2)) :
    modTwo d.ker →+ HOneTwo d :=
  (cocycleClass d).range.subtype.comp (pointEquiv d twice).toAddMonoidHom

theorem delta_injective (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2)) :
    Function.Injective (delta d twice) :=
  Subtype.val_injective.comp (pointEquiv d twice).injective

private theorem cocycleClass_range : (cocycleClass d).range = (forget d).ker := by
  ext q
  obtain ⟨z,rfl⟩ := mk'_surjective _ q
  change _ ↔ mk' d.range z.val = 0
  rw [classZero]
  constructor
  · rintro ⟨b,hb⟩
    have hzero : forget d (cocycleClass d b)=0 := by
      change mk' d.range (d b.val) = 0
      exact (eq_zero_iff _).mpr ⟨_,rfl⟩
    rw [hb,forget_mk,classZero] at hzero
    exact hzero
  · rintro ⟨b,hb⟩
    refine ⟨⟨b,?_⟩,?_⟩
    · change 2 • d b=0
      rw [hb]; exact z.property
    · apply congrArg (mk' _)
      exact Subtype.ext hb

theorem delta_range (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2)) :
    (delta d twice).range = (forget d).ker := by
  rw [←cocycleClass_range]
  ext q
  constructor
  · rintro ⟨a,rfl⟩
    exact ((pointEquiv d twice) a).property
  · intro hq
    obtain ⟨a,ha⟩ := (pointEquiv d twice).surjective ⟨q,hq⟩
    exact ⟨a,congrArg Subtype.val ha⟩

/-- Every class killed by two has a representative with values in the
two-torsion: if 2z=d(a), choose b with 2b=a and replace z by z-d(b). -/
theorem forget_range (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2)) :
    (forget d).range = torsionTwo (HOne d) := by
  ext q
  obtain ⟨z,rfl⟩ := mk'_surjective _ q
  change _ ↔ 2 • mk' d.range z=0
  rw [←map_nsmul,classZero]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨w,rfl⟩ := mk'_surjective _ c
    have hz : 2 • mk' d.range z = 0 := by
      rw [←hc,forget_mk,←map_nsmul,show 2 • w.val=0 from w.property,map_zero]
    rwa [←map_nsmul,classZero] at hz
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := twice a
    change 2 • b=a at hb
    have hw : 2 • (z-d b) = 0 := by rw [nsmul_sub,←map_nsmul,hb,ha,sub_self]
    refine ⟨mk' _ ⟨z-d b,hw⟩,?_⟩
    change mk' d.range (z-d b) = mk' d.range z
    rw [map_sub,show mk' d.range (d b)=0 from (eq_zero_iff _).mpr ⟨_,rfl⟩,sub_zero]

end
end Fpt.Kummer
