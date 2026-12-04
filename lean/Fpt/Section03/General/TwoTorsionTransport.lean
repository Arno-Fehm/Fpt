import Fpt.Section03.General.ContinuousKummer

/-! An isomorphism of elliptic point groups which intertwines the
Galois actions on two-torsion induces an isomorphism on H¹ of the
two-torsion, including when its action on the ambient points is twisted. -/
namespace Fpt.Kummer
noncomputable section
open QuotientAddGroup

variable {Γ A B : Type*} [Group Γ] [AddCommGroup A] [AddCommGroup B] [DistribMulAction Γ A] [DistribMulAction Γ B]

/-- An additive equivalence restricts to the kernel of doubling. -/
def twoTorsionCongr (e : A ≃+ B) : torsionTwo A ≃+ torsionTwo B where
  toFun x := ⟨e x.val,by change (2:ℕ) • e x.val=0; rw [←map_nsmul,show (2:ℕ) • x.val=0 from x.property,map_zero]⟩
  invFun x := ⟨e.symm x.val,by change (2:ℕ) • e.symm x.val=0; rw [←map_nsmul,show (2:ℕ) • x.val=0 from x.property,map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (e.map_add x.val y.val)

/-- The compatibility required on the kernel of doubling. -/
def EquivariantOnTwo (e : A ≃+ B) : Prop :=
  ∀ g : Γ, ∀ a : A, (2:ℕ) • a=0 → e (g • a)=g • e a

theorem EquivariantOnTwo.symm {e : A ≃+ B} (h : EquivariantOnTwo (Γ:=Γ) e) :
    EquivariantOnTwo (Γ:=Γ) e.symm := by
  intro g b hb
  apply e.injective
  have ht : (2:ℕ) • e.symm b=0 := by rw [←map_nsmul,hb,map_zero]
  rw [e.apply_symm_apply,h g _ ht,e.apply_symm_apply]

variable [TopologicalSpace Γ] [TopologicalSpace A] [TopologicalSpace B]
  [IsTopologicalAddGroup A] [IsTopologicalAddGroup B]

private theorem twice_cocycle_value (c : torsionTwo (cocycles Γ A)) (g : Γ) : (2:ℕ) • c.val.val g=0 := by
  have hc : (2:ℕ) • c.val=0 := c.property
  exact congrFun (congrArg Subtype.val hc) g

variable [DiscreteTopology A] [DiscreteTopology B] [ContinuousSMul Γ A] [ContinuousSMul Γ B]

/-- Transport a crossed homomorphism whose values have order dividing two. -/
def transportTwoCocycles (e : A ≃+ B) (he : EquivariantOnTwo (Γ:=Γ) e) :
    torsionTwo (cocycles Γ A) →+ torsionTwo (cocycles Γ B) where
  toFun c := by
    let z : cocycles Γ B := ⟨fun g => e (c.val.val g),
      (continuous_of_discreteTopology (f:=e)).comp c.val.property.1,fun g h => by
        change e (c.val.val (g*h))=e (c.val.val g)+g • e (c.val.val h)
        rw [c.val.property.2,map_add,he g _ (twice_cocycle_value c h)]⟩
    refine ⟨z,?_⟩
    change (2:ℕ) • z=0
    apply Subtype.ext
    funext g
    change (2:ℕ) • e (c.val.val g)=0
    rw [←map_nsmul,twice_cocycle_value,map_zero]
  map_zero' := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact e.map_zero
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact e.map_add _ _

private def transportTwoClasses (e : A ≃+ B) (he : EquivariantOnTwo (Γ:=Γ) e) :
    HOneTwo (coboundary Γ A) →+ HOneTwo (coboundary Γ B) :=
  QuotientAddGroup.map _ _ (transportTwoCocycles e he) (by
    rintro z ⟨a,rfl⟩
    let b : torsionTwo B := ⟨e a.val,by change (2:ℕ) • e a.val=0;rw [←map_nsmul,show (2:ℕ) • a.val=0 from a.property,map_zero]⟩
    refine ⟨b,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change g • e a.val-e a.val=e (g • a.val-a.val)
    rw [map_sub,he g _ a.property])

/-- The induced additive equivalence on H¹ of the two-torsion. -/
def transportHOneTwo (e : A ≃+ B) (he : EquivariantOnTwo (Γ:=Γ) e) :
    HOneTwo (coboundary Γ A) ≃+ HOneTwo (coboundary Γ B) where
  toFun := transportTwoClasses e he
  invFun := transportTwoClasses e.symm he.symm
  left_inv x := by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact e.symm_apply_apply _
  right_inv x := by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact e.apply_symm_apply _
  map_add' := (transportTwoClasses e he).map_add

@[simp] theorem transportHOneTwo_mk (e : A ≃+ B) (he : EquivariantOnTwo (Γ:=Γ) e)
    (z : torsionTwo (cocycles Γ A)) :
    transportHOneTwo e he (QuotientAddGroup.mk' _ z)=QuotientAddGroup.mk' _ (transportTwoCocycles e he z) := rfl

/-- Two coefficient maps agreeing on the kernel of doubling give the
same map on its continuous first cohomology. -/
theorem transportHOneTwo_congr (e f : A ≃+ B) (he : EquivariantOnTwo (Γ:=Γ) e)
    (hf : EquivariantOnTwo (Γ:=Γ) f) (h : ∀ a : A, (2:ℕ) • a=0 → e a=f a) :
    transportHOneTwo e he=transportHOneTwo f hf := by
  ext x
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  apply Subtype.ext
  funext g
  exact h _ (twice_cocycle_value c g)

theorem transportHOneTwo_forget_zero_iff (e : A ≃+ B) (he : EquivariantOnTwo (Γ:=Γ) e)
    (all : ∀ g : Γ, ∀ a, e (g • a)=g • e a) (x : HOneTwo (coboundary Γ A)) :
    forget (coboundary Γ B) (transportHOneTwo e he x)=0 ↔ forget (coboundary Γ A) x=0 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rw [transportHOneTwo_mk,forget_mk,forget_mk]
  change (QuotientAddGroup.mk _ = 0) ↔ (QuotientAddGroup.mk _ = 0)
  rw [QuotientAddGroup.eq_zero_iff,QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨e.symm b,Subtype.ext (funext (fun g => e.injective ?_))⟩
    change e (g • e.symm b-e.symm b)=e (z.val.val g)
    rw [map_sub,all,e.apply_symm_apply]
    exact congrFun (congrArg Subtype.val hb) g
  · rintro ⟨a,ha⟩
    refine ⟨e a,Subtype.ext (funext (fun g => ?_))⟩
    change g • e a-e a=e (z.val.val g)
    rw [←all,←map_sub]
    exact congrArg e (congrFun (congrArg Subtype.val ha) g)

end
end Fpt.Kummer
