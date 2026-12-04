import Fpt.References.MilneGoodReduction.LocalIndex

/-! The index of doubling in a group with a finite-index subgroup
on which doubling is bijective. -/
namespace Fpt.MilneTate
noncomputable section
open Fpt.Kummer Fpt.MilneGoodReduction

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The two-torsion of the finite quotient lifts uniquely across a
uniquely two-divisible kernel. -/
def torsionTwoEquivOfSurjection (f : A →+ B) (hf : Function.Surjective f)
    (bij : Function.Bijective (nsmulAddMonoidHom (α := f.ker) 2)) :
    torsionTwo A ≃+ torsionTwo B := by
  let g : torsionTwo A →+ torsionTwo B :=
    (f.comp (torsionTwo A).subtype).codRestrict _ (fun x => by
      change 2 • f x.val = 0
      rw [← map_nsmul, show 2 • x.val = 0 from x.property, map_zero])
  apply AddEquiv.ofBijective g
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x h
    have hfx : f x.val = 0 := congrArg Subtype.val h
    let k : f.ker := ⟨x.val,hfx⟩
    have hk : (nsmulAddMonoidHom 2) k = (nsmulAddMonoidHom 2) 0 :=
      Subtype.ext (by change 2 • x.val = 2 • (0:A); rw [nsmul_zero]; exact x.property)
    exact Subtype.ext (congrArg (fun y : f.ker => y.val) (bij.injective hk))
  · intro y
    obtain ⟨x,hx⟩ := hf y.val
    have hk : 2 • x ∈ f.ker := by
      change f (2 • x) = 0
      rw [map_nsmul,hx]; exact y.property
    obtain ⟨z,hz⟩ := bij.surjective ⟨2 • x,hk⟩
    have hd : 2 • z.val = 2 • x := congrArg Subtype.val hz
    refine ⟨⟨x - z.val,by change 2 • (x-z.val) = 0; rw [nsmul_sub,hd,sub_self]⟩,?_⟩
    apply Subtype.ext
    change f (x-z.val) = y.val
    rw [map_sub,show f z.val = 0 from z.property,sub_zero,hx]

/-- A finite quotient with uniquely two-divisible kernel computes
both the index of doubling and the rational two-torsion. -/
theorem card_modTwo_of_finite_quotient (f : A →+ B) (hf : Function.Surjective f) [Finite B]
    (bij : Function.Bijective (nsmulAddMonoidHom (α := f.ker) 2)) :
    Nat.card (modTwo A) = Nat.card (torsionTwo A) := by
  let e := modTwoEquivOfSurjection f hf (fun x hx => by
    obtain ⟨y,hy⟩ := bij.surjective ⟨x,hx⟩
    exact ⟨y.val,y.property,congrArg Subtype.val hy⟩)
  exact (Nat.card_congr e.toEquiv).trans ((Fpt.Selmer.card_modTwo B).trans
    (Nat.card_congr (torsionTwoEquivOfSurjection f hf bij).toEquiv).symm)

/-- The finite-index formulation used for Galois descent. -/
def HasFiniteTwoIndex (A : Type*) [AddCommGroup A] : Prop :=
  ∃ U : AddSubgroup A, Finite (A ⧸ U) ∧ Function.Bijective (nsmulAddMonoidHom (α:=U) 2)

theorem HasFiniteTwoIndex.card (h : HasFiniteTwoIndex A) :
    Nat.card (modTwo A) = Nat.card (torsionTwo A) := by
  obtain ⟨U,fin,bij⟩ := h
  apply card_modTwo_of_finite_quotient (QuotientAddGroup.mk' U) (QuotientAddGroup.mk'_surjective U)
  exact congrArg (fun T : AddSubgroup A =>
    Function.Bijective (nsmulAddMonoidHom (α:=T) 2)) (QuotientAddGroup.ker_mk' U) |>.mpr bij

theorem HasFiniteTwoIndex.congr (e : A ≃+ B) (h : HasFiniteTwoIndex A) : HasFiniteTwoIndex B := by
  obtain ⟨U,fin,bij⟩ := h
  let V := U.map e.toAddMonoidHom
  let d := e.addSubgroupMap U
  refine ⟨V, Finite.of_equiv _ (QuotientAddGroup.congr U V e rfl).toEquiv, ?_⟩
  constructor
  · intro x y he
    apply d.symm.injective
    apply bij.injective
    exact (map_nsmul d.symm 2 x).symm.trans ((congrArg d.symm he).trans (map_nsmul d.symm 2 y))
  · intro x
    obtain ⟨y,hy⟩ := bij.surjective (d.symm x)
    exact ⟨d y,(map_nsmul d 2 y).symm.trans ((congrArg d hy).trans (d.apply_symm_apply x))⟩

end
end Fpt.MilneTate
