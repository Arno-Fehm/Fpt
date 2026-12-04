import Fpt.Section03.CharThree.ResidueReduction
import Fpt.Section03.General.Kummer
import Fpt.Section03.General.AlternatingObstruction

/-! The local quotient of the group of rational points by doubling is
computed on the nonsingular special fibre at every place of good reduction. -/
namespace Fpt.Kummer
noncomputable section
open QuotientAddGroup

/-- A surjection with 2-divisible kernel induces an isomorphism modulo two. -/
def modTwoEquivOfSurjection {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (hf : Function.Surjective f)
    (hk : ∀ x ∈ f.ker, ∃ y ∈ f.ker, 2 • y=x) : modTwo M ≃+ modTwo N := by
  let fm := nsmulAddMonoidHom (α:=M) 2
  let fn := nsmulAddMonoidHom (α:=N) 2
  let q : modTwo M →+ modTwo N := QuotientAddGroup.map fm.range fn.range f (by
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,(map_nsmul f 2 x).symm⟩)
  apply AddEquiv.ofBijective q
  refine ⟨(AddMonoidHom.ker_eq_bot_iff q).mp (eq_bot_iff.mpr ?_),?_⟩
  · intro z hz
    obtain ⟨x,rfl⟩ := mk'_surjective fm.range z
    change mk' fn.range (f x)=0 at hz
    obtain ⟨n,hn⟩ := (eq_zero_iff (f x)).mp hz
    obtain ⟨y,rfl⟩ := hf n
    have he : x-2 • y ∈ f.ker := by
      change f (x-2 • y)=0
      rw [map_sub,map_nsmul,show 2 • f y=f x from hn,sub_self]
    obtain ⟨t,_,ht⟩ := hk _ he
    change mk' fm.range x=0
    apply (eq_zero_iff x).mpr
    exact ⟨t+y,by change 2 • (t+y)=x; rw [nsmul_add,ht,sub_add_cancel]⟩
  · intro z
    obtain ⟨n,rfl⟩ := mk'_surjective fn.range z
    obtain ⟨m,rfl⟩ := hf n
    exact ⟨mk' fm.range m,rfl⟩

end
end Fpt.Kummer

namespace Fpt.CharThree
noncomputable section
open Fpt.CompletedPlace Fpt.EllipticReduction WeierstrassCurve IsLocalRing
open Fpt.Kummer

variable {k : Type} [Field k] [CharP k 3] (P : Place k)
local notation "K" => FieldAt P
local notation "O" => integers (FieldAt P)

/-- Reduction identifies the local rational point quotient with the residue
point quotient for the characteristic-three short model. -/
def localQuotientEquiv [DecidableEq K] [DecidableEq (ResidueField O)]
    (a b : K) (ha : Valued.v a=1) (hb : Valued.v b≤1) [(shortModel a b).HasGoodReduction O] :
    modTwo (shortModel a b).toAffine.Point ≃+ modTwo ((shortModel a b).reduction O).toAffine.Point :=
  modTwoEquivOfSurjection (reductionHom O (shortModel a b)) (short_reduction_surjective P a b ha hb)
    (double_reduction_kernel P a b (fun he => by simp [he] at ha) ha.le)

/-- An elliptic curve over a finite residue field has finitely many points. -/
theorem finite_points_over_finite_field {F : Type*} [Field F] [Finite F] (W : WeierstrassCurve F) :
    Finite W.toAffine.Point := by
  let coords : W.toAffine.Point → Option (F×F)
    | .zero => none
    | .some x y _ => some (x,y)
  apply Finite.of_injective coords
  rintro (_|⟨x,y,h⟩) (_|⟨s,t,e⟩) he <;> simp_all [coords]

/-- The cardinality of the finite local Kummer quotient equals the number
of rational two-torsion points of the residue elliptic curve. -/
theorem card_localQuotient [Finite (ResidueField O)] [DecidableEq K] [DecidableEq (ResidueField O)]
    (a b : K) (ha : Valued.v a=1) (hb : Valued.v b≤1) [(shortModel a b).HasGoodReduction O] :
    Nat.card (modTwo (shortModel a b).toAffine.Point) =
      Nat.card (torsionTwo ((shortModel a b).reduction O).toAffine.Point) := by
  have := finite_points_over_finite_field ((shortModel a b).reduction O)
  exact (Nat.card_congr (localQuotientEquiv P a b ha hb).toEquiv).trans (Fpt.Selmer.card_modTwo _)

end
end Fpt.CharThree
