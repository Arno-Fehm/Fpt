import Fpt.Section03.General.EllipticGalois
import Fpt.Section03.General.TorsionCohomology
import Fpt.Section03.General.ThreePointAction

/-! Rational two-torsion is precisely the invariant part of the geometric
two-torsion. A Galois automorphism that detects invariants therefore computes
the same group as its own fixed subgroup. -/
namespace Fpt.EllipticGalois
noncomputable section
open Fpt.Kummer Fpt.JointImage.ThreePointAction
attribute [local instance] Classical.decEq

def rationalTorsionEquivOfGenerator {K S : Type*} [Field K] [Field S] [Algebra K S] [IsGalois K S]
    [DecidableEq K] [DecidableEq S]
    (W : WeierstrassCurve K) (g : S ≃ₐ[K] S)
    (gen : ∀ v : torsionTwo (Points W S), g • v=v → ∀ σ : S ≃ₐ[K] S, σ • v=v) :
    torsionTwo (Points W K) ≃ (difference (V:=torsionTwo (Points W S)) g).ker := by
  let G := S ≃ₐ[K] S
  let A := Points W S
  let V := torsionTwo A
  let e := rationalEquivFixed W S
  let f : Points W K →+ A := (coboundary G A).ker.subtype.comp e.toAddMonoidHom
  have fi : Function.Injective f := Subtype.val_injective.comp e.injective
  have fix (x : Points W K) : ∀ σ : G, σ • f x=f x := (fixed_iff G A _).mp (e x).property
  let φ (x : torsionTwo (Points W K)) : (difference (V:=V) g).ker :=
    ⟨⟨f x.val,by change 2 • f x.val=0; rw [←map_nsmul,show 2 • x.val=0 from x.property,map_zero]⟩,
      sub_eq_zero.mpr (Subtype.ext (fix x.val g))⟩
  apply Equiv.ofBijective φ
  constructor
  · intro x y h
    exact Subtype.ext (fi (congrArg (fun z : (difference (V:=V) g).ker => z.val.val) h))
  · intro v
    have fv : g • v.val=v.val := sub_eq_zero.mp (show g • v.val-v.val=0 from v.property)
    have hfix := gen v.val fv
    obtain ⟨x,hx⟩ := e.surjective ⟨v.val.val,(fixed_iff G A _).mpr
      (fun σ => congrArg Subtype.val (hfix σ))⟩
    have he : f x=v.val.val := congrArg Subtype.val hx
    have ht : 2 • x=0 := fi (by rw [map_nsmul,map_zero,he]; exact v.val.property)
    exact ⟨⟨x,ht⟩,Subtype.ext (Subtype.ext he)⟩

end
end Fpt.EllipticGalois
