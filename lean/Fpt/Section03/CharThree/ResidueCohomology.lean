import Fpt.Section03.General.FrobeniusCohomology
import Fpt.Section03.CharThree.LocalTorsionAction

/-! At a finite residue field, continuous two-torsion cohomology is measured
by the rational two-torsion on the reduced elliptic curve. The number of
nonidentity points is the number of rational roots of the cubic resolvent. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois Fpt.ResidueGalois Fpt.JointImage.ThreePointAction
open Polynomial
attribute [local instance] Classical.decEq

variable (k : Type) [Field k] [Fintype k] [CharP k 3]

private def rationalTorsionEquivFrobFixed (W : WeierstrassCurve k)
    [Finite (torsionTwo (Points W (SeparableClosure k)))] :
    torsionTwo (Points W k) ≃ (difference (V:=torsionTwo (Points W (SeparableClosure k)))
      (ResidueGalois.frob k (SeparableClosure k))).ker := by
  let S := SeparableClosure k
  let G := GaloisGroup k
  let A := Points W S
  let V := torsionTwo A
  let F := ResidueGalois.frob k S
  let e := rationalEquivFixed W S
  let f : Points W k →+ A := (coboundary G A).ker.subtype.comp e.toAddMonoidHom
  have fi : Function.Injective f := Subtype.val_injective.comp e.injective
  have fix (x : Points W k) : ∀ σ : G, σ • f x=f x := (fixed_iff G A _).mp (e x).property
  let φ (x : torsionTwo (Points W k)) : (difference (V:=V) F).ker :=
    ⟨⟨f x.val,by change 2 • f x.val=0; rw [←map_nsmul,show 2 • x.val=0 from x.property,map_zero]⟩,
      sub_eq_zero.mpr (Subtype.ext (fix x.val F))⟩
  apply Equiv.ofBijective φ
  constructor
  · intro x y h
    exact Subtype.ext (fi (congrArg (fun z : (difference (V:=V) F).ker => z.val.val) h))
  · intro v
    have fv : F • v.val=v.val := sub_eq_zero.mp (show F • v.val-v.val=0 from v.property)
    have hfix := fixed_of_frob k V v.val fv
    obtain ⟨x,hx⟩ := e.surjective ⟨v.val.val,(fixed_iff G A _).mpr
      (fun σ => congrArg Subtype.val (hfix σ))⟩
    have he : f x=v.val.val := congrArg Subtype.val hx
    have ht : 2 • x=0 := fi (by rw [map_nsmul,map_zero,he]; exact v.val.property)
    exact ⟨⟨x,ht⟩,Subtype.ext (Subtype.ext he)⟩

omit [Fintype k] in
/-- Rational two-torsion, including the origin, is counted by the ground-field
roots of the resolvent of the unscaled short model. -/
theorem card_rational_torsion {a t : k} (ha : a≠0) (ht : t≠0) :
    Nat.card (GeometricTwoTorsion a t k) = Nat.card ((cubicResolvent a).rootSet k)+1 := by
  let V := GeometricTwoTorsion a t k
  let e := Equiv.ofBijective (geometricRootPoint (L:=k) ha ht) (geometricRootPoint_bijective ha ht)
  let : Finite {v : V // v≠0} := Finite.of_equiv _ e
  rw [←Nat.card_congr (Equiv.optionSubtypeNe (0:V)),Finite.card_option,Nat.card_congr e.symm]

/-- The actual H¹ used in the Kummer map of a finite residue field has the
same order as the two-torsion of its rational point group. -/
theorem card_residue_hOneTwo {a t : k} (ha : a≠0) (ht : t≠0) :
    Nat.card (HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a)))) =
      Nat.card (GeometricTwoTorsion a t k) := by
  let S := SeparableClosure k
  let W := shortModel (t^2*a) (t^3*a)
  let V := GeometricTwoTorsion a t S
  let e := torsionLabels ha ht
  let : Finite {v : V // v≠0} := Finite.of_equiv (Fin 3) e.symm
  let : Finite V := Finite.of_equiv _ (Equiv.optionSubtypeNe (0:V))
  have h := Nat.card_congr (hOneTwoEquivContinuous (GaloisGroup k) (Points W S)).toEquiv
  exact h.trans ((card_hOne k V).trans (Nat.card_congr (rationalTorsionEquivFrobFixed k W).symm))

theorem card_residue_hOneTwo_roots {a t : k} (ha : a≠0) (ht : t≠0) :
    Nat.card (HOneTwo (geometricCoboundary (shortModel (t^2*a) (t^3*a)))) =
      Nat.card ((cubicResolvent a).rootSet k)+1 :=
  (card_residue_hOneTwo k ha ht).trans (card_rational_torsion k ha ht)

end
end Fpt.CharThree
