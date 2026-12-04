import Fpt.Section03.CharThree.AbsoluteSigns
import Fpt.Section03.General.TorsionCohomology
import Mathlib.Logic.Equiv.Option

/-! Every geometric two-torsion point is already defined over the cubic
resolvent splitting field. The additive identification intertwines the
absolute Galois action with restriction to that field. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.EllipticGalois Fpt.Kummer WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq
variable {F : Type} [Field F] [CharP F 3]

theorem card_geometricTwoTorsion {a t : F} (ha : a≠0) (ht : t≠0)
    (L : Type) [Field L] [Algebra F L] [CharP L 3] [DecidableEq L]
    (hs : ((cubicResolvent a).map (algebraMap F L)).Splits) :
    Nat.card (GeometricTwoTorsion a t L)=4 := by
  let V := GeometricTwoTorsion a t L
  let r := Equiv.ofBijective (geometricRootPoint (L:=L) ha ht) (geometricRootPoint_bijective ha ht)
  have card : Nat.card {q : V // q≠0}=3 := (Nat.card_congr r).symm.trans
    ((Nat.card_eq_fintype_card.trans (card_rootSet_eq_natDegree (cubicResolvent_separable ha) hs)).trans (cubicResolvent_degree a))
  have hn : Nat.card {q : V // q≠0}≠0 := by omega
  let := Nat.finite_of_card_ne_zero hn
  rw [←Nat.card_congr (Equiv.optionSubtypeNe (0:V)),Finite.card_option,card]

private def extendTwo {E S : Type} [Field E] [Field S] [Algebra F E] [Algebra F S]
    [DecidableEq E] [DecidableEq S] (W : WeierstrassCurve F) (j : E →ₐ[F] S) :
    torsionTwo (Points W E) →+ torsionTwo (Points W S) := by
  let f : Points W E →+ Points W S := Point.map (W':=W.toAffine) j
  exact (f.comp (torsionTwo (Points W E)).subtype).codRestrict _ (fun q => by
    change 2 • f q.val = 0
    rw [←map_nsmul,show 2 • q.val=0 from q.property,map_zero])

omit [CharP F 3] in
private theorem extendTwo_injective {E S : Type} [Field E] [Field S] [Algebra F E] [Algebra F S]
    [DecidableEq E] [DecidableEq S] (W : WeierstrassCurve F) (j : E →ₐ[F] S) :
    Function.Injective (extendTwo W j) := fun _ _ h => Subtype.ext (Point.map_injective j (congrArg Subtype.val h))

/-- Coordinate extension on the native two-torsion groups over the splitting
field of the cubic and over the separable closure. -/
def cubicTorsionEquiv {a t : F} (ha : a≠0) (ht : t≠0) :
    GeometricTwoTorsion a t (cubicResolvent a).SplittingField ≃+
      GeometricTwoTorsion a t (SeparableClosure F) := by
  let f := cubicResolvent a
  let E := f.SplittingField
  let S := SeparableClosure F
  let : CharP E 3 := charP_of_injective_algebraMap (algebraMap F E).injective 3
  let : Fact ((f.map (algebraMap F S)).Splits) := ⟨IsSepClosed.splits_codomain f (cubicResolvent_separable ha)⟩
  let j := IsScalarTower.toAlgHom F E S
  let W := shortModel (t^2*a) (t^3*a)
  have hE := card_geometricTwoTorsion ha ht E (SplittingField.splits f)
  have hS := card_geometricTwoTorsion ha ht S (Fact.out (p:=((f.map (algebraMap F S)).Splits)))
  let : Finite (GeometricTwoTorsion a t E) := Nat.finite_of_card_ne_zero (hE ▸ (by decide : (4:ℕ)≠0))
  let : Finite (GeometricTwoTorsion a t S) := Nat.finite_of_card_ne_zero (hS ▸ (by decide : (4:ℕ)≠0))
  refine AddEquiv.ofBijective (extendTwo W j) ((Nat.bijective_iff_injective_and_card _).mpr ?_)
  exact ⟨extendTwo_injective W j,hE.trans hS.symm⟩

theorem cubicTorsionEquiv_equivariant {a t : F} (ha : a≠0) (ht : t≠0)
    (g : Gal(SeparableClosure F/F)) (q : GeometricTwoTorsion a t (cubicResolvent a).SplittingField) :
    cubicTorsionEquiv ha ht ((cubicRestriction a ha g) • q) = g • cubicTorsionEquiv ha ht q := by
  let f := cubicResolvent a
  let E := f.SplittingField
  let S := SeparableClosure F
  let : Fact ((f.map (algebraMap F S)).Splits) := ⟨IsSepClosed.splits_codomain f (cubicResolvent_separable ha)⟩
  let j := IsScalarTower.toAlgHom F E S
  have hc (x : E) : j ((cubicRestriction a ha g) x)=g (j x) := g.restrictNormal_commutes E x
  apply Subtype.ext
  change Point.map j (Point.map (cubicRestriction a ha g).toAlgHom q.val)=
    Point.map g.toAlgHom (Point.map j q.val)
  cases q.val with
  | zero => rfl
  | some x y h =>
    simp only [Point.map_some,Point.some.injEq]
    exact ⟨hc x,hc y⟩

end
end Fpt.CharThree
