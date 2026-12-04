import Fpt.Section03.CharThree.CubicTorsionDescent
import Fpt.Section03.CharThree.TwistLocalisation
import Fpt.Section03.General.PlaceRestriction
import Fpt.Section03.General.RationalTorsion

/-! Comparison of the two-torsion in the resolvent splitting field
with the genuine geometric two-torsion at a completion. The map is
the very coordinate map used in elliptic localization. -/
namespace Fpt.CharThree
noncomputable section
open Fpt.EllipticGalois Fpt.Kummer Fpt.CompletedPlace Fpt.JointImage.ThreePointAction
open WeierstrassCurve WeierstrassCurve.Affine
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {F L : Type} [Field F] [Field L]
local notation "S" => SeparableClosure F
local notation "T" => SeparableClosure L

/-- Map on geometric two-torsion induced by coordinate extension. -/
def fieldTwo (W : WeierstrassCurve F) (j : F →+* L) :
    torsionTwo (Points W S) →+ torsionTwo (Points (W.map j) T) := by
  let f := (fieldLocalisation W j).points
  exact (f.comp (torsionTwo (Points W S)).subtype).codRestrict _ (fun x => by
    change 2 • f x.val=0
    rw [←map_nsmul,show 2 • x.val=0 from x.property,map_zero])

private theorem equiv_comp_injective {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (e : B ≃+ C) (f : A →+ B) (hf : Function.Injective f) : Function.Injective (e.toAddMonoidHom.comp f) :=
  e.injective.comp hf

theorem fieldTwo_injective (W : WeierstrassCurve F) (j : F →+* L) : Function.Injective (fieldTwo W j) := by
  let := j.toAlgebra
  let : Algebra F T := ((algebraMap L T).comp j).toAlgebra
  let : IsScalarTower F L T := IsScalarTower.of_algebraMap_eq' rfl
  let e : S →ₐ[F] T := IsSepClosed.lift
  let := e.toAlgebra
  let : IsScalarTower F F T := IsScalarTower.of_algebraMap_eq' (by ext; rfl)
  have inj : Function.Injective (extendPoints W L S T) := by
    unfold extendPoints
    apply equiv_comp_injective
    exact Point.map_injective (W':=W.toAffine) (IsScalarTower.toAlgHom F S T)
  intro x y h
  exact Subtype.ext (inj (congrArg Subtype.val h))

theorem fieldTwo_equivariant (W : WeierstrassCurve F) (j : F →+* L) (g : Gal(T/L))
    (x : torsionTwo (Points W S)) :
    fieldTwo W j (fieldRestriction j g • x)=g • fieldTwo W j x := by
  let := j.toAlgebra
  let : Algebra F T := ((algebraMap L T).comp j).toAlgebra
  let : IsScalarTower F L T := IsScalarTower.of_algebraMap_eq' rfl
  let e : S →ₐ[F] T := IsSepClosed.lift
  let := e.toAlgebra
  exact Subtype.ext (extendPoints_smul W L S T g x.val)

variable [CharP F 3] [CharP L 3] {a t : F}
local notation "E" => shortModel (t^2*a) (t^3*a)
local notation "V" => GeometricTwoTorsion a t (Polynomial.SplittingField (cubicResolvent a))

theorem abs_two_card {K : Type} [Field K] [CharP K 3] {b s : K} (hb : b≠0) (hs : s≠0) :
    Nat.card (GeometricTwoTorsion b s (SeparableClosure K))=4 :=
  card_geometricTwoTorsion hb hs _ (IsSepClosed.splits_codomain _ (cubicResolvent_separable hb))

/-- The cubic splitting field already accounts for all four local
geometric two-torsion points. -/
def localCubicEquiv (j : F →+* L) (ha : a≠0) (ht : t≠0) :
    V ≃+ torsionTwo (Points (WeierstrassCurve.map E j) T) := by
  let m := fieldTwo E j
  have c₁ := abs_two_card ha ht
  have c₂ : Nat.card (torsionTwo (Points (WeierstrassCurve.map E j) T))=4 := by
    rw [shortTwist_map]
    exact abs_two_card ((_root_.map_ne_zero j).mpr ha) ((_root_.map_ne_zero j).mpr ht)
  let : Finite (GeometricTwoTorsion a t S) := Nat.finite_of_card_ne_zero (c₁ ▸ (by decide : (4:ℕ)≠0))
  let : Finite (torsionTwo (Points (WeierstrassCurve.map E j) T)) := Nat.finite_of_card_ne_zero (c₂ ▸ (by decide : (4:ℕ)≠0))
  exact (cubicTorsionEquiv ha ht).trans (AddEquiv.ofBijective m
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨fieldTwo_injective E j,c₁.trans c₂.symm⟩))

theorem localCubicEquiv_equivariant (j : F →+* L) (ha : a≠0) (ht : t≠0) (g : Gal(T/L)) (x : V) :
    localCubicEquiv j ha ht (cubicRestriction a ha (fieldRestriction j g) • x)=g • localCubicEquiv j ha ht x := by
  change fieldTwo E j (cubicTorsionEquiv ha ht (_ • x))=g • fieldTwo E j (cubicTorsionEquiv ha ht x)
  rw [cubicTorsionEquiv_equivariant,fieldTwo_equivariant]

end
end Fpt.CharThree
