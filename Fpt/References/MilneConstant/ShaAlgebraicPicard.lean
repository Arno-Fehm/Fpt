import Fpt.References.MilneConstant.ShaWeilOrderPullback
import Fpt.References.MilneConstant.ShaWeilCoordinates
import Fpt.References.MilneConstant.ShaKummerCharacterDetection

/-! Functions for the actual division of the generic point of a curve
map to an elliptic curve, and detection of its character by Picard classes. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open WeierstrassCurve WeierstrassCurve.Affine TauCeti TauCeti.Isogeny
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

/-- The multiple is the given generic point, and the Galois differences
of its division point are the specified constant torsion points. -/
def IsGenericDivision {k K B : Type*} [Field k] [Field K] [Field B]
    [Algebra k K] [Algebra K B] [Algebra k B] [IsScalarTower k K B]
    (E : WeierstrassCurve k) [E.IsElliptic] (n : ℤ)
    (j : E.toAffine.FunctionField →ₐ[k] K) (p : (E⁄B).toAffine.Point)
    (δ : Gal(B/K) → Submodule.torsionBy ℤ E.toAffine.Point n) : Prop :=
  n • p = Point.map ((IsScalarTower.toAlgHom k K B).comp j) (genericPoint E.toAffine) ∧
    ∀ σ : Gal(B/K), Point.map (σ.restrictScalars k).toAlgHom p - p =
      Point.baseChange (W' := E.toAffine) k B (Point.equivBaseChangeSelf _ (δ σ).val)

variable {κ : Type} [Field κ] [IsAlgClosed κ] (C : Scheme.{0}) [C.Over (Spec (.of κ))]
    [IsIntegral C] [IsNoetherian C] [IsCurve (C ↘ Spec (.of κ))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of κ))] [IsProper (C ↘ Spec (.of κ))]
    (W : WeierstrassCurve κ) [W.IsElliptic]
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F
local notation "L" => W.toAffine.FunctionField
local notation "V" => Submodule.torsionBy ℤ W.toAffine.Point
variable [Algebra κ C.functionField] [Algebra κ (SeparableClosure C.functionField)]
  [IsScalarTower κ C.functionField (SeparableClosure C.functionField)]
variable (N : ℕ) [NeZero N] (hN : (N:κ) ≠ 0) {ζ : κˣ} (hζ : IsPrimitiveRoot ζ N)

theorem exists_algebraic_Kummer_coordinates
    (constants : algebraMap κ F = (C ↘ Spec (.of κ)).functionFieldConstants)
    (j : (L) →ₐ[κ] F) (integral : letI := j.toAlgebra; Algebra.IsIntegral (L) F) :
    ∃ (P : (W⁄Ω).toAffine.Point) (δ : Gal(Ω/F) → V (N:ℤ)),
      IsGenericDivision W (N:ℤ) j P δ ∧
      ∀ T : V (N:ℤ), ∃ (v : (L)ˣ)
        (f : KummerFunction C.div (algebraMap κ Ω (ζ:κ)) (fun σ => weilCoordinate W hN hζ T (δ σ))),
        Divisor.principal W.toAffine.isFunctionField v =
          (N:ℤ) • (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (W.toAffine.pointEquivDegreeOnePlace T.val).val -
            TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (Place.infinity W.toAffine)) ∧
        f.function.val.toMul = Units.map j.toMonoidHom v := by
  obtain ⟨P, δ, mult, act, functions⟩ := exists_generic_weil_division («Ω» := Ω) W N hN j
  refine ⟨P, δ, ⟨mult, act⟩, fun T => ?_⟩
  obtain ⟨v,u,divv,power,character⟩ := functions T
  let : Algebra (L) F := j.toAlgebra
  have : IsScalarTower κ (L) F := IsScalarTower.of_algebraMap_eq fun t => (j.commutes t).symm
  let f : KummerFunction C.div (algebraMap κ Ω (ζ:κ)) (fun σ => weilCoordinate W hN hζ T (δ σ)) := {
    function := ⟨Additive.ofMul (Units.map j.toMonoidHom v),
      divisible_pullback_of_principal_multiple C constants W.toAffine.isFunctionField N v _ divv⟩
    root := u
    power := Units.ext (by change (u:Ω)^N = algebraMap F Ω (j (v:L)); exact power)
    action := fun σ => by rw [character, ← weilCoordinate_spec W hN hζ, map_pow] }
  exact ⟨v,f,divv,rfl⟩

theorem weil_picard_detects_division_character [NeZero (N:κ)] (χ ψ : Gal(Ω/F) → V (N:ℤ))
    (f : ∀ T, KummerFunction C.div (algebraMap F Ω (algebraMap κ F (ζ:κ)))
      (fun σ => weilCoordinate W hN hζ T (χ σ)))
    (g : ∀ T, KummerFunction C.div (algebraMap F Ω (algebraMap κ F (ζ:κ)))
      (fun σ => weilCoordinate W hN hζ T (ψ σ))) :
    (∀ T, ShaExt.geometricUnramifiedPowersEquivPic (K:=κ) C N hN (QuotientAddGroup.mk' _ (f T).function) =
      ShaExt.geometricUnramifiedPowersEquivPic (K:=κ) C N hN (QuotientAddGroup.mk' _ (g T).function)) ↔ χ = ψ := by
  have prim := (IsPrimitiveRoot.coe_units_iff.mpr hζ).map_of_injective (algebraMap κ F).injective
  constructor
  · intro equal
    funext σ
    apply weilCoordinate_detect W hN hζ
    intro T
    exact congrFun (((f T).class_eq_iff prim (g T)).mp
      ((ShaExt.geometricUnramifiedPowersEquivPic (K:=κ) C N hN).injective (equal T))) σ
  · rintro rfl T
    exact congrArg _ ((f T).class_eq (g T))

end
end Fpt.MilneConstant.ShaTate
