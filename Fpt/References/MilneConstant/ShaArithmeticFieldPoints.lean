import Fpt.References.MilneConstant.ShaArithmeticGenericPoint
import Fpt.References.MilneConstant.ShaKummerPointHom

/-! Points fixed by the geometric subgroup are the points over the geometric
function field. Their Kummer character factors through the quotient by the
constant points. -/
namespace Fpt.MilneConstant.ShaTate
open Fpt.CharThree Fpt.EllipticGalois FunctionField WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

section Field
variable {κ F B : Type} [Field κ] [Field F] [Field B] [DecidableEq F] [DecidableEq B]
    [Algebra κ F] [Algebra F B] [Algebra κ B] [IsScalarTower κ F B]
    (W : WeierstrassCurve κ)

def fieldPointExtension : (W⁄F).toAffine.Point →+ (W⁄B).toAffine.Point :=
  Point.map (IsScalarTower.toAlgHom κ F B)

theorem fieldPointExtension_injective : Function.Injective (fieldPointExtension (F:=F) (B:=B) W) :=
  Point.map_injective (IsScalarTower.toAlgHom κ F B)

theorem fieldPointExtension_generic [W.IsElliptic] (j : W.toAffine.FunctionField →ₐ[κ] F) :
    fieldPointExtension (B:=B) W (Point.map j (genericPoint W.toAffine)) = genericMapValue W j := by
  rw [Affine.genericPoint_eq_some]
  rfl

theorem fieldPoint_map_fixed (p : (W⁄F).toAffine.Point) (σ : Gal(B/F)) :
    pointsOverConstantsAction W σ (fieldPointExtension W p) = fieldPointExtension W p := by
  cases p with
  | zero => rfl
  | some x y h =>
    change Point.some (σ (algebraMap F B x)) (σ (algebraMap F B y)) _ =
      Point.some (algebraMap F B x) (algebraMap F B y) _
    congr 1 <;> apply σ.commutes

theorem exists_fieldPoint_of_fixed [IsGalois F B] (p : (W⁄B).toAffine.Point)
    (fixed : ∀ σ : Gal(B/F), pointsOverConstantsAction W σ p = p) :
    ∃ a : (W⁄F).toAffine.Point, fieldPointExtension W a = p := by
  rcases p with (_ | ⟨x,y,hxy⟩)
  · exact ⟨0,rfl⟩
  have coord (σ : Gal(B/F)) : σ x = x ∧ σ y = y := Point.some.inj (fixed σ)
  obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun σ => (coord σ).1
  obtain ⟨v,hv⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr fun σ => (coord σ).2
  subst x
  subst y
  have hp : (W⁄F).toAffine.Nonsingular u v :=
    (W.toAffine.baseChange_nonsingular (IsScalarTower.toAlgHom κ F B).injective ..).mp hxy
  exact ⟨.some u v hp,rfl⟩
end Field

variable {k D κ F : Type} [Field k] [CharP k 3] [Field D] [CharP D 3]
    [Algebra k D] [Algebra k (SeparableClosure D)] [Field κ] [CharP κ 3] [Field F]
    [Algebra κ F] [Algebra κ (SeparableClosure F)] [IsScalarTower κ F (SeparableClosure F)]
local instance : (constantModel κ).IsElliptic := shortModel_elliptic one_ne_zero
local notation "W" => constantModel κ
local notation "Ω" => SeparableClosure F
local notation "Δ" => geometricConstantExtension k D (SeparableClosure D)
local notation "A" => GeometricPoints (constantModel D)

def arithmeticFieldPointHom (e : (Δ) ≃+* F) :
    ((W)⁄F).toAffine.Point →+ fixedGeometricPoints k (D:=D) := by
  let g := geometricPointsOverConstants (κ:=κ) e
  let j := fieldPointExtension (F:=F) (B:=Ω) W
  refine (g.symm.toAddMonoidHom.comp j).codRestrict _ (fun p h => ?_)
  obtain ⟨σ,hs⟩ := (show h.val ∈ (geometricCurveMap e.toRingHom).res.toMonoidHom.range from
    (geometricCurveMap_res_image e).symm ▸ h.property)
  change (geometricCurveMap e.toRingHom).res σ = h.val at hs
  apply g.injective
  change g (h.val • g.symm (j p)) = g (g.symm (j p))
  rw [← hs, geometricPointsOverConstants_galois]
  exact (congrArg (pointsOverConstantsAction W σ) (g.apply_symm_apply _)).trans
    ((fieldPoint_map_fixed W p σ).trans (g.apply_symm_apply _).symm)

theorem arithmeticFieldPointHom_bijective (e : (Δ) ≃+* F) :
    Function.Bijective (arithmeticFieldPointHom (κ:=κ) e) := by
  let g := geometricPointsOverConstants (κ:=κ) e
  constructor
  · intro p q eq
    exact fieldPointExtension_injective (F:=F) (B:=Ω) W
      (g.symm.injective (congrArg Subtype.val eq))
  · intro p
    have fixed (σ : Galois F) : pointsOverConstantsAction W σ (g p.val) = g p.val := by
      rw [← geometricPointsOverConstants_galois]
      exact congrArg g (p.property ⟨_,geometricCurveMap_res_mem e.toRingHom σ⟩)
    obtain ⟨a,ha⟩ := exists_fieldPoint_of_fixed W (g p.val) fixed
    exact ⟨a,Subtype.ext ((congrArg g.symm ha).trans (g.symm_apply_apply _))⟩

def arithmeticFieldPointsEquiv (e : (Δ) ≃+* F) :
    ((W)⁄F).toAffine.Point ≃+ fixedGeometricPoints k (D:=D) :=
  AddEquiv.ofBijective _ (arithmeticFieldPointHom_bijective e)

theorem arithmeticFieldPointHom_generic (e : (Δ) ≃+* F) (j : (W).toAffine.FunctionField →ₐ[κ] F) :
    arithmeticFieldPointHom e (Point.map j (genericPoint (W).toAffine)) = arithmeticGenericPoint e j :=
  Subtype.ext (congrArg (geometricPointsOverConstants (κ:=κ) e).symm (fieldPointExtension_generic W j))

def fieldPointCharacter (e : (Δ) ≃+* F) :
    ((W)⁄F).toAffine.Point →+ ((Δ).fixingSubgroup → AddCommGroup.tateModule 2 A) :=
  (geometricPointCharacterHom k).comp (arithmeticFieldPointHom e)

theorem fieldPointCharacter_constant [IsAlgClosed κ] (e : (Δ) ≃+* F) (p : (W).toAffine.Point) :
    fieldPointCharacter e (extendConstantPoint W F p) = 0 := by
  apply geometricPointCharacterHom_zero_of_divisible k
    ((arithmeticFieldPointHom e).comp (extendConstantPoint W F)) p
  intro n
  induction n with
  | zero => exact ⟨p, by simp⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    have halves : Function.Surjective (nsmulAddMonoidHom (α:=(W).toAffine.Point) 2) :=
      double_surjective (1:κ) 0 one_ne_zero
    obtain ⟨b,hb⟩ := halves a
    have hb' : (2:ℤ) • b = a := hb
    exact ⟨b,by rw [pow_succ, mul_smul, hb', ha]⟩

def fieldPointCharacterModConstants [IsAlgClosed κ] (e : (Δ) ≃+* F) :
    (((W)⁄F).toAffine.Point ⧸ (extendConstantPoint W F).range) →+
      ((Δ).fixingSubgroup → AddCommGroup.tateModule 2 A) :=
  QuotientAddGroup.lift _ (fieldPointCharacter e) (by
    rintro _ ⟨p,rfl⟩
    exact fieldPointCharacter_constant e p)

end
end Fpt.MilneConstant.ShaTate
