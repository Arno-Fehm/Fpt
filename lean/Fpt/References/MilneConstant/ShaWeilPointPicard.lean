import Fpt.References.MilneConstant.ShaWeilPointPlaces
import Fpt.References.MilneConstant.ShaKummerDividedPic
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-! The divisor class group of the function field of a geometric curve is
the scheme Picard group. The equivalence sends a place to the line bundle
of its corresponding closed point. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open Fpt.MilneConstant.ShaExt
noncomputable section
universe u
variable {k L : Type u} [Field k] [Field L] [Algebra k L] (M : AlgebraicCurve.CurveModel k L)

abbrev modelDivisorEquiv : TauCeti.Divisor k L ≃+ M.C.Divisor :=
  Finsupp.domCongr (modelPlaceEquiv M).symm

theorem modelDivisorEquiv_ofPoint (v : TauCeti.Place k L) :
    modelDivisorEquiv M (TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint v) =
      Finsupp.single ((modelPlaceEquiv M).symm v) 1 :=
  Finsupp.equivMapDomain_single _ _ _

local instance modelClassNoetherian : IsNoetherian M.C := isNoetherian_of_locallyOfFiniteType M.toBase

theorem modelDivisorEquiv_principal (hL : TauCeti.IsFunctionField k L) (a : Lˣ) :
    modelDivisorEquiv M (TauCeti.Divisor.principal hL a) =
      M.C.div (Additive.ofMul (Units.map M.ffEquiv.toRingHom.toMonoidHom a)) := by
  apply Finsupp.ext
  intro x
  change (TauCeti.Divisor.principal hL a).coeff (modelPlaceEquiv M x) = _
  rw [TauCeti.Divisor.coeff_principal, Scheme.div_apply]
  exact modelPlaceEquiv_ord M x a

theorem modelDivisorEquiv_principalRange (hL : TauCeti.IsFunctionField k L) :
    (TauCeti.Place.orderSystem hL).principalSubgroup.map (modelDivisorEquiv M).toAddMonoidHom =
      M.C.principalDivisors := by
  ext D
  constructor
  · rintro ⟨B,hB,rfl⟩
    obtain ⟨a,rfl⟩ := (TauCeti.Divisor.mem_principalSubgroup_iff hL).mp hB
    exact ⟨_,(modelDivisorEquiv_principal M hL a).symm⟩
  · rintro ⟨u,rfl⟩
    let a := Units.map M.ffEquiv.symm.toRingHom.toMonoidHom u.toMul
    refine ⟨_, (TauCeti.Divisor.mem_principalSubgroup_iff hL).mpr ⟨a,rfl⟩, ?_⟩
    refine (modelDivisorEquiv_principal M hL a).trans (congrArg M.C.div ?_)
    apply Additive.toMul.injective
    exact Units.ext (M.ffEquiv.apply_symm_apply _)

def modelDivisorClassEquiv (hL : TauCeti.IsFunctionField k L) :
    (TauCeti.Place.orderSystem hL).ClassGroup ≃+ M.C.DivisorClassGroup :=
  QuotientAddGroup.congr _ _ (modelDivisorEquiv M) (modelDivisorEquiv_principalRange M hL)

variable [IsAlgClosed k]
local instance modelClassOver : M.C.Over (Spec (.of k)) := ⟨M.toBase⟩
local instance modelClassSmooth : SmoothOfRelativeDimension 1 (M.C ↘ Spec (.of k)) := M.smooth
local instance modelClassProper : IsProper (M.C ↘ Spec (.of k)) := M.isProper
local instance modelClassCurve : IsCurve (M.C ↘ Spec (.of k)) where
  krullDim_le_one := by exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension M.toBase 1

/-- All divisor classes on the algebraic function field are precisely the
line bundles on its specified geometric model. -/
def modelClassPicard (hL : TauCeti.IsFunctionField k L) :
    (TauCeti.Place.orderSystem hL).ClassGroup ≃+ Additive M.C.Pic :=
  (modelDivisorClassEquiv M hL).trans (Scheme.exists_divisorClassGroup_addEquiv_pic (k:=k) (C:=M.C)).choose

theorem modelClassPicard_apply (hL : TauCeti.IsFunctionField k L) (D : TauCeti.Divisor k L) :
    modelClassPicard M hL ((TauCeti.Place.orderSystem hL).divisorClass D) =
      Divisor.toPic k M.C (modelDivisorEquiv M D) := by
  rw [TauCeti.AlgebraicGeometry.WeilDivisor.OrderSystem.divisorClass_eq_mk']
  exact (Scheme.exists_divisorClassGroup_addEquiv_pic (k:=k) (C:=M.C)).choose_spec _

/-- Dividing the actual transported function's principal divisor gives
the same Picard class as first dividing at its normalized places. -/
theorem modelKummerClass_picard (hL : TauCeti.IsFunctionField k L) (m : ℕ) (hm : (m:k) ≠ 0)
    (a : Lˣ) (D : TauCeti.Divisor k L) (hd : TauCeti.Divisor.principal hL a = m • D) :
    ∃ f : DivisorClasses.divisibleDivisor M.C.div m,
      f.1 = Additive.ofMul (Units.map M.ffEquiv.toRingHom.toMonoidHom a) ∧
      ((geometricUnramifiedPowersEquivPic M.C m hm) (QuotientAddGroup.mk' _ f)).1 =
        modelClassPicard M hL ((TauCeti.Place.orderSystem hL).divisorClass D) := by
  let b := Additive.ofMul (Units.map M.ffEquiv.toRingHom.toMonoidHom a)
  have div : m • modelDivisorEquiv M D = M.C.div b := by
    rw [← map_nsmul, ← hd, modelDivisorEquiv_principal]
  let f : DivisorClasses.divisibleDivisor M.C.div m :=
    ⟨b, (DivisorClasses.mem_divisibleDivisor _ _ _).mpr ⟨_,div⟩⟩
  exact ⟨f,rfl,(geometricKummerPic_divisor M.C m hm f _ div).trans (modelClassPicard_apply M hL D).symm⟩

end
end Fpt.MilneConstant.ShaTate
