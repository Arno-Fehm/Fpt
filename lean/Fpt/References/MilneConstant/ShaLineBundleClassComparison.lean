import TauCeti.AlgebraicGeometry.LineBundle.Class
import WeilConjectures.AlgebraicGeometry.PicardFunctor

/-! Comparison of the two presentations of line-bundle classes used for
the elliptic equation and the relative Picard scheme. Both equivalences
preserve the underlying sheaf itself. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open TauCeti.AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}}

theorem lineBundleInvertible_iff (M : X.Modules) :
    TauCeti.SheafOfModules.IsInvertible M ↔ SheafOfModules.IsInvertible M := by
  constructor
  · intro h
    obtain ⟨q,hq⟩ := h.exists_isInvertible
    refine ⟨⟨q,{ toIsLocallyFreeData := hq.isLocallyFreeData, nonempty_unique := fun i => ?_ }⟩⟩
    letI := hq.basisNonempty i
    letI := hq.basisSubsingleton i
    exact ⟨uniqueOfSubsingleton (Classical.choice (hq.basisNonempty i))⟩
  · intro h
    obtain ⟨q,hq⟩ := h.exists_isInvertibleData
    refine ⟨⟨q,⟨hq.toIsLocallyFreeData,fun i => ?_,fun i => ?_⟩⟩⟩
    · letI := Classical.choice (hq.nonempty_unique i)
      infer_instance
    · letI := Classical.choice (hq.nonempty_unique i)
      infer_instance

private def picOfInvertibleSheaf (L : InvertibleSheaf X) : X.Pic :=
  letI : SheafOfModules.IsInvertible L.obj := (lineBundleInvertible_iff _).mp L.property
  Pic.mk L.obj

def lineBundleClassToPic : LineBundleClass X → X.Pic :=
  LineBundleClass.lift picOfInvertibleSheaf fun L K h =>
    Pic.ext (toSkeleton_eq_toSkeleton_iff.mpr h)

theorem lineBundleClassToPic_mk (L : InvertibleSheaf X) :
    (lineBundleClassToPic (LineBundleClass.mk L)).val = toSkeleton L.obj := by
  rw [lineBundleClassToPic, LineBundleClass.lift_mk]
  rfl

def lineBundleClassEquivPic : LineBundleClass X ≃ X.Pic := by
  refine Equiv.ofBijective lineBundleClassToPic ⟨?_,?_⟩
  · intro a b eq
    obtain ⟨L,rfl⟩ := LineBundleClass.mk_surjective a
    obtain ⟨K,rfl⟩ := LineBundleClass.mk_surjective b
    apply LineBundleClass.mk_eq_mk_iff.mpr
    apply toSkeleton_eq_toSkeleton_iff.mp
    exact (lineBundleClassToPic_mk L).symm.trans ((congrArg Pic.val eq).trans (lineBundleClassToPic_mk K))
  · intro P
    let L : InvertibleSheaf X := ⟨(fromSkeleton X.Modules).obj P.val,(lineBundleInvertible_iff _).mpr P.isInvertible⟩
    refine ⟨LineBundleClass.mk L,Pic.ext ((lineBundleClassToPic_mk L).trans ?_)⟩
    exact toSkeleton_fromSkeleton_obj P.val

end
end Fpt.MilneConstant.ShaTate
