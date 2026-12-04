import Fpt.References.MilneTate.CupSplitKummerPoints
import Fpt.Section03.General.EllipticLocalisation
import Fpt.References.MilneLocalEuler.EllipticFixed

/-! Representatives of nonzero Kummer classes on the split cubic.
The half has nonzero ordinate, and its double is an affine rational
point, including a rational branch point. -/

namespace Fpt.MilneTate.SplitKummer
open WeierstrassCurve WeierstrassCurve.Affine Fpt.Kummer Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {K : Type} [Field K] [CharP K 3]
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(Ks/K)
local notation "i" => algebraMap K Ks

structure HalfRepresentative (E : WeierstrassCurve K) (c : HOneTwo (geometricCoboundary E)) where
  x : Ks
  y : Ks
  halfPoint : (E.map i).toAffine.Nonsingular x y
  nonzeroY : y ≠ 0
  cocycle : torsionTwo (cocycles G (Points E Ks))
  coboundary : cocycle.val=geometricCoboundary E (Point.some x y halfPoint)
  class_eq : QuotientAddGroup.mk' _ cocycle = c
  X : K
  Y : K
  doublePoint : (E.map i).toAffine.Nonsingular (i X) (i Y)
  double_eq : 2 • Point.some x y halfPoint = Point.some (i X) (i Y) doublePoint

theorem HalfRepresentative.double_x {E : WeierstrassCurve K} {c : HOneTwo (geometricCoboundary E)}
    (p : HalfRepresentative E c) :
    xValue (E.map i) (2 • .some p.x p.y p.halfPoint) = i p.X :=
  congrArg (xValue (E.map i)) p.double_eq

theorem HalfRepresentative.equation {E : WeierstrassCurve K} {c : HOneTwo (geometricCoboundary E)}
    {r s t : K} (p : HalfRepresentative E c) (hw : E=model r s t) :
    p.Y^2 = (p.X-r)*(p.X-s)*(p.X-t) := by
  have h := p.doublePoint.1
  have w : E.map i = model (i r) (i s) (i t) :=
    (congrArg (fun W : WeierstrassCurve K => W.map i) hw).trans (model_map i r s t)
  rw [w] at h
  apply (algebraMap K Ks).injective
  simpa only [map_pow,map_sub,map_mul] using SplitKummer.equation.mp h

private theorem double_zero_of_ordinate_zero {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    {r s t x : F} (hw : W=model r s t) (h : W.toAffine.Nonsingular x 0) : 2 • Point.some x 0 h = 0 := by
  rw [two_nsmul]
  apply Point.add_of_Y_eq rfl
  subst W
  change (0:F) = -0 - 0*x - 0
  simp

theorem exists_halfRepresentative {E : WeierstrassCurve K} {r s t : K} (hw : E=model r s t)
    {c : HOneTwo (geometricCoboundary E)} (hc : forget (geometricCoboundary E) c = 0)
    (hn : c ≠ 0) : Nonempty (HalfRepresentative E c) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaryTwo (geometricCoboundary E)).range c
  rw [forget_mk] at hc
  obtain ⟨Q,hQ⟩ := (QuotientAddGroup.eq_zero_iff z.val).mp hc
  have nd : 2 • Q ≠ 0 := by
    intro he
    exact hn ((QuotientAddGroup.eq_zero_iff z).mpr ⟨⟨Q,he⟩,Subtype.ext hQ⟩)
  have fixed : 2 • Q ∈ (geometricCoboundary E).ker := by
    change geometricCoboundary E (2 • Q) = 0
    rw [map_nsmul,hQ]
    exact z.property
  obtain ⟨P,hP⟩ := (rationalEquivFixed E Ks).surjective ⟨2 • Q,fixed⟩
  have point_eq := (congrArg Subtype.val hP).symm
  cases Q with
  | zero => exact (nd (smul_zero _)).elim
  | some x y h =>
    have hy : y≠0 := by
      rintro rfl
      exact nd (double_zero_of_ordinate_zero (E.map i)
        ((congrArg (fun W : WeierstrassCurve K => W.map i) hw).trans (model_map i r s t)) h)
    cases P with
    | zero => exact (nd point_eq).elim
    | some X Y onE =>
      have hR : (E.map i).toAffine.Nonsingular (i X) (i Y) :=
        (E.toAffine.baseChange_nonsingular (Algebra.ofId K Ks).injective ..).mpr onE
      exact ⟨⟨x,y,h,hy,z,hQ.symm,rfl,X,Y,hR,point_eq⟩⟩

end
end Fpt.MilneTate.SplitKummer
