import Fpt.References.MilneConstant.LocalCoordinates
import TauCeti.FieldTheory.Galois.Restriction

/-! Restriction of elliptic H¹ through a field embedding. Changing the
prolongation to the separable closures adds an explicit coboundary. -/
namespace Fpt.MilneConstant
open Fpt.EllipticGalois Fpt.Kummer WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {K L M : Type} [Field K] [Field L] [Field M]
abbrev Galois (K : Type) [Field K] := Gal(SeparableClosure K/K)
abbrev GeometricPoints {K : Type} [Field K] (W : WeierstrassCurve K) := Points W (SeparableClosure K)

/-- A prolongation of the field embedding, together with the induced maps
on automorphisms and geometric points. -/
structure LocalMap (W : WeierstrassCurve K) (V : WeierstrassCurve L) where
  lift : SeparableClosure K →+* SeparableClosure L
  res : Galois L →ₜ* Galois K
  intertwines : ∀ s x, lift (res s x) = s (lift x)
  points : GeometricPoints W →+ GeometricPoints V
  coordinates : OnCoordinates (W := geometricModel W) (V := geometricModel V) lift points

namespace LocalMap
variable {W : WeierstrassCurve K} {V : WeierstrassCurve L} {U : WeierstrassCurve M}
  (f : LocalMap W V)

theorem equivariant (s : Galois L) (P : GeometricPoints W) :
    f.points (f.res s • P) = s • f.points P := by
  exact DFunLike.congr_fun
    ((f.coordinates.comp (galoisPoints_spec W (f.res s))).congr
      ((galoisPoints_spec V s).comp f.coordinates) (f.intertwines s)) P

def cochains : CochainMap (geometricCoboundary W) (geometricCoboundary V) :=
  localisation f.res f.points continuous_of_discreteTopology f.equivariant

def comp (g : LocalMap V U) : LocalMap W U where
  lift := g.lift.comp f.lift
  res := f.res.comp g.res
  intertwines s x := (congrArg g.lift (f.intertwines (g.res s) x)).trans (g.intertwines s _)
  points := g.points.comp f.points
  coordinates := g.coordinates.comp f.coordinates

theorem comp_hOne (g : LocalMap V U) (x : HOne (geometricCoboundary W)) :
    (f.comp g).cochains.hOne x = g.cochains.hOne (f.cochains.hOne x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rfl

/-- Each prolongation acts identically on H¹ once the two field maps agree
on the base. The primitive for the difference at a cocycle `z` is the
image of `z(t)`, where `t` relates the two prolongations. -/
theorem hOne_eq (g : LocalMap W V)
    (same : ∀ x : K, f.lift (algebraMap K (SeparableClosure K) x) =
      g.lift (algebraMap K (SeparableClosure K) x)) :
    f.cochains.hOne = g.cochains.hOne := by
  letI : Algebra K (SeparableClosure L) := (f.lift.comp (algebraMap K (SeparableClosure K))).toAlgebra
  let j : SeparableClosure K →ₐ[K] SeparableClosure L := ⟨f.lift,fun _ => rfl⟩
  let i : SeparableClosure K →ₐ[K] SeparableClosure L := ⟨g.lift,fun x => (same x).symm⟩
  obtain ⟨t,ht⟩ := j.exists_comp_eq_of_normal i
  have hl (x : SeparableClosure K) : f.lift (t x) = g.lift x := DFunLike.congr_fun ht x
  have hp (P : GeometricPoints W) : f.points (t • P) = g.points P :=
    DFunLike.congr_fun ((f.coordinates.comp (galoisPoints_spec W t)).congr g.coordinates hl) P
  have comm (s : Galois L) : t * g.res s = f.res s * t := by
    apply AlgEquiv.ext
    intro x
    apply f.lift.injective
    exact (hl _).trans ((g.intertwines s x).trans
      ((congrArg (fun y => s y) (hl x)).symm.trans (f.intertwines s (t x)).symm))
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨-f.points (z.val t),?_⟩
  apply Subtype.ext
  funext s
  change s • -f.points (z.val t) - -f.points (z.val t) =
    f.points (z.val (f.res s)) - g.points (z.val (g.res s))
  have eq := congrArg (fun h => f.points (z.val h)) (comm s)
  simp only [z.property.2,map_add,hp,f.equivariant] at eq
  rw [smul_neg,neg_sub_neg]
  exact sub_eq_sub_iff_add_eq_add.mpr eq

end LocalMap
end
end Fpt.MilneConstant
