import Fpt.References.MilneConstant.LocalSquare
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Extension

/-! Identify the fixing subgroup and its geometric points with the
absolute Galois group and geometric points of the splitting field. -/
namespace Fpt.MilneConstant
open Fpt.EllipticGalois Fpt.Kummer WeierstrassCurve
noncomputable section
attribute [local instance] Classical.decEq
variable {K D : Type} [Field K] [Field D]
section Points
variable [DecidableEq K] [DecidableEq D]

private theorem onCoordinates_id (W : WeierstrassCurve K) :
    OnCoordinates (W:=W) (V:=W) (RingHom.id K) (AddMonoidHom.id W.toAffine.Point) :=
  fun _ _ _ => ⟨_,rfl⟩

theorem bijective_points_of_ringEquiv {W : WeierstrassCurve K} {V : WeierstrassCurve D}
    (e : K ≃+* D) (models : W.map e.toRingHom = V) {f : W.toAffine.Point →+ V.toAffine.Point}
    (coords : OnCoordinates e.toRingHom f) : Function.Bijective f := by
  have inv : V.map e.symm.toRingHom = W := by
    rw [← models,WeierstrassCurve.map_map]
    exact WeierstrassCurve.map_id W ▸ congrArg W.map (RingHom.ext fun x => e.symm_apply_apply x)
  let g := mapCoordinates e.symm.toRingHom inv
  have back := mapCoordinates_spec e.symm.toRingHom inv
  have left : g.comp f = AddMonoidHom.id _ :=
    (back.comp coords).congr (onCoordinates_id W) (fun x => e.symm_apply_apply x)
  have right : f.comp g = AddMonoidHom.id _ :=
    (coords.comp back).congr (onCoordinates_id V) (fun x => e.apply_symm_apply x)
  exact ⟨(show Function.LeftInverse g f from fun x => DFunLike.congr_fun left x).injective,
    (show Function.RightInverse g f from fun x => DFunLike.congr_fun right x).surjective⟩

end Points

variable (L : FiniteGaloisIntermediateField K (SeparableClosure K))

/-- Use the same separable closure for K and L through its canonical
identification over the chosen embedded splitting field. -/
def groundProlongation : SquareEmbedding L (RingHom.id L) where
  lift := (TauCeti.separableClosureRingEquiv K L L.val).symm.toRingHom
  agrees := fun x => (TauCeti.separableClosureRingEquiv K L L.val).injective
    (((TauCeti.separableClosureRingEquiv K L L.val).apply_symm_apply x).trans
      (TauCeti.separableClosureRingEquiv_algebraMap K L L.val x).symm)

theorem groundProlongation_points_bijective (W : WeierstrassCurve K) :
    Function.Bijective (squareMap (groundProlongation L) W).points := by
  let e := (TauCeti.separableClosureRingEquiv K L L.val).symm
  let i := groundProlongation L
  have model : (geometricModel W).map e.toRingHom = geometricModel ((W.map (algebraMap K L)).map (RingHom.id L)) := by
    simp only [geometricModel,WeierstrassCurve.map_id,WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext fun x => i.agrees (algebraMap K L x))
  have eq : (squareMap i W).lift = e.toRingHom := RingHom.ext (squareMap_lift i W)
  exact bijective_points_of_ringEquiv e model (f:=(squareMap i W).points) (eq ▸ (squareMap i W).coordinates)

def groundRestriction (W : WeierstrassCurve K) : Galois L →ₜ* L.fixingSubgroup :=
  { toMonoidHom := (squareMap (groundProlongation L) W).res.toMonoidHom.codRestrict _
      (squareMap_fixes (groundProlongation L) W)
    continuous_toFun := (squareMap (groundProlongation L) W).res.continuous.subtype_mk _ }

theorem groundRestriction_bijective (W : WeierstrassCurve K) : Function.Bijective (groundRestriction L W) := by
  let e := TauCeti.separableClosureRingEquiv K L L.val
  let t := TauCeti.absoluteGaloisGroupEquivFixingSubgroup K L L.val
  let h : L.val.fieldRange.fixingSubgroup = L.fixingSubgroup :=
    congrArg IntermediateField.fixingSubgroup L.toIntermediateField.fieldRange_val
  let equiv := t.toMulEquiv.trans (MulEquiv.subgroupCongr h)
  have eq (s : Galois L) : groundRestriction L W s = equiv s := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply e.symm.injective
    have sq := (squareMap (groundProlongation L) W).intertwines s x
    simp only [squareMap_lift] at sq
    apply sq.trans
    change s (e.symm x) = e.symm ((t s).val x)
    rw [show (t s).val x = e (s (e.symm x)) from
      TauCeti.absoluteGaloisGroupEquivFixingSubgroup_apply K L L.val s x,e.symm_apply_apply]
  exact (funext eq) ▸ equiv.bijective

end
end Fpt.MilneConstant
