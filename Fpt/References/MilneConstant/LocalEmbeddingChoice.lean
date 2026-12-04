import Fpt.References.MilneConstant.LocalSquare

/-! The local restriction out of the fixing subgroup is independent of
the prolongation of the splitting field's chosen embedding. -/
namespace Fpt.MilneConstant
open Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
variable {K D : Type} [Field K] [Field D]
variable {L : FiniteGaloisIntermediateField K (SeparableClosure K)} {v : L →+* D}

theorem squareLocalisation_eq (j i : SquareEmbedding L v) (W : WeierstrassCurve K) :
    squareLocalisation j W = squareLocalisation i W := by
  letI : Algebra K (SeparableClosure D) := (j.lift.comp (algebraMap K (SeparableClosure K))).toAlgebra
  let j' : SeparableClosure K →ₐ[K] SeparableClosure D := ⟨j.lift,fun _ => rfl⟩
  let i' : SeparableClosure K →ₐ[K] SeparableClosure D :=
    ⟨i.lift,fun x => (i.agrees (algebraMap K L x)).trans (j.agrees (algebraMap K L x)).symm⟩
  obtain ⟨t,ht⟩ := j'.exists_comp_eq_of_normal i'
  have hl (x : SeparableClosure K) : j.lift (t x) = i.lift x := DFunLike.congr_fun ht x
  let τ : L.fixingSubgroup := ⟨t,fun a => j.lift.injective ((hl a).trans ((i.agrees a).trans (j.agrees a).symm))⟩
  let f := squareMap j W
  let g := squareMap i W
  have lifts (x : SeparableClosure K) : f.lift (t x) = g.lift x :=
    (squareMap_lift j W _).trans ((hl x).trans (squareMap_lift i W x).symm)
  have hp (P : GeometricPoints W) : f.points (τ • P) = g.points P :=
    DFunLike.congr_fun ((f.coordinates.comp (galoisPoints_spec W t)).congr g.coordinates lifts) P
  let r (i : SquareEmbedding L v) (s : Galois D) : L.fixingSubgroup :=
    ⟨(squareMap i W).res s,squareMap_fixes i W s⟩
  have comm (s : Galois D) : τ * r i s = r j s * τ := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    apply f.lift.injective
    exact (lifts _).trans ((g.intertwines s x).trans
      ((congrArg (fun y => s y) (lifts x)).symm.trans (f.intertwines s (t x)).symm))
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨-f.points (z.val τ),?_⟩
  apply Subtype.ext
  funext s
  change s • -f.points (z.val τ) - -f.points (z.val τ) =
    f.points (z.val (r j s)) - g.points (z.val (r i s))
  have eq := congrArg (fun h => f.points (z.val h)) (comm s)
  have eqv (P : GeometricPoints W) : f.points (r j s • P) = s • f.points P := f.equivariant s P
  simp only [z.property.2,map_add,hp,eqv] at eq
  rw [smul_neg,neg_sub_neg]
  exact sub_eq_sub_iff_add_eq_add.mpr eq

end
end Fpt.MilneConstant
