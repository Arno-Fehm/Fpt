import Fpt.References.MilneConstant.LocalRestriction

/-! Functoriality of elliptic H¹ around a square of ground fields.
The map on the lower right factors through the fixing subgroup belonging
to the finite splitting field on the left. -/
namespace Fpt.MilneConstant
open Fpt.EllipticGalois Fpt.Kummer
noncomputable section
attribute [local instance] Classical.decEq
variable {K A D : Type} [Field K] [Field A] [Field D]

structure CompatibleEmbedding {L S M : Type} [Field L] [Field S] [Field M]
    (i : L →+* S) (u : L →+* M) where
  lift : S →+* M
  agrees : ∀ a : L, lift (i a) = u a

variable (L : FiniteGaloisIntermediateField K (SeparableClosure K)) (v : L →+* D)
abbrev SquareEmbedding := CompatibleEmbedding L.val.toRingHom ((algebraMap D (SeparableClosure D)).comp v)

instance : Nonempty (SquareEmbedding L v) := by
  letI : Algebra L (SeparableClosure D) := ((algebraMap D (SeparableClosure D)).comp v).toAlgebra
  let j : SeparableClosure K →ₐ[L] SeparableClosure D := IsSepClosed.lift
  exact ⟨⟨j.toRingHom,fun a => j.commutes a⟩⟩

variable {L v} (j : SquareEmbedding L v) (W : WeierstrassCurve K)
private def retarget {E : WeierstrassCurve K} {V V' : WeierstrassCurve D}
    (h : V = V') (f : LocalMap E V) : LocalMap E V' := h ▸ f

private theorem retarget_lift {E : WeierstrassCurve K} {V V' : WeierstrassCurve D}
    (h : V = V') (f : LocalMap E V) : (retarget h f).lift = f.lift := by subst V'; rfl

private theorem retarget_zero {E : WeierstrassCurve K} {V V' : WeierstrassCurve D}
    (h : V = V') (f : LocalMap E V) (x : HOne (geometricCoboundary E)) :
    (retarget h f).cochains.hOne x = 0 ↔ f.cochains.hOne x = 0 := by subst V'; rfl

private theorem embedding_base (a : K) :
    j.lift (algebraMap K (SeparableClosure K) a) = algebraMap D (SeparableClosure D)
      ((v.comp (algebraMap K L)) a) := j.agrees (algebraMap K L a)

def squareMap : LocalMap W ((W.map (algebraMap K L)).map v) :=
  retarget (WeierstrassCurve.map_map ..).symm
    (ofProlongation W (v.comp (algebraMap K L)) j.lift (embedding_base j))

theorem squareMap_lift (a : SeparableClosure K) : (squareMap j W).lift a = j.lift a := by
  rw [squareMap,retarget_lift]
  rfl

theorem squareMap_res_eq (V : WeierstrassCurve K) : (squareMap j W).res = (squareMap j V).res := by
  apply DFunLike.ext
  intro s
  apply AlgEquiv.ext
  intro a
  apply j.lift.injective
  calc
    j.lift ((squareMap j W).res s a) = s (j.lift a) := by
      simpa only [squareMap_lift] using (squareMap j W).intertwines s a
    _ = j.lift ((squareMap j V).res s a) := by
      simpa only [squareMap_lift] using ((squareMap j V).intertwines s a).symm

theorem squareMap_fixes (s : Galois D) : (squareMap j W).res s ∈ L.fixingSubgroup := by
  intro a
  change (squareMap j W).res s (a : SeparableClosure K) = a
  apply j.lift.injective
  have h := (squareMap j W).intertwines s (a : SeparableClosure K)
  rw [squareMap_lift,squareMap_lift] at h
  exact h.trans ((congrArg (fun z => s z) (j.agrees a)).trans
    ((s.commutes (v a)).trans (j.agrees a).symm))

def squareLocalisation := (subgroupCochains (squareMap j W) L.fixingSubgroup (squareMap_fixes j W)).hOne

theorem squareLocalisation_zero (i : K →+* A) (f : A →+* D)
    (comm : ∀ a, f (i a) = v (algebraMap K L a)) (x : HOne (geometricCoboundary W))
    (hx : (fieldLocalisation W i).hOne x = 0) :
    squareLocalisation j W (restrictHOne L.fixingSubgroup x) = 0 := by
  let g := (canonicalLocalMap W i).comp (canonicalLocalMap _ f)
  have hv : (W.map i).map f = (W.map (algebraMap K L)).map v := by
    rw [WeierstrassCurve.map_map,WeierstrassCurve.map_map]
    exact congrArg W.map (RingHom.ext comm)
  have eq := (squareMap j W).hOne_eq (retarget hv g) (fun a => by
    rw [squareMap_lift,embedding_base,retarget_lift]
    change algebraMap D (SeparableClosure D) (v (algebraMap K L a)) =
      (canonicalLocalMap _ f).lift ((canonicalLocalMap W i).lift (algebraMap K (SeparableClosure K) a))
    rw [canonicalLocalMap_base,canonicalLocalMap_base,comm])
  rw [squareLocalisation,subgroupCochains_restrict,eq,retarget_zero]
  let further := (canonicalLocalMap (W.map i) f).cochains.hOne
  have zero := (DFunLike.congr_fun (canonicalLocalMap_hOne W i) x).trans hx
  exact ((canonicalLocalMap W i).comp_hOne (canonicalLocalMap (W.map i) f) x).trans
    ((congrArg further zero).trans further.map_zero)

end
end Fpt.MilneConstant
