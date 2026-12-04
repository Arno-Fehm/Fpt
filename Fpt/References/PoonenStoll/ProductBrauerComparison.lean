import Fpt.References.PoonenStoll.ProductBrauerPullback
import Fpt.References.PoonenStoll.CochainLiftExistence

namespace Fpt.PoonenStoll.HomogeneousSpace
noncomputable section
attribute [local instance] Classical.decEq
set_option quotPrecheck false
open Fpt.CharThree Fpt.CompletedPlace
open scoped DirectSum
attribute [local instance] Classical.decEq
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
variable {k : Type} [Field k] [CharP k 3] {a b : RatFunc k} (ha : a ≠ 0) (r : ReciprocityData k)
local notation "S" => ↥(shaGroup a b)

private theorem transported_lift (x t : S) (hx : HasLifts ha x)
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {Mv : Place k → Type*} [∀ v, AddCommGroup (Mv v)]
    (e : BrauerDiagram (Brauer.Group (RatFunc k)) M N (fun v : Place k => Brauer.Group (FieldAt v)) Mv QModZ)
    (p : BrauerDiagram.Pullback ((canonicalLocalizations ha x).diagram r) e) :
    ∃ (f : M) (c : ⨁ v : Place k, Brauer.Group (FieldAt v)), e.IsLift (p.principals (functionBoundary
      (shortTorsorCoordinates a b ha (representative a b x)) (-t.val))) f c ∧
      canonicalRow ha r x hx t = r.total c := by
  obtain ⟨f,c,h⟩ := (hasLifts_iff_boundary_mem_domain ha r x).mp hx t
  exact ⟨p.functions f,c,p.isLift h,((canonicalLocalizations ha x).evaluationOfCochains r hx).row_eq_sum t h⟩

/-- A comparison on principal-function cohomology gives the actual
first-variable additivity law. Its proof identifies the scalar lifts
after pulling back all three rows and applies global reciprocity once. -/
theorem canonicalRow_add_of_product (x y t : S) (hx : HasLifts ha x) (hy : HasLifts ha y)
    (hxy : HasLifts ha (x+y)) {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {Mv : Place k → Type*} [∀ v, AddCommGroup (Mv v)]
    (e : BrauerDiagram (Brauer.Group (RatFunc k)) M N (fun v : Place k => Brauer.Group (FieldAt v)) Mv QModZ)
    (inv : e.invariant = r.invariant)
    (p : BrauerDiagram.Pullback ((canonicalLocalizations ha x).diagram r) e)
    (q : BrauerDiagram.Pullback ((canonicalLocalizations ha y).diagram r) e)
    (m : BrauerDiagram.Pullback ((canonicalLocalizations ha (x+y)).diagram r) e)
    (square : m.principals (functionBoundary (shortTorsorCoordinates a b ha (representative a b (x+y))) (-t.val)) =
      p.principals (functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-t.val)) +
      q.principals (functionBoundary (shortTorsorCoordinates a b ha (representative a b y)) (-t.val))) :
    canonicalRow ha r (x+y) hxy t = canonicalRow ha r x hx t + canonicalRow ha r y hy t := by
  obtain ⟨fx,cx,vx,rx⟩ := transported_lift ha r x t hx e p
  obtain ⟨fy,cy,vy,ry⟩ := transported_lift ha r y t hy e q
  obtain ⟨fs,cs,vs,rs⟩ := transported_lift ha r (x+y) t hxy e m
  have equal := BrauerDiagram.sum_add_of_lifts_with r.invariant inv vx vy vs square
  exact rs.trans (equal.trans (congrArg₂ (· + ·) rx.symm ry.symm))

end
end Fpt.PoonenStoll.HomogeneousSpace
