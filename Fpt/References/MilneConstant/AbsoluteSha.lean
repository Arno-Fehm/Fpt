import Fpt.References.MilneConstant.AbsoluteLocalisation
import Fpt.References.MilneConstant.LocalUpstairsKernels

/-! The kernel used in restriction descent is the ordinary
Tate–Shafarevich group of the base-changed curve. -/
namespace Fpt.MilneConstant
open Fpt.EllipticGalois Fpt.Kummer Fpt.CharThree
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k E : Type} [Field k] [Field E] [Algebra k E]

/-- Local triviality at all places of a function field over k, using its
own absolute Galois group and its own completions. -/
def absoluteSha (k : Type) [Field k] [Algebra k E] (W : WeierstrassCurve E) :
    AddSubgroup (HOne (geometricCoboundary W)) :=
  ⨅ w : AlgebraicCurve.Place k E, (fieldLocalisation W (completionInclusion w)).hOne.ker

private def shaCongr {W W' : WeierstrassCurve E} (h : W = W') :
    absoluteSha k W ≃+ absoluteSha k W' := by
  subst W'
  exact AddEquiv.refl _

variable (L : FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k))) [Algebra k L]

def locallyTrivialUpstairsEquivSha (a b : RatFunc k) :
    locallyTrivialUpstairs a b L ≃+ absoluteSha k ((shortModel a b).map (algebraMap (RatFunc k) L)) := by
  let W := shortModel a b
  let e := absoluteHOneEquiv L W
  have membership (x) : x ∈ locallyTrivialUpstairs a b L ↔
      e x ∈ absoluteSha k (W.map (algebraMap (RatFunc k) L)) := by
    constructor
    · intro h
      apply AddSubgroup.mem_iInf.mpr
      intro w
      let j : Prolongation L w := Classical.choice inferInstance
      exact (absoluteHOneEquiv_localisation L W (completionInclusion w) j.embedding x).trans
        (AddSubgroup.mem_iInf.mp (AddSubgroup.mem_iInf.mp h w) j)
    · intro h
      apply AddSubgroup.mem_iInf.mpr
      intro w
      apply AddSubgroup.mem_iInf.mpr
      intro j
      exact (absoluteHOneEquiv_localisation L W (completionInclusion w) j.embedding x).symm.trans
        (AddSubgroup.mem_iInf.mp h w)
  exact { toEquiv := e.toEquiv.subtypeEquiv membership
          map_add' := fun x y => Subtype.ext (e.map_add x.val y.val) }

/-- For the fixed constant curve, passing to the larger field changes
only the field of definition of its coefficients. -/
def constantKernelEquivSha :
    locallyTrivialUpstairs (1:RatFunc k) 0 L ≃+ absoluteSha k (constantModel L) := by
  have eq : (shortModel (1:RatFunc k) 0).map (algebraMap (RatFunc k) L) = constantModel L := by
    rw [shortModel_map,map_one,map_zero,constantModel]
  exact (locallyTrivialUpstairsEquivSha L 1 0).trans (shaCongr (k := k) eq)

end
end Fpt.MilneConstant
