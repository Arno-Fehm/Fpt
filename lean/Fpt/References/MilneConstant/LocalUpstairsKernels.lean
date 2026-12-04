import Fpt.References.MilneConstant.LocalSquare
import Fpt.References.MilneConstant.LocalPlaces
import Fpt.Section03.CharThree.ConstantDescent

/-! A class in the manuscript's Sha restricts to a locally trivial class at
every place of the splitting function field, for every prolongation of the
local embedding to the separable closures. -/
namespace Fpt.MilneConstant
open Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer Fpt.CharThree
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
variable {k : Type} [Field k]
variable (L : FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k)))
  [Algebra k L] (w : AlgebraicCurve.Place k L)

/-- An embedding of geometric fields agreeing with the completed inclusion on all of L. -/
structure Prolongation where
  embedding : SquareEmbedding L (completionInclusion w)

instance : Nonempty (Prolongation L w) :=
  ⟨⟨Classical.choice (inferInstance : Nonempty (SquareEmbedding L (completionInclusion w)))⟩⟩

variable {L w} (j : Prolongation L w) (W : WeierstrassCurve (RatFunc k))

abbrev Prolongation.lift := j.embedding.lift

theorem Prolongation.agrees (a : L) : j.lift a =
    algebraMap w.adicCompletion (SeparableClosure w.adicCompletion) (completionInclusion w a) :=
  j.embedding.agrees a

/-- The Weierstrass model over the upstairs completed field. -/
abbrev upstairsModel := (W.map (algebraMap (RatFunc k) L)).map (completionInclusion w)

/-- The local map on geometric points and on Galois groups. -/
abbrev upstairs : LocalMap W (upstairsModel (w:=w) W) := squareMap j.embedding W

theorem upstairs_lift (a : SeparableClosure (RatFunc k)) : (upstairs j W).lift a = j.lift a :=
  squareMap_lift j.embedding W a

theorem upstairs_res_eq (V : WeierstrassCurve (RatFunc k)) : (upstairs j W).res = (upstairs j V).res :=
  squareMap_res_eq j.embedding W V

theorem upstairs_fixes (s : Galois w.adicCompletion) : (upstairs j W).res s ∈ L.fixingSubgroup :=
  squareMap_fixes j.embedding W s

/-- The local H¹ map on classes of the actual fixing subgroup upstairs. -/
abbrev upstairsLocalisation := squareLocalisation j.embedding W

/-- The intersection of the local kernels at the places of the splitting
field, in the same H¹ group as `shaRestrictionImage`. -/
def locallyTrivialUpstairs (a b : RatFunc k)
    (E : FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k))) [Algebra k E] :=
  ⨅ (w : AlgebraicCurve.Place k E) (j : Prolongation E w), (upstairsLocalisation j (shortModel a b)).ker

end
end Fpt.MilneConstant
