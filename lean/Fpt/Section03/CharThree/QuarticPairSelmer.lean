import Fpt.Section03.CharThree.PolePredicate
import Fpt.Section03.CharThree.QuarticSelmer

/-! The two quartics selected in §3.3 start the simultaneous descent with
a specified nonzero class in each of the actual Selmer groups. -/
namespace Fpt.CharThree
noncomputable section
open Polynomial Fpt.CompletedPlace
attribute [local instance] Classical.decEq

variable {k : Type} [Field k] [CharP k 3]

/-- The smooth twisted quartic and its distinguished nonzero Selmer class. -/
structure MarkedSelmerClass (a t : RatFunc k) : Prop where
  smooth : a≠0
  twist_ne_zero : t≠0
  nonzero : absoluteBranchClass smooth twist_ne_zero≠0
  marked : absoluteBranchClass smooth twist_ne_zero ∈
    selmerGroup (t^2*a) (t^3*a) (mul_ne_zero (pow_ne_zero _ twist_ne_zero) smooth)

/-- The class inside the Selmer subgroup. -/
def MarkedSelmerClass.generator {a t : RatFunc k} (c : MarkedSelmerClass a t) :
    selmerGroup (t^2*a) (t^3*a) (mul_ne_zero (pow_ne_zero _ c.twist_ne_zero) c.smooth) :=
  ⟨absoluteBranchClass c.smooth c.twist_ne_zero,c.marked⟩

theorem MarkedSelmerClass.generator_ne_zero {a t : RatFunc k} (c : MarkedSelmerClass a t) :
    c.generator≠0 := fun h => c.nonzero (congrArg Subtype.val h)

private theorem marked_of_simple [PerfectField k] {p m l : k[X]} (hp : Irreducible p) (hd : p∣A l)
    (hs : ¬p^2∣A l) (hm : m≠0)
    (loc : ∀ P : Place k, NonzeroAffinePoint (polynomialMap P m) (polynomialMap P l)) :
    MarkedSelmerClass (algebraMap k[X] (RatFunc k) (A l)) (algebraMap k[X] (RatFunc k) m) := by
  let ι := algebraMap k[X] (RatFunc k)
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  have ha : ι (A l)≠0 := by simpa using hi.ne (show A l≠0 from fun hz => hs (hz ▸ dvd_zero _))
  have ht : ι m≠0 := by simpa using hi.ne hm
  refine ⟨ha,ht,absoluteBranchClass_ne_zero ha ht (reciprocal_irreducible hp (PerfectField.separable_of_irreducible hp) hd hs),?_⟩
  apply absoluteBranchClass_mem_selmer_of_local_points
  intro P
  have hx := loc P
  let x := hx.choose
  let y := hx.choose_spec.choose
  have he : y^2=polynomialMap P m*quartic (polynomialMap P l) x := hx.choose_spec.choose_spec.2
  refine ⟨x,y,?_⟩
  change y^2=polynomialMap P m*(polynomialMap P (A l)*x^4+x+1)
  simpa only [quartic,A,map_add,map_one,map_pow] using he

/-- Both initial classes are nonzero and satisfy all local Kummer conditions
for the very same two polynomials and distinguished places. -/
theorem QuarticPair.initialSelmerClasses [Finite k] {a w₁ w₂ : k[X]} (pair : QuarticPair a w₁ w₂) :
    let ι := algebraMap k[X] (RatFunc k)
    MarkedSelmerClass (ι (A (lambda (G a) w₁))) 1 ∧
    MarkedSelmerClass (ι (A (lambda (G a) w₂))) (ι a) := by
  obtain ⟨P,Q,_,_,hp,hq,_,⟨hdP,hsP⟩,⟨hdQ,hsQ⟩,_,_⟩ := pair.signPrimes
  constructor
  · have h := marked_of_simple hp hdP hsP (m:=1) one_ne_zero (fun ν => by
      simpa only [map_one] using (pair.localPoints ν).1)
    simpa only [map_one] using h
  · exact marked_of_simple hq hdQ hsQ pair.multiplier (fun ν => (pair.localPoints ν).2)

end
end Fpt.CharThree
