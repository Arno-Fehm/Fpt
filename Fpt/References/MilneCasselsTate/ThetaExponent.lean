import Fpt.References.MilneCasselsTate.ThetaPolarization
import Fpt.References.MilneCasselsTate.ThetaTorsor
import Fpt.References.MilneTate.CupAlternating

/-! Every degree-two theta obstruction has exponent dividing two. In
particular restriction of the degree-2n theta factor to E[2], where
the factor is raised to the nth power, contributes zero for even n. -/

namespace Fpt.MilneCasselsTate.Theta
open Fpt.Kummer Fpt.CharThree Fpt.MilneTate Fpt.PoonenStoll Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
private theorem class_add_self {A Z : Type*} [AddCommGroup A] [AddCommGroup Z] (d : A →+ Z) (x : HOneTwo d) :
    x+x=0 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (boundaryTwo d).range x
  let π := QuotientAddGroup.mk' (boundaryTwo d).range
  have zero : z+z=0 := Subtype.ext (show z.val+z.val=0 by
    simpa only [two_nsmul] using (show 2 • z.val=0 from z.property))
  exact (π.map_add z z).symm.trans ((congrArg π zero).trans π.map_zero)

private theorem twice_of_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A → B) (x : A) (c : B)
    (hx : x+x=0) (h0 : f 0=0) (hc : c=0) (h : f (x+x) = f x + f x + c) : 2 • f x = 0 := by
  rw [hx,h0,hc,add_zero] at h
  exact (two_nsmul _).trans h.symm

variable {K : Type} [Field K] [CharP K 3] {a b : K} (ha : a ≠ 0) [(shortModel a b).IsElliptic]
local notation "E" => shortModel a b

theorem periodIndexObstruction_two (x : HOneTwo (geometricCoboundary E)) :
    2 • periodIndexObstruction ha x = 0 := by
  have zero : periodIndexObstruction (b:=b) ha 0 = 0 := periodIndexObstruction_zero_of_forget ha 0 (map_zero _)
  have alt : ellipticBrauerCup E x x = 0 :=
    (congrArg (signToBrauer K) (ellipticCup_alternating E x)).trans (map_zero _)
  exact twice_of_eq (periodIndexObstruction (b:=b) ha) x _ (class_add_self _ x) zero alt
    (periodIndexObstruction_add ha x x)

theorem periodIndexObstruction_even (x : HOneTwo (geometricCoboundary E)) {n : ℕ} (even : Even n) :
    n • periodIndexObstruction ha x = 0 := by
  obtain ⟨m,hm⟩ := even
  rw [show n=m*2 by omega,mul_smul,periodIndexObstruction_two,smul_zero]

end
end Fpt.MilneCasselsTate.Theta
