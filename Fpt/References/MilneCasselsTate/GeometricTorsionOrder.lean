import Fpt.References.MilneCasselsTate.KummerTorsionCoefficients
import Fpt.References.MilneLocalEuler.TwoTorsion

/-! Order of the finite Galois modules in the two-power Kummer sequence. -/
namespace Fpt.MilneCasselsTate
open Fpt.CharThree Fpt.EllipticGalois
noncomputable section

section Order
variable {A : Type*} [AddCommGroup A] (m n : ℕ)
private def torsionMultiply : torsionModule A (n*m) →+ torsionModule A n :=
  ((nsmulAddMonoidHom (α := A) m).comp (torsionModule A (n*m)).subtype).codRestrict _ fun x => by
    change n • (m • x.val) = 0
    rw [← mul_smul]
    exact x.property

private def torsionMultiplyKernel : (torsionMultiply (A := A) m n).ker ≃ torsionModule A m where
  toFun x := ⟨x.val.val,congrArg Subtype.val x.property⟩
  invFun x := ⟨⟨x.val,by
    change (n*m) • x.val = 0
    rw [mul_smul,show m • x.val = 0 from x.property,smul_zero]⟩,Subtype.ext x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_torsion_mul (hm : Function.Surjective (nsmulAddMonoidHom (α := A) m)) :
    Nat.card (torsionModule A (n*m)) = Nat.card (torsionModule A m) * Nat.card (torsionModule A n) := by
  have surj : Function.Surjective (torsionMultiply (A := A) m n) := by
    intro x
    obtain ⟨y,hy⟩ := hm x.val
    refine ⟨⟨y,?_⟩,Subtype.ext hy⟩
    change (n*m) • y = 0
    rw [mul_smul, show m • y = x.val from hy]
    exact x.property
  exact (AddSubgroup.card_ker_mul_card_of_surjective surj).symm.trans
    (congrArg (· * Nat.card (torsionModule A n)) (Nat.card_congr (torsionMultiplyKernel m n)))

theorem card_torsion_two_pow (h : Function.Surjective (nsmulAddMonoidHom (α := A) 2)) (r : ℕ) :
    Nat.card (torsionModule A (2^r)) = Nat.card (torsionModule A 2)^r := by
  induction r with
  | zero =>
    have : Subsingleton (torsionModule A (2^0)) := ⟨fun x y => Subtype.ext (by
      have hx : (2^0 : ℕ) • x.val = 0 := x.property
      have hy : (2^0 : ℕ) • y.val = 0 := y.property
      simpa using hx.trans hy.symm)⟩
    exact (Nat.card_unique (α := torsionModule A (2^0))).trans (pow_zero _).symm
  | succ r ih =>
    rw [pow_succ 2, card_torsion_mul 2 (2^r) h, ih, ←pow_succ']
end Order

attribute [local instance] Classical.decEq
variable {K : Type} [Field K] [CharP K 3] (a b : K) (ha : a ≠ 0) (n : ℕ)
include ha

/-- E[2ⁿ] has order 4ⁿ on the geometric short curve. -/
theorem card_geometric_two_pow_torsion :
    Nat.card (torsionModule (Points (shortModel a b) (SeparableClosure K)) (2^n)) = 4^n := by
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  let : ((shortModel a b).toAffine.baseChange (SeparableClosure K)).IsElliptic :=
    inferInstanceAs ((shortModel a b).map (algebraMap K (SeparableClosure K))).IsElliptic
  let : NeZero (2 : SeparableClosure K) := ⟨fun h => by
    have := (CharP.cast_eq_zero_iff (SeparableClosure K) 3 2).mp h
    omega⟩
  have h : Nat.card (torsionModule (Points (shortModel a b) (SeparableClosure K)) 2) = 4 :=
    Fpt.MilneLocalEuler.card_twoTorsion ((shortModel a b).toAffine.baseChange (SeparableClosure K))
  rw [card_torsion_two_pow (geometric_doubling a b ha),h]

theorem finite_geometric_two_pow_torsion :
    Finite (torsionModule (Points (shortModel a b) (SeparableClosure K)) (2^n)) :=
  Nat.finite_of_card_ne_zero ((card_geometric_two_pow_torsion a b ha n).trans_ne (by positivity))

end
end Fpt.MilneCasselsTate
