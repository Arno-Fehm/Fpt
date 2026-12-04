import Fpt.References.MilneCasselsTate.ThetaFunctions

/-! Associativity of the elliptic two-theta factors follows by composing
their operators on the function field. Their commutator is the two-Weil
pairing, including at the origin and on the diagonal. -/

namespace Fpt.MilneCasselsTate.Theta
open WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree Fpt.Kummer Fpt.MilneTate
open Fpt.PoonenStoll.EllipticFunction Fpt.MilneLocalEuler
noncomputable section
set_option quotPrecheck false
attribute [local instance] Classical.decEq
variable {K : Type} [Field K] [CharP K 3] {a b : K} [(shortModel a b).IsElliptic]
local notation "W" => shortModel a b
local notation "F" => Affine.FunctionField (shortModel a b)
local notation "V" => torsionTwo (shortModel a b).toAffine.Point
local notation "i" => algebraMap K F

private def op (P : V) (f : F) : F := (sectionUnit W P.val : F)*translateFunction W P.val f

private theorem op_scalar (P : V) (c : K) (f : F) : op P (i c*f) = i c*op P f := by
  simp only [op,map_mul,AlgHom.commutes]
  ac_rfl

private theorem op_comp (P Q : V) (f : F) :
    op P (op Q f) = i (factor a P.val Q.val)*op (P+Q) f := by
  unfold op
  rw [map_mul,← mul_assoc,section_mul_translation P Q,mul_assoc]
  exact congrArg (fun u : F => i (factor a P.val Q.val)*((sectionUnit W (P.val+Q.val):F)*u))
    (DFunLike.congr_fun (translateFunction_add W P.val Q.val) f).symm

theorem factor_assoc (P Q R : V) :
    factor a P.val Q.val * factor a (P+Q).val R.val = factor a Q.val R.val * factor a P.val (Q+R).val := by
  let t := op (P+(Q+R)) 1
  have nt : t ≠ 0 := by
    change (sectionUnit W _ : F) * translateFunction W _ 1 ≠ 0
    rw [map_one,mul_one]; exact Units.ne_zero _
  apply (algebraMap K F).injective
  apply mul_right_cancel₀ nt
  simp only [map_mul]
  change _ * op (P+(Q+R)) 1 = _ * op (P+(Q+R)) 1
  calc
    _ = i (factor a P.val Q.val) * op (P+Q) (op R 1) := by
      rw [op_comp (P+Q) R,add_assoc,mul_assoc]
    _ = op P (op Q (op R 1)) := (op_comp P Q _).symm
    _ = _ := by rw [op_comp Q R, op_scalar, op_comp, mul_assoc]

private theorem factor_reversal (P Q : V) :
    factor a P.val Q.val = (if P=0 ∨ Q=0 ∨ P=Q then (1:K) else -1)*factor a Q.val P.val := by
  obtain ⟨P,hP⟩ := P
  obtain ⟨Q,hQ⟩ := Q
  cases P with
  | zero =>
    have hz : (⟨Point.zero,hP⟩ : V)=0 := Subtype.ext rfl
    rw [if_pos (Or.inl hz),one_mul]
    cases Q <;> rfl
  | some r y hr =>
    obtain rfl := ordinate_zero hr hP
    cases Q with
    | zero =>
      have hz : (⟨Point.zero,hQ⟩ : V)=0 := Subtype.ext rfl
      rw [if_pos (Or.inr (Or.inl hz)),one_mul]; rfl
    | some s z hs =>
      obtain rfl := ordinate_zero hs hQ
      by_cases h : r=s
      · subst s; rw [if_pos (Or.inr (Or.inr rfl)),one_mul]
      · have ne : ¬((⟨Point.some r 0 hr,hP⟩ : V)=0 ∨ (⟨Point.some s 0 hs,hQ⟩ : V)=0 ∨
            (⟨Point.some r 0 hr,hP⟩ : V)=⟨Point.some s 0 hs,hQ⟩) := by
          rintro (e|e|e)
          · exact Point.some_ne_zero hr (congrArg Subtype.val e)
          · exact Point.some_ne_zero hs (congrArg Subtype.val e)
          · exact h (Point.some.inj (congrArg Subtype.val e)).1
        rw [if_neg ne]
        change (if r=s then -a else r-s) = (-1)*(if s=r then -a else s-r)
        rw [if_neg h,if_neg (Ne.symm h)]; ring

/-- In the actual ground-field units, the quotient of the two orders
of composition is the sign of the Weil pairing. -/
theorem factor_commutator (ha : a ≠ 0) [IsAddKleinFour V] (P Q : V) :
    factorUnit ha P.val Q.val / factorUnit ha Q.val P.val = (muTwoSign K (weilTwo V P Q)).toMul := by
  apply div_eq_iff_eq_mul.mpr
  apply Units.ext
  change factor a P.val Q.val = (signUnit K (Multiplicative.ofAdd (weilTwo V P Q)) : K) * factor a Q.val P.val
  rw [factor_reversal P Q]
  congr 1
  rw [show (weilTwo V P Q : ZMod 2) = _ from weilTwo_apply P Q]
  split <;> simp [signUnit,show Multiplicative.ofAdd (1:ZMod 2) ≠ 1 by decide]

end
end Fpt.MilneCasselsTate.Theta
