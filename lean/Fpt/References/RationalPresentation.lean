import Fpt.References.PolynomialPresentation

/-! A presentation of κ(t) by pairs of polynomial codes. An input with zero
denominator has its denominator replaced by one, so evaluation is total;
every ordinary nonzero-denominator presentation retains its usual value. -/

namespace Fpt.RationalCodes
open PolynomialCodes Classical
variable {k : Type} [Field k]

abbrev Code (k : Type) := PolynomialCodes.Code k × PolynomialCodes.Code k

noncomputable def safe (b : PolynomialCodes.Code k) : PolynomialCodes.Code k :=
  if PolynomialCodes.val b = 0 then [(0,1)] else b

theorem safe_ne (b : PolynomialCodes.Code k) : PolynomialCodes.val (safe b) ≠ 0 := by
  classical
  by_cases h : PolynomialCodes.val b = 0 <;> simp [safe,h]

noncomputable def val (x : Code k) : RatFunc k :=
  algebraMap (Polynomial k) _ (PolynomialCodes.val x.1) /
  algebraMap (Polynomial k) _ (PolynomialCodes.val (safe x.2))

theorem onto : Function.Surjective (val (k := k)) := by
  intro x
  obtain ⟨a,ha⟩ := PolynomialCodes.onto x.num
  obtain ⟨b,hb⟩ := PolynomialCodes.onto x.denom
  refine ⟨(a,b), ?_⟩
  simp [val,safe,ha,hb,x.denom_ne_zero]

noncomputable def mul (a b : Code k) : Code k :=
  (PolynomialCodes.mul a.1 b.1, PolynomialCodes.mul (safe a.2) (safe b.2))

noncomputable def add (a b : Code k) : Code k :=
  (PolynomialCodes.mul a.1 (safe b.2) ++ PolynomialCodes.mul b.1 (safe a.2),
   PolynomialCodes.mul (safe a.2) (safe b.2))

private theorem denom_safe (d e : PolynomialCodes.Code k) :
    safe (PolynomialCodes.mul (safe d) (safe e)) = PolynomialCodes.mul (safe d) (safe e) := by
  change (if PolynomialCodes.val (PolynomialCodes.mul (safe d) (safe e)) = 0 then [(0,1)] else _) = _
  rw [ite_eq_right (by rw [PolynomialCodes.val_mul]; exact mul_ne_zero (safe_ne _) (safe_ne _))]

@[simp] theorem mul_val (a b : Code k) : val (mul a b) = val a * val b := by
  simp only [val,mul,denom_safe,PolynomialCodes.val_mul,map_mul,div_mul_div_comm]

@[simp] theorem add_val (a b : Code k) : val (add a b) = val a + val b := by
  simp only [val,add,denom_safe,PolynomialCodes.val_mul,PolynomialCodes.val_append,map_mul,map_add]
  rw [div_add_div _ _ (RatFunc.algebraMap_ne_zero (safe_ne _)) (RatFunc.algebraMap_ne_zero (safe_ne _))]
  ring

theorem eq_iff (a b : Code k) : val a = val b ↔
    PolynomialCodes.val (PolynomialCodes.mul a.1 (safe b.2)) =
    PolynomialCodes.val (PolynomialCodes.mul b.1 (safe a.2)) := by
  rw [val,val, div_eq_div_iff (RatFunc.algebraMap_ne_zero (safe_ne _))
    (RatFunc.algebraMap_ne_zero (safe_ne _)), ← map_mul, ← map_mul,
    (RatFunc.algebraMap_injective k).eq_iff, PolynomialCodes.val_mul, PolynomialCodes.val_mul]

section Computability
variable [Finite k] [Primcodable k]

theorem safe_prim : Primrec (safe (k := k)) := by
  classical
  have hz : PrimrecPred (fun b : PolynomialCodes.Code k => PolynomialCodes.val b = 0) :=
    (PolynomialCodes.equal_prim.comp Primrec.id (Primrec.const [])).of_eq (fun _ => by simp)
  exact Primrec.ite hz (Primrec.const _) Primrec.id

theorem mul_prim : Primrec₂ (mul (k := k)) :=
  (PolynomialCodes.mul_prim.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
  (PolynomialCodes.mul_prim.comp (safe_prim.comp (Primrec.snd.comp Primrec.fst))
    (safe_prim.comp (Primrec.snd.comp Primrec.snd)))

theorem add_prim : Primrec₂ (add (k := k)) :=
  (Primrec.list_append.comp
    (PolynomialCodes.mul_prim.comp (Primrec.fst.comp Primrec.fst) (safe_prim.comp (Primrec.snd.comp Primrec.snd)))
    (PolynomialCodes.mul_prim.comp (Primrec.fst.comp Primrec.snd) (safe_prim.comp (Primrec.snd.comp Primrec.fst)))).pair
  (PolynomialCodes.mul_prim.comp (safe_prim.comp (Primrec.snd.comp Primrec.fst))
    (safe_prim.comp (Primrec.snd.comp Primrec.snd)))

theorem equal_prim : PrimrecRel (fun a b : Code k => val a = val b) :=
  (PolynomialCodes.equal_prim.comp
    (PolynomialCodes.mul_prim.comp (Primrec.fst.comp Primrec.fst) (safe_prim.comp (Primrec.snd.comp Primrec.snd)))
    (PolynomialCodes.mul_prim.comp (Primrec.fst.comp Primrec.snd) (safe_prim.comp (Primrec.snd.comp Primrec.fst)))).of_eq
  (fun p => (eq_iff p.1 p.2).symm)

noncomputable def presentation : RingPresentation (Code k) (RatFunc k) where
  val := val
  onto := onto
  add := add
  mul := mul
  add_prim := add_prim
  mul_prim := mul_prim
  add_val := add_val
  mul_val := mul_val
  equal_prim := equal_prim

end Computability
end Fpt.RationalCodes
