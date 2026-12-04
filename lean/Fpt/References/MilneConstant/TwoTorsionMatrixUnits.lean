import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Group.End

/-! Two permutations of the nonidentity elements in a group of order four
provide the four elementary matrices on that group. The result is stated
on the full point group so its endomorphisms can also act on the Tate module. -/
namespace Fpt.MilneConstant.Supersingular
noncomputable section
variable {A : Type*} [AddCommGroup A]

private def pair (p q : A) : AddMonoid.End A →+ A × A where
  toFun f := (f p, f q)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A subring containing endomorphisms acting as a three-cycle and a
transposition realizes every endomorphism of the two-torsion group. -/
theorem realizes_two_torsion (S : Subring (AddMonoid.End A))
    (s b : AddMonoid.End A) (hs : s ∈ S) (hb : b ∈ S)
    (p q : A) (hp : p+p=0) (hq : q+q=0)
    (all : ∀ x : A, x+x=0 → x=0 ∨ x=p ∨ x=q ∨ x=p+q)
    (sp : s p=q) (sq : s q=p+q) (bp : b p=p) (bq : b q=p+q)
    (f : AddSubgroup.torsionBy A (2:ℤ) →+ A) :
    ∃ g ∈ S, ∀ x : AddSubgroup.torsionBy A (2:ℤ), g x.1 = f x := by
  let d : AddMonoid.End A := 1+b
  have hd : d ∈ S := S.add_mem S.one_mem hb
  have qp : q+(p+q)=p := by rw [add_left_comm, hq, add_zero]
  have dp : d p=0 := by change p+b p=0; rw [bp,hp]
  have dq : d q=p := by change q+b q=p; rw [bq,qp]
  let e : AddMonoid.End A := d*(s*s)
  have he : e ∈ S := S.mul_mem hd (S.mul_mem hs hs)
  have ep : e p=p := by change d (s (s p))=p; rw [sp,sq,map_add,dp,dq,zero_add]
  have eq : e q=0 := by change d (s (s q))=0; rw [sq,map_add,sp,sq,qp,dp]
  let X := S.toAddSubgroup.map (pair p q)
  have gmem {g : AddMonoid.End A} (hg : g ∈ S) : (g p,g q) ∈ X := ⟨g,hg,rfl⟩
  have m₁ : (p,0) ∈ X := by simpa only [ep,eq] using gmem he
  have m₂ : (0,p) ∈ X := by simpa only [dp,dq] using gmem hd
  have m₃ : (q,0) ∈ X := by
    have h := gmem (S.mul_mem hs he)
    change (s (e p),s (e q)) ∈ X at h
    rwa [ep,eq,sp,map_zero] at h
  have m₄ : (0,q) ∈ X := by
    have h := gmem (S.mul_mem hs hd)
    change (s (d p),s (d q)) ∈ X at h
    rwa [dp,dq,sp,map_zero] at h
  have first (x : A) (hx : x+x=0) : (x,0) ∈ X := by
    rcases all x hx with rfl|rfl|rfl|rfl
    · exact X.zero_mem
    · exact m₁
    · exact m₃
    · simpa only [Prod.mk_add_mk,add_zero] using X.add_mem m₁ m₃
  have second (x : A) (hx : x+x=0) : (0,x) ∈ X := by
    rcases all x hx with rfl|rfl|rfl|rfl
    · exact X.zero_mem
    · exact m₂
    · exact m₄
    · simpa only [Prod.mk_add_mk,add_zero] using X.add_mem m₂ m₄
  have mem (x : A) : x ∈ AddSubgroup.torsionBy A (2:ℤ) ↔ x+x=0 := by
    change (2:ℤ) • x=0 ↔ _
    rw [two_zsmul]
  let P : AddSubgroup.torsionBy A (2:ℤ) := ⟨p,(mem p).2 hp⟩
  let Q : AddSubgroup.torsionBy A (2:ℤ) := ⟨q,(mem q).2 hq⟩
  have two (x : AddSubgroup.torsionBy A (2:ℤ)) : f x+f x=0 := by
    rw [← map_add, show x+x=0 from Subtype.ext ((mem x.1).1 x.2), map_zero]
  have desired : (f P,f Q) ∈ X := by
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using X.add_mem (first _ (two P)) (second _ (two Q))
  obtain ⟨g,hg,h⟩ := desired
  have gp : g p=f P := congrArg Prod.fst h
  have gq : g q=f Q := congrArg Prod.snd h
  refine ⟨g,hg,fun x => ?_⟩
  rcases all x.1 ((mem x.1).1 x.2) with hz|hz|hz|hz
  · rw [show x=0 from Subtype.ext hz, map_zero]; exact map_zero g
  · rw [show x=P from Subtype.ext hz]; exact gp
  · rw [show x=Q from Subtype.ext hz]; exact gq
  · rw [show x=P+Q from Subtype.ext hz, map_add]
    change g (p+q)=f P+f Q
    rw [map_add,gp,gq]

end
end Fpt.MilneConstant.Supersingular
