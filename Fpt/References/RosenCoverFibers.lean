import Fpt.References.RosenTwistedPoints
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-! A uniform degree bound for fibers of the fixed-point equations
on a finite affine cover of the line. It depends only on a finite
integral generating family of the coordinate ring. -/
namespace Fpt.Rosen
noncomputable section
open Polynomial

structure CoverGenerators (k B : Type*) [Field k] [CommRing B] [Algebra (Polynomial k) B] where
  number : ℕ
  generators : Fin number → B
  spans : Submodule.span (Polynomial k) (Set.range generators)=⊤
  relation : Fin number → Polynomial (Polynomial k)
  monic : ∀ i, (relation i).Monic
  relation_zero : ∀ i, aeval (generators i) (relation i)=0

namespace CoverGenerators
variable {k B : Type*} [Field k] [CommRing B] [Algebra (Polynomial k) B]

def degreeBound (T : CoverGenerators k B) : ℕ := ∏ i, (T.relation i).natDegree

/-- Every module-finite affine coordinate ring has this integral
presentation. The generators need only span the module. -/
def ofFinite [Module.Finite (Polynomial k) B] : CoverGenerators k B := Classical.choice (show Nonempty _ from by
  classical
  obtain ⟨n,b,hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (Module.Finite.fg_top (R:=Polynomial k) (M:=B))
  have eq (i : Fin n) : IsIntegral (Polynomial k) (b i) := IsIntegral.of_finite _ _
  choose f hm hf using eq
  exact ⟨⟨n,b,hb,f,hm,hf⟩⟩)

variable [Algebra k B] [IsScalarTower k (Polynomial k) B] {E Ω : Type*}
  [Field E] [Field Ω] [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω]
  [DecidableEq E] {σ : B ≃ₐ[Polynomial k] B}

/-- Every finite collection of twisted geometric points above one fixed
base value has size bounded by the product of the integral relation
degrees. The bound is independent of the field extension and Frobenius. -/
theorem fiber_bound (T : CoverGenerators k B) (S : Finset (TwistedPoint k E Ω B σ)) (a : E) :
    (S.filter (fun p : TwistedPoint k E Ω B σ => p.base=a)).card ≤ T.degreeBound := by
  classical
  let S' := S.filter (fun p : TwistedPoint k E Ω B σ => p.base=a)
  let ev := (IsScalarTower.toAlgHom k E Ω).comp (aeval a)
  let F := fun i => (T.relation i).map ev.toRingHom
  let roots (i : Fin T.number) := (F i).roots.toFinset
  have base (p : S') : p.val.base=a := (Finset.mem_filter.mp p.property).2
  have specializes (p : S') (g : Polynomial k) : p.val.point (algebraMap (Polynomial k) B g)=ev g := by
    change p.val.point (algebraMap (Polynomial k) B g)=algebraMap E Ω ((aeval a) g)
    simpa only [base p] using p.val.eval_base g
  have lift (p : S') (i : Fin T.number) : p.val.point (T.generators i) ∈ roots i := by
    apply Multiset.mem_toFinset.mpr
    have monic : (F i).Monic := (T.monic i).map _
    apply (mem_roots monic.ne_zero).mpr
    change ((T.relation i).map ev.toRingHom).eval (p.val.point (T.generators i))=0
    have eq : (algebraMap Ω Ω).comp ev.toRingHom = p.val.point.toRingHom.comp (algebraMap (Polynomial k) B) :=
      RingHom.ext fun g => (specializes p g).symm
    change ((T.relation i).map ev.toRingHom).eval (p.val.point.toRingHom (T.generators i))=0
    have h := (map_aeval_eq_aeval_map eq (T.relation i) (T.generators i)).symm
    simpa only [T.relation_zero,map_zero,aeval_def,Algebra.algebraMap_self,eval₂_id] using h
  let j (p : S') (i : Fin T.number) : roots i := ⟨p.val.point (T.generators i),lift p i⟩
  have inj : Function.Injective j := by
    intro p q h
    have same (z : B) : p.val.point z=q.val.point z := by
      have mem : z ∈ Submodule.span (Polynomial k) (Set.range T.generators) := T.spans ▸ trivial
      induction mem using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i,rfl⟩ := hw
        exact congrArg Subtype.val (congrFun h i)
      | zero => simp
      | add x y _ _ hx hy => simp [hx,hy]
      | smul c x _ hx => simp only [Algebra.smul_def,map_mul,specializes,hx]
    have he : p.val.point=q.val.point := AlgHom.ext same
    have ea := (base p).trans (base q).symm
    exact Subtype.ext (by cases p with | mk p hp => cases q with | mk q hq =>
      cases p; cases q; congr)
  have bound := Fintype.card_le_of_injective j inj
  simp only [Fintype.card_coe,Fintype.card_pi] at bound
  refine bound.trans (Finset.prod_le_prod fun i _ => ?_)
  have d : (F i).natDegree≤(T.relation i).natDegree := natDegree_map_le
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans d)

/-- In terms of the geometric fixed-point count itself, this is the
only lower bound needed for a given affine model. -/
theorem prime_of_count [Finite k] [Finite E] (T : CoverGenerators k B)
    (bad : Polynomial k) (hb : bad≠0)
    (many : (((Module.finrank k E/2+1)*(Nat.card k)^(Module.finrank k E/2))+bad.natDegree)
      *T.degreeBound < Nat.card (TwistedPoint k E Ω B σ)) :
    ∃ (P : Polynomial k) (M : Ideal B), P.Monic ∧ Irreducible P ∧
      P.natDegree=Module.finrank k E ∧ ¬P∣bad ∧ M.IsPrime ∧
      M.comap (algebraMap (Polynomial k) B)=Ideal.span {P} ∧
      ∀ z : B, σ z-z^(Nat.card k^P.natDegree)∈M := by
  classical
  let : Finite (TwistedPoint k E Ω B σ) := Nat.finite_of_card_ne_zero (by omega)
  let := Fintype.ofFinite (TwistedPoint k E Ω B σ)
  apply prime_from_twisted_count (Ω:=Ω) (σ:=σ) (Finset.univ : Finset (TwistedPoint k E Ω B σ))
    T.degreeBound bad hb (T.fiber_bound _)
  simpa only [Finset.card_univ,←Nat.card_eq_fintype_card] using many

end CoverGenerators
end
end Fpt.Rosen
