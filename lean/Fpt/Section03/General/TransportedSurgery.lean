import Fpt.Section03.General.SelmerSurgery
import Mathlib.SetTheory.Cardinal.Finite

/-! Comparing two Selmer groups whose coefficient modules are identified
by a twist. All comparisons below take place in the native group of the
old curve. The abstract reciprocity law is needed only for that curve. -/
namespace Fpt.Selmer
noncomputable section
variable {k I C D : Type*} [Field k] [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D]
  {H J : I → Type*} [∀ v, AddCommGroup (H v)] [∀ v, Module k (H v)]
  [∀ v, AddCommGroup (J v)] [∀ v, Module k (J v)]

def pullConditions (e : ∀ v, H v ≃ₗ[k] J v) (W' : ∀ v, Submodule k (J v)) :
    ∀ v, Submodule k (H v) := fun v => (W' v).comap (e v).toLinearMap

variable (l : ∀ v, C →ₗ[k] H v) (l' : ∀ v, D →ₗ[k] J v)
  (e : C ≃ₗ[k] D) (ev : ∀ v, H v ≃ₗ[k] J v)
  (comm : ∀ v x, l' v (e x)=ev v (l v x))
  (W : ∀ v, Submodule k (H v)) (W' : ∀ v, Submodule k (J v))

include comm in
theorem transported_mem (x : C) :
    e x ∈ group l' W' ↔ x ∈ group l (pullConditions ev W') := by
  simp only [mem_group,pullConditions,Submodule.mem_comap,LinearEquiv.coe_coe,comm]

/-- The actual new Selmer group is isomorphic to the intersection of
its transported local conditions inside the old global coefficient space. -/
def groupTransport : group l (pullConditions ev W') ≃ group l' W' where
  toFun x := ⟨e x.val,(transported_mem l l' e ev comm W' x.val).mpr x.property⟩
  invFun y := ⟨e.symm y.val,(transported_mem l l' e ev comm W' _).mp (by simpa using y.property)⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)

include comm in
/-- At the inactive curve all the transported local conditions agree. -/
theorem unchanged_card (same : ∀ v, pullConditions ev W' v=W v) (x : C) (hx : x∈group l W) :
    e x∈group l' W' ∧ Nat.card (group l' W')=Nat.card (group l W) := by
  have he := funext same
  constructor
  · exact (transported_mem l l' e ev comm W' x).mpr (he.symm ▸ hx)
  · rw [←Nat.card_congr (groupTransport l l' e ev comm W'),he]

private theorem covers_two {U V : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
    (S : Submodule k U) (f : U →ₗ[k] V) (T : Submodule k V) (hT : Nat.card T=2)
    (b : U) (hb : b∈S) (hb' : f b∈T) (hn : f b≠0) : T≤S.map f := by
  obtain ⟨u,_,unique⟩ := (Nat.card_eq_two_iff' (0:T)).mp hT
  intro z hz
  by_cases h : z=0
  · exact h ▸ (S.map f).zero_mem
  have he : (⟨f b,hb'⟩:T)=⟨z,hz⟩ := (unique _ (fun ee => hn (congrArg Subtype.val ee))).trans
    (unique _ (fun ee => h (congrArg Subtype.val ee))).symm
  exact ⟨b,hb,congrArg Subtype.val he⟩

include comm in
/-- A transverse prime removes the chosen independent class and
strictly reduces cardinality, while the marked class stays in Selmer. -/
theorem decreases_card {v : I} (B : ∀ v, H v →ₗ[k] H v →ₗ[k] k)
    (recip : Reciprocity l B) (lag : ∀ w y, (∀ z∈W w, B w y z=0) ↔ y∈W w)
    (away : ∀ w≠v, pullConditions ev W' w=W w)
    (transverse : Disjoint (W v) (pullConditions ev W' v)) (size : Nat.card (W v)=2)
    (x b : C) (hx : x∈group l W) (hb : b∈group l W) (hxv : l v x=0) (hbv : l v b≠0)
    [Finite (group l W)] :
    e x∈group l' W' ∧ Nat.card (group l' W')<Nat.card (group l W) := by
  let S := group l W
  let N := group l (pullConditions ev W')
  have he : N=S ⊓ (l v).ker :=
    surgery recip away lag transverse (covers_two S (l v) (W v) size b hb ((mem_group.mp hb) v) hbv)
  constructor
  · apply (transported_mem l l' e ev comm W' x).mpr
    change x∈N
    rw [he]
    exact ⟨hx,hxv⟩
  · rw [←Nat.card_congr (groupTransport l l' e ev comm W')]
    have hle : N ≤ S := he.symm ▸ (inf_le_left (b:=(l v).ker))
    let incl := Submodule.inclusion hle
    have inj : Function.Injective incl := Submodule.inclusion_injective hle
    let := Finite.of_injective incl inj
    let := Fintype.ofFinite N
    let := Fintype.ofFinite S
    change Nat.card N<Nat.card S
    simp only [Nat.card_eq_fintype_card]
    apply Fintype.card_lt_of_injective_not_surjective incl inj
    intro onto
    obtain ⟨y,hy⟩ := onto (⟨b,hb⟩ : S)
    have eq : y.val=b := congrArg Subtype.val hy
    have hm : y.val∈S ⊓ (l v).ker := he ▸ y.property
    exact hbv (eq ▸ hm.2)

end
end Fpt.Selmer
