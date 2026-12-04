import Fpt.Section03.General.AffineNormalStructure
import Fpt.Section03.General.LocalThreeAction
import Fpt.Section03.General.OpenGaloisQuotient
import Fpt.Section03.General.LocalGalois

/-! A continuous affine cocycle on the characteristic-three completion
is a coboundary if the three nonzero two-torsion points form a single
Galois orbit. A nonprincipal cocycle would give a finite Galois extension
with the forbidden affine Galois group. -/
namespace Fpt.JointImage
noncomputable section
variable {Γ V : Type*} [Group Γ] [AddCommGroup V] [DistribMulAction Γ V]

private theorem surj_of_nonprincipal (E : LocalThreeAction Γ V)
    (two : ∀ x : V, (2:ℕ) • x=0) {G : Type*} [Group G]
    (ρ : G →* Γ) (hr : Function.Surjective ρ) (c : G → V) (hc : Crossed ρ c)
    (hn : ¬Principal ρ c) : Function.Surjective (affineHom ρ c hc) := by
  obtain ⟨w,hw,hnw⟩ : ∃ w ∈ ρ.ker, c w≠0 := by
    by_contra! h
    exact hn (principal_of_vanishes_on_kernel ρ hr (E.hOne two) c hc h)
  have c0 : c 1=0 := by have h := hc 1 1; simpa using h.symm
  have all_coordinates (v : V) : ∃ h ∈ ρ.ker, c h=v := by
    by_cases vz : v=0
    · exact ⟨1,ρ.ker.one_mem,c0.trans vz.symm⟩
    obtain ⟨σ,hs⟩ := E.supports_orbit (c w) v hnw vz
    obtain ⟨g,rfl⟩ := hr σ
    have h1 : ρ w=1 := hw
    have hi : c g + ρ g • c g⁻¹=0 := by rw [←hc,mul_inv_cancel,c0]
    refine ⟨g*w*g⁻¹,by simp [MonoidHom.mem_ker,h1],?_⟩
    rw [hc,hc,map_mul,h1,mul_one,add_right_comm,hi,zero_add,hs]
  rintro ⟨z,σ⟩
  obtain ⟨g,rfl⟩ := hr σ
  obtain ⟨h,hh,hh'⟩ := all_coordinates (z.toAdd-c g)
  have h1 : ρ h=1 := hh
  refine ⟨h*g,SemidirectProduct.ext ?_ (by simp [h1,affineHom])⟩
  change Multiplicative.ofAdd (c (h*g))=z
  rw [hc,h1,one_smul,hh',sub_add_cancel,ofAdd_toAdd]

private theorem normal_image_trivial {D H : Type*} [Group D] [Group H] (e : D ≃* H)
    (N : Subgroup H) (hj : N.map e.symm.toMonoidHom=⊥) : N=⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  have mem : e.symm x ∈ N.map e.symm.toMonoidHom := ⟨x,hx,rfl⟩
  rw [hj,Subgroup.mem_bot] at mem
  exact Subgroup.mem_bot.mpr (e.symm.injective (mem.trans (map_one e.symm).symm))

open Fpt.CompletedPlace in
/-- Vanishing over the actual completed function field, using finite
extensions of that field and the Krull topology. The transitive local
splitting-field action is sufficient, including when its image is C₃. -/
theorem local_principal {k : Type} [Field k] [Finite k] [CharP k 3] (ν : FinitePlace k)
    {L : Type*} [Field L] [Algebra (FieldAt (some ν : Place k)) L]
    [IsGalois (FieldAt (some ν : Place k)) L] [TopologicalSpace V] [DiscreteTopology V]
    (E : LocalThreeAction Γ V) (two : ∀ x : V, (2:ℕ) • x=0)
    (ρ : (L ≃ₐ[FieldAt (some ν : Place k)] L) →* Γ) (hr : Function.Surjective ρ)
    (hopen : IsOpen (ρ.ker : Set (L ≃ₐ[FieldAt (some ν : Place k)] L)))
    (c : (L ≃ₐ[FieldAt (some ν : Place k)] L) → V) (hcont : Continuous c) (hc : Crossed ρ c) :
    Principal ρ c := by
  classical
  by_contra hn
  let K := FieldAt (some ν : Place k)
  let f := affineHom ρ c hc
  have surj := surj_of_nonprincipal E two ρ hr c hc hn
  have equality : (f.ker : Set (L ≃ₐ[K] L))=c ⁻¹' {0} ∩ (ρ.ker : Set (L ≃ₐ[K] L)) := by
    ext g
    change (f g=1) ↔ (c g=0 ∧ ρ g=1)
    constructor
    · intro h
      have a := congrArg (fun z : AffineGroup Γ V => z.left.toAdd) h
      exact ⟨a,congrArg SemidirectProduct.right h⟩
    · rintro ⟨h1,h2⟩
      exact SemidirectProduct.ext (congrArg Multiplicative.ofAdd h1) h2
  have fo : IsOpen (f.ker : Set (L ≃ₐ[K] L)) := equality ▸ ((isOpen_discrete _).preimage hcont).inter hopen
  obtain ⟨M,hfin,hgal,eM,_⟩ := Fpt.Kummer.open_galois_image f fo
  let er : f.range ≃* AffineGroup Γ V := MulEquiv.ofBijective f.range.subtype
    ⟨Subtype.val_injective,fun v => ⟨⟨v,surj v⟩,rfl⟩⟩
  let e := er.symm.trans eM
  let : Finite Γ := Finite.of_injective E.linear E.faithful
  have hodd (N : Subgroup (M ≃ₐ[K] M)) (hN : N.Normal) (h : Odd (Nat.card N)) : N=⊥ := by
    let s := e.symm.subgroupMap N
    apply normal_image_trivial e N
    apply odd_normal_trivial E.labels E.faithful_action E.supports_orbit _
      (Subgroup.Normal.map hN _ e.symm.surjective)
    have eq : Nat.card N = Nat.card (N.map e.symm.toMonoidHom) := Nat.card_congr s.toEquiv
    exact eq ▸ h
  have hcyc (N : Subgroup (M ≃ₐ[K] M)) (hN : N.Normal) (h : IsCyclic N) : N=⊥ := by
    let s := e.symm.subgroupMap N
    apply normal_image_trivial e N
    exact cyclic_normal_trivial E.labels two E.faithful_action E.supports_orbit _
      (Subgroup.Normal.map hN _ e.symm.surjective) (isCyclic_of_surjective s s.surjective)
  have commute := local_galois_obstruction ν M hodd hcyc
  let a := E.labels.symm 0
  let b := E.labels.symm 1
  obtain ⟨g,hg⟩ := E.supports_orbit a.val b.val a.property b.property
  have move : g • a.val≠a.val := by
    rw [hg]
    intro h
    have he : b=a := Subtype.ext h
    have idx := congrArg E.labels he
    simp [a,b] at idx
  apply affine_not_commutative g a.val move
  intro x y
  apply e.injective
  simpa only [map_mul] using commute (e x) (e y)

end
end Fpt.JointImage
