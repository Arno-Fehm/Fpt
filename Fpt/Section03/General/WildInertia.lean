import Fpt.Section03.General.NormalSubgroupCohomology
import Mathlib.Algebra.Group.Action.End
import Mathlib.Topology.Algebra.MulAction

/-! The wild-inertia H¹ argument for the characteristic-three special
place. Every continuous affine two-torsion cocycle factors through a
finite permutation group with open kernel. Averaging its odd-order
inertia image kills the local cohomology class. -/
namespace Fpt.Kummer
noncomputable section
variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

def affineAction (c : G → A) (coc : ∀ g h, c (g*h) = c g+g • c h) : G →* Equiv.Perm A where
  toFun g :=
    { toFun := fun a => c g+g • a
      invFun := fun a => g⁻¹ • (a-c g)
      left_inv := by intro a; simp
      right_inv := by intro a; simp }
  map_one' := by
    have h := coc 1 1
    have hz : c 1=0 := by simpa using h.symm
    ext a
    simp [hz]
  map_mul' g h := by
    ext a
    change c (g*h)+(g*h) • a = c g+g • (c h+h • a)
    rw [coc,mul_smul,smul_add,add_assoc]

theorem affineAction_ker_open [TopologicalSpace G] [TopologicalSpace A] [DiscreteTopology A]
    [IsTopologicalAddGroup A] [ContinuousSMul G A] [Finite A] (P : Subgroup G)
    (c : G → A) (coc : ∀ g h, c (g*h)=c g+g • c h) (hc : Continuous c) :
    IsOpen ((((affineAction c coc).domRestrict P).ker : Subgroup P) : Set P) := by
  have he : ((((affineAction c coc).domRestrict P).ker : Subgroup P) : Set P) =
      ⋂ a : A, ((fun h : P => c h.val+h.val • a) ⁻¹' {a}) := by
    ext h
    simp only [Set.mem_iInter,Set.mem_preimage,Set.mem_singleton_iff]
    change (affineAction c coc h.val = 1) ↔ ∀ a, c h.val+h.val • a=a
    exact ⟨fun h a => DFunLike.congr_fun h a,fun h => Equiv.ext h⟩
  rw [he]
  apply isOpen_iInter_of_finite
  intro a
  exact (isOpen_discrete ({a} : Set A)).preimage ((hc.comp continuous_subtype_val).add
    (continuous_subtype_val.smul continuous_const))

/-- For a pro-three inertia group every finite quotient with open kernel
has odd order. This formulation also works for all pro-odd inertia groups. -/
theorem vanishing_of_pro_odd [TopologicalSpace G] [TopologicalSpace A] [DiscreteTopology A]
    [IsTopologicalAddGroup A] [ContinuousSMul G A] [Finite A] (P : Subgroup G) [P.Normal]
    (oddImage : ∀ f : P →* Equiv.Perm A, IsOpen ((f.ker : Subgroup P) : Set P) → Odd (Nat.card f.range))
    (two : ∀ a : A, (2:ℕ) • a=0) (noFixed : ∀ a : A, (∀ h : P, h.val • a=a) → a=0) :
    Subsingleton (continuousHOne G A) := by
  classical
  have principal (c : cocycles G A) : c ∈ (coboundary G A).range := by
    let f := (affineAction c.val c.property.2).domRestrict P
    let := Fintype.ofFinite f.range
    have odd := oddImage f (affineAction_ker_open P c.val c.property.2 c.property.1)
    let a := ∑ s : f.range, s.val 0
    have card_smul (x : A) : Fintype.card f.range • x = x := by
      obtain ⟨m,hm⟩ := odd
      rw [←Nat.card_eq_fintype_card,hm,add_nsmul,one_nsmul,mul_nsmul,two,nsmul_zero,zero_add]
    have fixed (h : P) : c.val h.val+h.val • a=a := by
      let r : f.range := ⟨f h,⟨h,rfl⟩⟩
      have he := Equiv.sum_comp (Equiv.mulLeft r) (fun s : f.range => s.val 0)
      change (∑ s : f.range, (c.val h.val+h.val • s.val 0))=a at he
      simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        card_smul,←Finset.smul_sum] using he
    obtain ⟨x,hx⟩ := coboundary_of_affine_fixed P noFixed c.val c.property.2 a fixed
    exact ⟨x,Subtype.ext <| funext fun g => (hx g).symm⟩
  have zero (x : continuousHOne G A) : x=0 := by
    obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
    exact (QuotientAddGroup.eq_zero_iff c).mpr (principal c)
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end
end Fpt.Kummer
