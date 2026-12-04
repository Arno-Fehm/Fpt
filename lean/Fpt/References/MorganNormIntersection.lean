import Fpt.Section03.General.ContinuousKummer
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-! The local intersection formula of Morgan, Lemma 2.1.2. On a
two-torsion-valued cocycle the two Kummer conditions are tested with
the original and the quadratic-twist actions. Their common preimage
consists precisely of the Kummer cocycles of norms. -/
namespace Fpt.Morgan
noncomputable section

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- The original Kummer condition on a lift of a cohomology class. -/
def isCoboundary (z : G → A) : Prop := ∃ p : A, ∀ g : G, z g = g • p-p

/-- The Kummer condition for the twist by the character with kernel H. -/
def twistedBoundary (H : Subgroup G) (z : G → A) : Prop :=
  ∃ q : A, ∀ g : G, (g ∈ H → z g = g • q-q) ∧ (g ∉ H → z g = -(g • q)-q)

/-- For a quadratic extension, the norm of an H-fixed point r is r+τr.
The coset condition says τ represents the unique nontrivial coset. -/
theorem intersection_is_norm (H : Subgroup G) (index : H.index = 2) (τ : G) (hτ : τ ∉ H)
    (z : G → A)
    (htwo : ∀ g, (2:ℕ) • z g = 0) :
    isCoboundary z ∧ twistedBoundary H z ↔
      ∃ r p : A, (∀ h : H, h.val • r = r) ∧ r+τ • r = 2 • p ∧ ∀ g : G, z g=g • p-p := by
  have hz (g : G) : z g+z g=0 := by simpa only [two_nsmul] using htwo g
  constructor
  · rintro ⟨⟨p,hp⟩,q,hq⟩
    refine ⟨p+q,p,?_,?_,hp⟩
    · intro h
      have e₁ := hp h.val
      have e₂ := (hq h.val).1 h.property
      have zero := hz h.val
      rw [smul_add]
      abel_nf at e₁ e₂ zero ⊢
      grind
    · have e₁ := hp τ
      have e₂ := (hq τ).2 hτ
      rw [smul_add,two_nsmul]
      abel_nf at e₁ e₂ ⊢
      grind
  · rintro ⟨r,p,hfix,hnorm,hp⟩
    refine ⟨⟨p,hp⟩,r-p,fun g => ⟨?_,?_⟩⟩
    · intro hg
      rw [smul_sub,hfix ⟨g,hg⟩]
      have e := hp g
      have zero := hz g
      abel_nf at e zero ⊢
      grind
    · intro hg
      have hr : g • r=τ • r := by
        let h : H := ⟨τ⁻¹*g,(Subgroup.mul_mem_iff_of_index_two index).mpr (by simp [hτ,hg])⟩
        have he : τ*h.val=g := by simp [h]
        rw [← he,mul_smul,hfix h]
      rw [smul_sub,hr]
      rw [two_nsmul] at hnorm
      have e := hp g
      abel_nf at hnorm e ⊢
      grind

/-- The equation testing the Kummer condition is exactly the range of the
standard connecting homomorphism in continuous H¹. -/
theorem kummer_iff_boundary [TopologicalSpace G] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [ContinuousSMul G A] (twice : Function.Surjective (nsmulAddMonoidHom (α:=A) 2))
    (z : Kummer.torsionTwo (Kummer.cocycles G A)) :
    QuotientAddGroup.mk' _ z ∈ (Kummer.delta (Kummer.coboundary G A) twice).range ↔ isCoboundary z.val.val := by
  rw [Kummer.delta_range,AddMonoidHom.mem_ker,Kummer.forget_mk]
  constructor
  · intro h
    obtain ⟨p,hp⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
    exact ⟨p,fun g => (congrFun (congrArg Subtype.val hp) g).symm⟩
  · rintro ⟨p,hp⟩
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨p,Subtype.ext (funext fun g => (hp g).symm)⟩

/-- Norms in the totally ramified, good reduction case. The reduction of
a norm doubles the residue point. Its difference with any doubled lift
is a formal-group point, where doubling is surjective. -/
theorem norm_image_eq_doubles {M N R : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup R]
    (norm : M →+ N) (incl : N →+ M) (red : N →+ R) (red' : M →+ R)
    (red_onto : Function.Surjective red) (reduce_norm : ∀ x, red (norm x)=2 • red' x)
    (norm_incl : ∀ y, norm (incl y)=2 • y)
    (formal_double : ∀ y ∈ red.ker, ∃ t ∈ red.ker, 2 • t=y) :
    norm.range = (nsmulAddMonoidHom (α:=N) 2).range := by
  ext n
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := red_onto (red' x)
    have hk : norm x-2 • y ∈ red.ker := by
      change red (norm x - 2 • y)=0
      rw [map_sub,map_nsmul,reduce_norm,hy,sub_self]
    obtain ⟨t,_,ht⟩ := formal_double _ hk
    exact ⟨t+y,by change 2 • (t+y)=norm x; rw [nsmul_add,ht,sub_add_cancel]⟩
  · rintro ⟨y,rfl⟩
    exact ⟨incl y,norm_incl y⟩

end
end Fpt.Morgan
