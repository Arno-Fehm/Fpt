import Fpt.References.MilneTate.KummerIndexGroup
import Mathlib.Data.Nat.Factorization.Basic

/-! The finite-index condition descends along arbitrary actions on the group.
The subgroup used for descent is the image of a power of two, so all
automorphisms preserve it even if the original subgroup depends on a model. -/
namespace Fpt.MilneTate
noncomputable section
open Fpt.Kummer
variable {A : Type*} [AddCommGroup A]

private theorem mem_power_of_double_onto (U : AddSubgroup A)
    (onto : Function.Surjective (nsmulAddMonoidHom (α:=U) 2)) (r : ℕ) :
    U ≤ (nsmulAddMonoidHom (α:=A) (2^r)).range := by
  intro x hx
  induction r generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ r ih =>
    obtain ⟨y,hy⟩ := onto ⟨x,hx⟩
    obtain ⟨z,hz⟩ := ih y.property
    exact ⟨z,by
      change (2^(r+1)) • z = x
      rw [pow_succ',mul_smul,show 2^r • z = y.val from hz]
      exact congrArg Subtype.val hy⟩

/-- The image of a sufficiently large power of two is characteristic,
has finite index, and has bijective doubling. -/
theorem HasFiniteTwoIndex.exists_power (h : HasFiniteTwoIndex A) :
    ∃ r : ℕ, let V := (nsmulAddMonoidHom (α:=A) (2^r)).range
      Finite (A ⧸ V) ∧ Function.Bijective (nsmulAddMonoidHom (α:=V) 2) := by
  classical
  obtain ⟨U,fin,b⟩ := h
  obtain ⟨r,m,⟨d,hd⟩,hm⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.card_pos (α:=A ⧸ U)).ne'
  let V := (nsmulAddMonoidHom (α:=A) (2^r)).range
  have leUV : U ≤ V := mem_power_of_double_onto U b.surjective r
  have mU (x : V) : m • x.val ∈ U := by
    obtain ⟨z,hz⟩ := x.property
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change (QuotientAddGroup.mk' U) (m • x.val) = 0
    rw [← (show 2^r • z = x.val from hz),map_nsmul,map_nsmul,← mul_smul,mul_comm m,← hm]
    exact card_nsmul_eq_zero'
  refine ⟨r,?_,?_⟩
  · let : U.FiniteIndex := AddSubgroup.finiteIndex_iff_finite_quotient.mpr fin
    exact AddSubgroup.finiteIndex_iff_finite_quotient.mp (AddSubgroup.finiteIndex_of_le leUV)
  · constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      have h2 : 2 • x.val = 0 := congrArg Subtype.val hx
      have mxeq : m • x.val = x.val := by
        rw [hd,add_nsmul,one_nsmul,mul_comm 2,mul_smul,h2,nsmul_zero,zero_add]
      have xu : x.val ∈ U := mxeq ▸ mU x
      have he : (nsmulAddMonoidHom 2) (⟨x.val,xu⟩ : U) = (nsmulAddMonoidHom 2) 0 :=
        Subtype.ext (by simpa using h2)
      exact Subtype.ext (congrArg (fun y : U => y.val) (b.injective he))
    · intro x
      obtain ⟨z,hz⟩ := b.surjective ⟨m • x.val,mU x⟩
      have he : 2 • z.val = m • x.val := congrArg Subtype.val hz
      refine ⟨⟨z.val - d • x.val,V.sub_mem (leUV z.property) (V.nsmul_mem x.property _)⟩,?_⟩
      apply Subtype.ext
      change 2 • (z.val - d • x.val) = x.val
      rw [nsmul_sub,he,hd,add_nsmul,one_nsmul,mul_smul]
      abel

/-- Invariants inherit the finite-index condition, since a half in a
characteristic subgroup on which doubling is bijective is itself fixed. -/
theorem HasFiniteTwoIndex.fixed {G : Type*} [Group G] [TopologicalSpace G]
    [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]
    (h : HasFiniteTwoIndex A) : HasFiniteTwoIndex (coboundary G A).ker := by
  obtain ⟨r,fin,b⟩ := h.exists_power
  let V := (nsmulAddMonoidHom (α:=A) (2^r)).range
  let X := (coboundary G A).ker
  let f := (QuotientAddGroup.mk' V).comp X.subtype
  refine ⟨f.ker,Finite.of_injective _ (QuotientAddGroup.quotientKerEquivRange f).injective,?_⟩
  have memV (x : X) : x ∈ f.ker ↔ x.val ∈ V := QuotientAddGroup.eq_zero_iff x.val
  have stable (g : G) (y : V) : g • y.val ∈ V := by
    obtain ⟨z,hz⟩ := y.property
    exact ⟨g • z,by change 2^r • (g • z) = g • y.val
                    rw [smul_comm,show 2^r • z = y.val from hz]⟩
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have h2 : 2 • x.val.val = 0 := congrArg (fun y : f.ker => y.val.val) hx
    have e : (nsmulAddMonoidHom 2) (⟨x.val.val,(memV _).mp x.property⟩ : V) =
        (nsmulAddMonoidHom 2) 0 := Subtype.ext (by simpa using h2)
    exact Subtype.ext (Subtype.ext (congrArg (fun y : V => y.val) (b.injective e)))
  · intro x
    obtain ⟨y,hy⟩ := b.surjective ⟨x.val.val,(memV _).mp x.property⟩
    have he : 2 • y.val = x.val.val := congrArg Subtype.val hy
    have fix : y.val ∈ X := by
      apply (fixed_iff G A _).mpr
      intro g
      have e : (nsmulAddMonoidHom 2) (⟨g • y.val,stable g y⟩ : V) =
          (nsmulAddMonoidHom 2) y := by
        apply Subtype.ext
        change 2 • (g • y.val) = 2 • y.val
        rw [smul_comm,he,(fixed_iff G A _).mp x.val.property g]
      exact congrArg Subtype.val (b.injective e)
    exact ⟨⟨⟨y.val,fix⟩,(memV _).mpr y.property⟩,Subtype.ext (Subtype.ext he)⟩

end
end Fpt.MilneTate
