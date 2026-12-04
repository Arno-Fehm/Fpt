import Fpt.References.MilneConstant.AbsoluteSha
import Fpt.References.MilneConstant.PrimaryRestrictionLocal
import Fpt.References.MilneConstant.ConstantDescent
import Fpt.References.MilneConstant.RestrictedTateSplitting

/-! Identification of the restricted two-primary classes with a subgroup
of the absolute Tate–Shafarevich group of the constant elliptic curve over
the chosen splitting field. -/
namespace Fpt.MilneConstant
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3]
variable (L : FiniteGaloisIntermediateField (RatFunc k) (SeparableClosure (RatFunc k)))
    [Algebra k L] [IsScalarTower k (RatFunc k) L]
variable (a b : RatFunc k) (C : WeierstrassCurve.VariableChange L)
    (constant : C • (shortModel a b).map (algebraMap (RatFunc k) L) = constantModel L)

private def transportSubgroup {G U V : Type*} [AddCommGroup G] [AddCommGroup U]
    [AddCommGroup V] {P Q : AddSubgroup G} (h : P ≤ Q) (e : Q ≃+ U) (f : U ≃+ V) :
    {j : P →+ V // Function.Injective j} :=
  ⟨f.toAddMonoidHom.comp (e.toAddMonoidHom.comp (AddSubgroup.inclusion h)),
    f.injective.comp (e.injective.comp (AddSubgroup.inclusion_injective h))⟩

private def constantEmbeddingData (C : WeierstrassCurve.VariableChange L)
    (constant : C • (shortModel a b).map (algebraMap (RatFunc k) L) = constantModel L) :
    {j : (primaryRestriction (k := k) a b L).range →+ absoluteSha k (constantModel L) // Function.Injective j} :=
  transportSubgroup (G := continuousHOne L.fixingSubgroup (Points (shortModel a b) (SeparableClosure (RatFunc k)))) (P := (primaryRestriction (k := k) a b L).range)
    (Q := locallyTrivialUpstairs (k := k) a b L) (U := ↥(locallyTrivialUpstairs (k := k) 1 0 L))
    (V := ↥(absoluteSha k (constantModel L))) (primaryRestriction_range_le_local (k := k) L a b)
    (constantLocalKernelEquiv (k := k) L a b C constant) (constantKernelEquivSha (k := k) L)

/-- Inclusion of the actual restricted classes in the constant curve's
absolute Sha. The codomain uses all the places of the splitting field. -/
abbrev primaryRestrictionConstantEmbedding (C : WeierstrassCurve.VariableChange L)
    (constant : C • (shortModel a b).map (algebraMap (RatFunc k) L) = constantModel L) :
    (primaryRestriction (k := k) a b L).range →+ absoluteSha k (constantModel L) :=
  (constantEmbeddingData (k := k) L a b C constant).val

abbrev primaryRestrictionConstantEmbedding_injective :=
  (constantEmbeddingData (k := k) L a b C constant).property

private theorem subsingleton_tate_range_iff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (j : A →+ B) (hj : Function.Injective j) :
    Subsingleton (tateModule 2 A) ↔ Subsingleton (tateModule 2 j.range) := by
  let e := tateModule.congr (ℓ:=2) (AddMonoidHom.ofInjective hj)
  exact ⟨fun h => ⟨fun x y => e.symm.injective (h.elim (e.symm x) (e.symm y))⟩,
    fun h => ⟨fun x y => e.injective (h.elim (e x) (e y))⟩⟩

/-- This smaller group of arithmetic classes suffices in the finiteness
criterion even if the rest of the constant curve's Tate module is unknown. -/
theorem finite_primarySha_iff_constant_image_tate (ha : a ≠ 0) [Finite (selmerGroup a b ha)] :
    Finite (primarySha a b) ↔
      Subsingleton (tateModule 2 (primaryRestrictionConstantEmbedding (k := k) L a b C constant).range) :=
  (finite_primarySha_iff_subsingleton_restricted_tate a b ha L).trans
    (subsingleton_tate_range_iff (primaryRestrictionConstantEmbedding (k := k) L a b C constant)
      (primaryRestrictionConstantEmbedding_injective (k := k) L a b C constant))

theorem subsingleton_tate_of_injective {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (j : A →+ B) (hj : Function.Injective j) (vanish : Subsingleton (tateModule 2 B)) :
    Subsingleton (tateModule 2 A) := by
  have inj := injective_tate_of_bounded_kernel j (m := 1) Nat.zero_lt_one
    (fun x hx => by
      have h := hj (hx.trans j.map_zero.symm)
      simp [h])
  exact ⟨fun x y => inj (vanish.elim _ _)⟩

include constant in
/-- In particular, vanishing on the whole constant curve suffices for
the restricted two-primary condition on this twist. -/
theorem hasPrimaryTateSplitting_of_constant_tate
    (vanish : Subsingleton (tateModule 2 (absoluteSha k (constantModel L)))) :
    HasPrimaryTateSplitting a b :=
  ⟨L,⟨C,constant⟩,subsingleton_tate_of_injective
    (primaryRestrictionConstantEmbedding (k := k) L a b C constant)
    (primaryRestrictionConstantEmbedding_injective (k := k) L a b C constant) vanish⟩

end
end Fpt.MilneConstant

