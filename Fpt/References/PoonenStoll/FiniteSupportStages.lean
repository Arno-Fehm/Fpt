import Fpt.References.MilneTate.LocalHilbertFiniteStage
import Fpt.References.PoonenStoll.TorsorFunctions

/-! Continuous torsor-function cocycles involve only finitely many functions.
One finite Galois extension controls both arguments and fixes each of these
functions for the twisted action. -/
namespace Fpt.PoonenStoll
open Fpt.MilneTate.BrauerStage Connecting
noncomputable section
variable {K A : Type} [Field K] [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
  [IsTopologicalAddGroup A] [DistribMulAction Gal(SeparableClosure K/K) A]

/-- The same stage that controls the arguments already fixes the values.
This follows from the cocycle identity even for a non-normalized cocycle. -/
theorem exists_fixed_finite_stage
    (z : twoCocycles Gal(SeparableClosure K/K) A) :
    ∃ (E : Stage K) (u : Gal(E/K) → Gal(E/K) → A),
      (∀ g h, u (res E g) (res E h) = z.val (g,h)) ∧
      ∀ n : Gal(SeparableClosure K/K), res E n = 1 → ∀ g h, n • u g h = u g h := by
  have : Finite (Set.range z.val) := (isCompact_range z.val.continuous).finite_of_discrete.to_subtype
  let t (p : Gal(SeparableClosure K/K) × Gal(SeparableClosure K/K)) : Set.range z.val := ⟨_,p,rfl⟩
  obtain ⟨E,V,hv⟩ := GaloisCohomology.exists_finiteGalois_factor_continuous_pair t
    (z.val.continuous.subtype_mk _)
  let u (g h : Gal(E/K)) : A := (V g h).val
  have fac (g h : Gal(SeparableClosure K/K)) : u (res E g) (res E h) = z.val (g,h) :=
    congrArg Subtype.val (hv g h)
  refine ⟨E,u,fac,?_⟩
  intro n hn g h
  obtain ⟨g,rfl⟩ := res_surjective E g
  obtain ⟨h,rfl⟩ := res_surjective E h
  have en := z.property n g h
  have e1 := z.property 1 g h
  simp only [← fac,map_mul,hn,map_one,one_mul,one_smul] at en e1
  exact add_right_cancel (en.symm.trans e1)

end
end Fpt.PoonenStoll
