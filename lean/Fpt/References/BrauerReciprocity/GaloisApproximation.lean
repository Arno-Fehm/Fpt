import Fpt.References.MilneTate.LocalHilbertStageColimit

/-! On a finite Galois stage, fixing the intersection with an
intermediate field gives exactly the restrictions of the automorphisms
fixing that field. This allows a coboundary over the geometric constant
field to be tested over a finite extension of the constants. -/
namespace Fpt.BrauerReciprocity
open Fpt.MilneTate.BrauerStage IntermediateField
noncomputable section
variable {K : Type} [Field K]
local notation "S" => SeparableClosure K
local notation "G" => Gal(SeparableClosure K/K)

theorem exists_agree_on_stage (A : IntermediateField K S) (J : Stage K) (g : G)
    (fixes : ∀ a ∈ A ⊓ J.toIntermediateField, g a = a) :
    ∃ h ∈ A.fixingSubgroup, res J h = res J g := by
  let r := AlgEquiv.restrictNormalHom (F:=K) (K₁:=S) J.toIntermediateField
  change r g ∈ Subgroup.map r A.fixingSubgroup
  rw [← IntermediateField.fixingSubgroup_fixedField (A.fixingSubgroup.map r)]
  apply (mem_fixingSubgroup_iff Gal(J/K)).mpr
  intro y hy
  apply Subtype.val_injective
  have e := InfiniteGalois.restrict_fixedField A.fixingSubgroup J.toIntermediateField
  rw [InfiniteGalois.fixedField_fixingSubgroup] at e
  have inside : (y : S) ∈ A ⊓ J.toIntermediateField := e ▸ (IntermediateField.mem_lift y).mpr hy
  exact (g.restrictNormal_commutes J y).trans (fixes _ inside)

theorem agree_on_stage_of_fixing (A B : IntermediateField K S) (J : Stage K)
    (contains : A ⊓ J.toIntermediateField ≤ B) (g : G) (hg : g ∈ B.fixingSubgroup) :
    ∃ h ∈ A.fixingSubgroup, res J h = res J g :=
  exists_agree_on_stage A J g (fun a ha => (mem_fixingSubgroup_iff G).mp hg a (contains ha))

end
end Fpt.BrauerReciprocity
