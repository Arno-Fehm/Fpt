import Fpt.References.MilneConstant.ShaGenericFieldPoint
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.ResidueSequence

/-! Generic characters detect classes of finite cyclic étale torsors on a
smooth separated integral curve. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.EtaleTorsor
universe u
variable {k : Type u} [Field k] {C : Scheme.{u}} [IsIntegral C] [sep : C.IsSeparated]
  (π : C ⟶ Spec (.of k)) [smooth : SmoothOfRelativeDimension 1 π]
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F

include sep smooth in
/-- A zero generic character trivializes a global cyclic torsor: the fixed
generic geometric section descends, then extends at all closed points. -/
theorem class_zero_of_generic_character_zero {m : ℕ} [NeZero m]
    (T : EtaleTorsor (ULift.{u+1} (ZMod m)) C) (zero : ∀ σ, T.galoisCharacter (𝟙 C) σ = 0) :
    classH1 _ C ⟦T⟧ = 0 := by
  let j := 𝟙 C
  let t := T.genericFiberPoint j
  let a := Spec.map (CommRingCat.ofHom (algebraMap F Ω))
  have fixed (σ : Gal(Ω/F)) : Spec.map (CommRingCat.ofHom (σ:Ω →+* Ω)) ≫ t = t := by
    rw [T.specMap_comp_eq_comp_vadd_galoisCharacter j σ t (T.genericFiberPoint_comp j), zero]
    change t ≫ T.vadd 0 = t
    rw [T.zero_vadd, Category.comp_id]
  obtain ⟨b,hb⟩ := descend_fixed_scheme_point t fixed
  have : Epi a := field_extension_spec_epi (K:=F) (S:=Ω)
  have hj : FiniteEtale.genericPointLift j = C.fromSpecFunctionField := by
    simpa [j] using FiniteEtale.genericPointLift_comp j
  have hbπ : b ≫ T.π = C.fromSpecFunctionField := by
    apply (cancel_epi a).mp
    rw [← Category.assoc, hb]
    exact (T.genericFiberPoint_comp j).trans (congrArg (fun h => a ≫ h) hj)
  have : IsFinite T.π := T.isFinite
  obtain ⟨s,hs,_⟩ := ConstantMaps.existsUnique_section_of_generic π T.π b hbπ
  exact (classH1_eq_zero_iff T).2 ⟨s,hs.1⟩

end
end Fpt.MilneConstant.ShaTate
