import Fpt.References.MilneConstant.ShaGenericTorsorFaithful
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.AdditiveCharacters

/-! Generic evaluation faithfully realizes the additive finite cyclic cohomology of
a smooth integral curve. It commutes with the transition maps of the dyadic tower. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.EtaleTorsor AlgebraicGeometry.Scheme.FiniteEtale PreGaloisCategory
universe u
variable (C : Scheme.{u}) [IsIntegral C]
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F
abbrev cyclicHOne (m : ℕ) :=
  Sheaf.H ((constantSheaf C.smallEtaleTopology AddCommGrpCat.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} (ZMod m)))) 1

/-- Evaluate an étale cohomology class as its character on the generic Galois group. -/
def genericClassCharacter (m : ℕ) [NeZero m] : cyclicHOne C m →+ (Gal(Ω/F) → ZMod m) :=
  AddMonoidHom.mk' (fun x => ((classH1Equiv (ULift.{u+1} (ZMod m)) C).symm x).out.galoisCharacter (𝟙 C)) <| by
    intro x y
    let s := (Etale.genericGeometricPoint (C:=C) (𝟙 C) : Spec (.of Ω) ⟶ C)
    obtain ⟨G, _, _⟩ := exists_isFundamentalGroup s
    let τ : fiber (Etale.genericGeometricPoint (C:=C) (𝟙 C) : Spec (.of Ω) ⟶ C) ≅ fiber s := Iso.refl _
    funext σ
    change ((classH1Equiv (ULift.{u+1} (ZMod m)) C).symm (x+y)).out.galoisCharacter (𝟙 C) σ =
      ((classH1Equiv (ULift.{u+1} (ZMod m)) C).symm x).out.galoisCharacter (𝟙 C) σ +
      ((classH1Equiv (ULift.{u+1} (ZMod m)) C).symm y).out.galoisCharacter (𝟙 C) σ
    rw [galoisCharacter_eq_monodromy (𝟙 C) _ τ G, galoisCharacter_eq_monodromy (𝟙 C) _ τ G,
      galoisCharacter_eq_monodromy (𝟙 C) _ τ G, monodromy_out, monodromy_out, monodromy_out,
      sheafHEquivContinuousMonoidHom_add, ContinuousMonoidHom.mul_apply, toAdd_mul, ULift.add_down]

theorem genericClassCharacter_class (m : ℕ) [NeZero m] (T : EtaleTorsor (ULift.{u+1} (ZMod m)) C) :
    genericClassCharacter C m (classH1 _ C ⟦T⟧) = T.galoisCharacter (𝟙 C) := by
  apply galoisCharacter_eq_of_isIsomorphic
  exact classH1_eq_classH1_iff.1 (classH1_out _)

theorem genericClassCharacter_injective {k : Type u} [Field k] (π : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 π] [C.IsSeparated] (m : ℕ) [NeZero m] :
    Function.Injective (genericClassCharacter C m) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  let T := ((classH1Equiv (ULift.{u+1} (ZMod m)) C).symm x).out
  rw [← classH1_out x]
  exact class_zero_of_generic_character_zero π T (fun σ => congrFun hx σ)

/-- Generic evaluation of the coefficient reduction is pointwise reduction of
the generic character. -/
theorem genericClassCharacter_reduce (n : ℕ) (x : cyclicHOne C (2^(n+1))) (σ : Gal(Ω/F)) :
    genericClassCharacter C (2^n) (Sheaf.H.map (constantZModPowReduction C 2 n) 1 x) σ =
      ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) _ (genericClassCharacter C (2^(n+1)) x σ) := by
  let s := (Etale.genericGeometricPoint (C:=C) (𝟙 C) : Spec (.of Ω) ⟶ C)
  obtain ⟨G, _, _⟩ := exists_isFundamentalGroup s
  let τ : fiber (Etale.genericGeometricPoint (C:=C) (𝟙 C) : Spec (.of Ω) ⟶ C) ≅ fiber s := Iso.refl _
  change (((classH1Equiv _ _).symm _).out.galoisCharacter (𝟙 C) σ) =
    ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) _ (((classH1Equiv _ _).symm x).out.galoisCharacter (𝟙 C) σ)
  rw [galoisCharacter_eq_monodromy (𝟙 C) _ τ G, galoisCharacter_eq_monodromy (𝟙 C) _ τ G,
    monodromy_out, monodromy_out, sheafHEquivContinuousMonoidHom_map]
  rfl

end
end Fpt.MilneConstant.ShaTate
