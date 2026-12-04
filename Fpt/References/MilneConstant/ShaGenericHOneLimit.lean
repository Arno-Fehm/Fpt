import Fpt.References.MilneConstant.ShaGenericHOneCharacter

/-! Compatible unramified generic characters give integral cohomology classes,
with no choices of compatible representatives or compatible roots required. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.EtaleTorsor
universe u v
variable {k : Type u} [Field k] (C : Scheme.{u}) [IsIntegral C] [sep : C.IsSeparated]
  (π : C ⟶ Spec (.of k)) [smooth : SmoothOfRelativeDimension 1 π]
  {U : Type v} [AddCommGroup U]
local notation "F" => C.functionField
local notation "Ω" => SeparableClosure F

include sep smooth in
/-- Assemble a family of arithmetic characters realized by global torsors into
an additive integral cohomology class; equality and addition can both be checked
on the full generic Galois group. -/
theorem exists_hOneLimit_of_generic_characters
    (χ : (n : ℕ) → U →+ (Gal(Ω/F) → ZMod (2^n)))
    (represented : ∀ n u, ∃ T : EtaleTorsor (ULift.{u+1} (ZMod (2^n))) C,
      T.galoisCharacter (𝟙 C) = χ n u)
    (compatible : ∀ n u σ, ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) _ (χ (n+1) u σ) = χ n u σ) :
    ∃ H : U →+ sheafHOneLimit C 2, ∀ u n, genericClassCharacter C (2^n) ((H u).1 n) = χ n u := by
  choose T hT using represented
  let a := fun n (u : U) => classH1 _ C ⟦T n u⟧
  have ha (n : ℕ) (u : U) : genericClassCharacter C (2^n) (a n u) = χ n u :=
    (genericClassCharacter_class C _ (T n u)).trans (hT n u)
  let h (u : U) : sheafHOneLimit C 2 := ⟨fun n => a n u, fun n => by
    apply genericClassCharacter_injective C π (2^n)
    funext σ
    exact (genericClassCharacter_reduce C n _ σ).trans
      ((congrArg (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ n)) (ZMod (2^n)))
        (congrFun (ha (n+1) u) σ)).trans ((compatible n u σ).trans (congrFun (ha n u).symm σ)))⟩
  refine ⟨AddMonoidHom.mk' h (fun u v => ?_), fun u n => ha n u⟩
  apply Subtype.ext
  funext n
  change a n (u+v) = a n u + a n v
  apply genericClassCharacter_injective C π (2^n)
  rw [map_add, ha, ha, ha, map_add]

end
end Fpt.MilneConstant.ShaTate
