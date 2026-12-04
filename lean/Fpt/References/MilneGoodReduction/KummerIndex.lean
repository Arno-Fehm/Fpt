import Fpt.References.MilneGoodReduction.FiniteImage
import Fpt.Section03.General.Localisation

/-! The Kummer sequence identifies rational points modulo two with the kernel of
the forgetful map. This realizes the group whose index is compared with reduction. -/

namespace Fpt.MilneGoodReduction
open Fpt.Kummer
noncomputable section
variable {A Z M : Type*} [AddCommGroup A] [AddCommGroup Z] [AddCommGroup M]

/-- Local rational points modulo two identify with the local Kummer image. -/
def kummerQuotientEquiv (d : A →+ Z) (fixed : M ≃+ d.ker)
    (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2)) :
    modTwo M ≃+ (forget d).ker :=
  (modTwoEquiv fixed).trans ((AddMonoidHom.ofInjective (delta_injective d twice)).trans
    (AddEquiv.addSubgroupCongr (delta_range d twice)))

/-- A forward inclusion is an equality if the source and target bound the
same number from below and above. Finiteness of the source follows from
the inclusion, so the lower bound may use it. -/
theorem iff_of_finite_bounds {X : Type*} (C U : X → Prop) (n : ℕ)
    (forward : ∀ x, C x → U x) [Finite (Subtype U)] (upper : Nat.card (Subtype U) ≤ n)
    (lower : Finite (Subtype C) → n ≤ Nat.card (Subtype C)) : ∀ x, C x ↔ U x := by
  let i : Subtype C → Subtype U := fun c => ⟨c.val, forward c.val c.property⟩
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (congrArg (fun u : Subtype U => u.val) h)
  let hc : Finite (Subtype C) := Finite.of_injective i hi
  have equal := le_antisymm (Nat.card_le_card_of_injective _ hi) (upper.trans (lower hc))
  have onto := ((Nat.bijective_iff_injective_and_card i).mpr ⟨hi,equal⟩).surjective
  intro x
  refine ⟨forward x, fun hx => ?_⟩
  obtain ⟨c,h⟩ := onto ⟨x,hx⟩
  have he : c.val = x := congrArg (fun u : Subtype U => u.val) h
  exact he ▸ c.property

end
end Fpt.MilneGoodReduction
