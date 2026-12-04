import Fpt.References.MilneTate.CupTransferPairing

/-! Projection formula for quadratic characters and the degree-two
transfer. A global character acts across an orbit as a constant
function. Pairing with an induced character then sums its local
values, which is the ordinary character transfer. -/
namespace Fpt.MilneTate
open Fpt.Kummer Fpt.PoonenStoll.Connecting Fpt.MilneLocalEuler.Shapiro
open MulAction
noncomputable section
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]
  [IsPretransitive G X] [Fintype X] (r : X)
local notation "H" => stabilizer G r

private def constantCharacterCocycle (χ : Character G) : cocycles G (Functions X) :=
  ⟨fun g _ => (χ.toMul g).toAdd,continuous_pi fun _ => χ.toMul.continuous,by
    intro g h; funext x
    exact congrArg Multiplicative.toAdd (map_mul χ.toMul g h)⟩

def restrictCharacter (χ : Character G) : Character H :=
  Additive.ofMul (χ.toMul.comp ⟨(stabilizer G r).subtype,continuous_subtype_val⟩)

def transferCharacter (ψ : Character H) : Character G := Additive.ofMul {
  toFun := fun g => Multiplicative.ofAdd (∑ x, (ψ.toMul (transfer r g x)).toAdd)
  map_one' := by
    change (∑ x, (ψ.toMul (transfer r 1 x)).toAdd) = 0
    have h (x : X) : transfer r (1:G) x = 1 := by
      have t := transfer_mul (G:=G) r x 1 1
      simpa using t
    simp [h]
  map_mul' := by
    intro g h
    change (∑ x, (ψ.toMul (transfer r (g*h) x)).toAdd) =
      (∑ x, (ψ.toMul (transfer r g x)).toAdd) + ∑ x, (ψ.toMul (transfer r h x)).toAdd
    have add (a b : Multiplicative (ZMod 2)) : (a*b).toAdd = a.toAdd+b.toAdd := rfl
    simp_rw [transfer_mul, map_mul, add, Finset.sum_add_distrib]
    rw [show (∑ x, (ψ.toMul (transfer r h (g⁻¹ • x))).toAdd) =
      ∑ x, (ψ.toMul (transfer r h x)).toAdd from
      Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun x => (ψ.toMul (transfer r h x)).toAdd)]
  continuous_toFun := by
    apply (continuous_of_discreteTopology (f := fun z : ZMod 2 => Multiplicative.ofAdd z)).comp
    exact continuous_finsetSum _ fun x _ =>
      (continuous_of_discreteTopology (f := fun s : Multiplicative (ZMod 2) => s.toAdd)).comp
        (ψ.toMul.continuous.comp ((transfer_continuous_pair r).comp (continuous_id.prodMk continuous_const))) }

/-- In degree one, restriction in the first factor and corestriction
in the second give the same degree-two class. -/
theorem corestriction_character_projection (χ : Character G) (ψ : Character H) :
    stabilizerCorestriction r (characterCup (restrictCharacter r χ) ψ) =
      characterCup χ (transferCharacter r ψ) := by
  let a : continuousHOne G (Functions X) := QuotientAddGroup.mk' _ (constantCharacterCocycle (X:=X) χ)
  let b : continuousHOne G (Functions X) := QuotientAddGroup.mk' _ (inducedCocycle r ψ)
  have ha : transitiveEquiv r a = restrictCharacter r χ := rfl
  have hb : transitiveEquiv r b = ψ := evaluate_induced r ψ
  calc
    _ = cup11 (permutationDot X) permutationDot_equivariant a b := by
      rw [permutationCup_eq_corestriction r,ha,hb]
    _ = _ := by
      change QuotientAddGroup.mk' _ _ = QuotientAddGroup.mk' _ _
      apply congrArg; apply Subtype.ext; apply ContinuousMap.ext
      rintro ⟨g,h⟩
      change (∑ x, (χ.toMul g).toAdd * (ψ.toMul (transfer r h (g⁻¹ • x))).toAdd) =
        (χ.toMul g).toAdd * ∑ x, (ψ.toMul (transfer r h x)).toAdd
      rw [← Finset.mul_sum]
      exact congrArg (fun y : ZMod 2 => (χ.toMul g).toAdd * y)
        (Equiv.sum_comp (MulAction.toPerm g⁻¹) (fun x => (ψ.toMul (transfer r h x)).toAdd))

end
end Fpt.MilneTate
