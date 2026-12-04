import Fpt.References.PoonenStoll.BrauerScalars
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! Inflation from actual finite Galois intermediate fields, using mathlib's
inhomogeneous cocycles of the field-unit representation at the finite stage. -/
namespace Fpt.MilneTate.BrauerStage
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
noncomputable section
variable {K : Type} [Field K]
local notation "Ks" => SeparableClosure K
local notation "Gk" => Gal(Ks/K)

abbrev Stage (K : Type*) [Field K] := FiniteGaloisIntermediateField K (SeparableClosure K)
abbrev finiteCocycles (E : Stage K) : Type := ↥(groupCohomology.cocycles₂ (Rep.ofAlgebraAutOnUnits K E))
abbrev finiteHTwo (E : Stage K) : Type := ↥(groupCohomology.H2 (Rep.ofAlgebraAutOnUnits K E))

def res (E : Stage K) : Gk →ₜ* Gal(E/K) where
  toMonoidHom := AlgEquiv.restrictNormalHom (F:=K) (K₁:=Ks) E.toIntermediateField
  continuous_toFun := InfiniteGalois.restrictNormalHom_continuous (k:=K) (K:=Ks) E.toIntermediateField

theorem res_surjective (E : Stage K) : Function.Surjective (res E) := AlgEquiv.restrictNormalHom_surjective Ks

abbrev Coeff (E : Stage K) : Type := ↥(Rep.ofAlgebraAutOnUnits K E)

def embed (E : Stage K) : Coeff E →+ Brauer.Scalars K := (Units.map E.val.toMonoidHom).toAdditive

theorem embed_injective (E : Stage K) : Function.Injective (embed E) := by
  intro a b h
  apply Units.ext
  apply Subtype.ext
  exact congrArg (fun z : Brauer.Scalars K => (Additive.toMul z).val) h

theorem embed_action (E : Stage K) (g : Gk) (a : Coeff E) :
    embed E ((Rep.ofAlgebraAutOnUnits K E).ρ (res E g) a) = g • embed E a := by
  apply Units.ext
  exact g.restrictNormal_commutes E (a : Additive Eˣ).toMul.val

def inflate (E : Stage K) : finiteCocycles E →+ twoCocycles Gk (Brauer.Scalars K) where
  toFun z := ⟨⟨fun p => embed E (z.val (res E p.1,res E p.2)),
    (continuous_of_discreteTopology (f := fun p : Gal(E/K) × Gal(E/K) => embed E (z.val p))).comp
      ((res E).continuous.prodMap (res E).continuous)⟩, by
        intro g h j
        have eq := congrArg (embed E) ((groupCohomology.mem_cocycles₂_iff z.val).mp z.property (res E g) (res E h) (res E j))
        rw [map_add (embed E),map_add (embed E),embed_action] at eq
        change embed E (z.val (res E g,res E h)) + embed E (z.val (res E (g*h),res E j)) =
          g • embed E (z.val (res E h,res E j)) + embed E (z.val (res E g,res E (h*j)))
        rw [map_mul (res E),map_mul (res E)]
        exact (add_comm _ _).trans eq⟩
  map_zero' := Subtype.ext (ContinuousMap.ext fun _ => (embed E).map_zero)
  map_add' _ _ := Subtype.ext (ContinuousMap.ext fun _ => (embed E).map_add _ _)

theorem inflate_apply (E : Stage K) (z : finiteCocycles E) (g h : Gk) :
    (inflate E z).val (g,h) = embed E (z.val (res E g,res E h)) := rfl

end
end Fpt.MilneTate.BrauerStage
