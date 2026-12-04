import Fpt.Section03.CharThree.ArithmeticCohomology
import Fpt.Section03.General.SelmerSurgery
import Fpt.Section03.General.TorsionCohomology
import Fpt.Section03.General.TwoTorsionTransport
import Mathlib.Algebra.Module.ZMod

/-! The continuous local pairings and their conditions in the characteristic-three descent. -/
namespace Fpt.Kummer
noncomputable section

instance hOneTwoModule {A Z : Type*} [AddCommGroup A] [AddCommGroup Z] (d : A →+ Z) :
    Module (ZMod 2) (HOneTwo d) :=
  QuotientAddGroup.zmodModule (fun x => by
    have hx : 2 • x=0 := Subtype.ext x.property
    rw [hx]
    exact (boundaryTwo d).range.zero_mem)

end
end Fpt.Kummer

namespace Fpt.MilneDuality
noncomputable section
open Fpt.CharThree Fpt.Kummer Fpt.CompletedPlace Fpt.EllipticGalois
attribute [local instance] Classical.decEq

variable {k : Type} [Field k]
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000

abbrev curveH {F : Type} [Field F] (E : WeierstrassCurve F) := HOneTwo (geometricCoboundary E)

abbrev TatePairing {F : Type} [Field F] (E : WeierstrassCurve F) :=
  curveH E →ₗ[ZMod 2] curveH E →ₗ[ZMod 2] ZMod 2

abbrev globalH (a b : RatFunc k) := curveH (shortModel a b)

abbrev localH (a b : RatFunc k) (P : Place k) := curveH ((shortModel a b).map (inclusion P))

def localization (a b : RatFunc k) (P : Place k) : globalH a b →ₗ[ZMod 2] localH a b P :=
  ((fieldLocalisation (shortModel a b) (inclusion P)).hOneTwo).toZModLinearMap 2

/-- The kernel of the map which forgets that the cocycle has values in E[2].
By the proved Kummer exact sequence this is the image of rational points. -/
def curveKummer {F : Type} [Field F] (E : WeierstrassCurve F) : Submodule (ZMod 2) (curveH E) :=
  AddSubgroup.toZModSubmodule 2 (forget (geometricCoboundary E)).ker

abbrev localKummer (a b : RatFunc k) (P : Place k) : Submodule (ZMod 2) (localH a b P) :=
  curveKummer ((shortModel a b).map (inclusion P))

variable [CharP k 3]

theorem selmer_eq (a b : RatFunc k) (ha : a≠0) :
    Selmer.group (k:=ZMod 2) (C:=globalH a b) (H:=localH a b) (localization a b) (localKummer a b)=
      AddSubgroup.toZModSubmodule 2 (selmerGroup a b ha) := by
  apply Submodule.ext
  intro x
  rw [Selmer.mem_group (loc:=localization a b) (W:=localKummer a b),
    AddSubgroup.mem_toZModSubmodule,mem_selmerGroup_iff_locally_trivial]
  apply forall_congr'
  intro P
  change forget (geometricCoboundary ((shortModel a b).map (inclusion P)))
    ((fieldLocalisation (shortModel a b) (inclusion P)).hOneTwo x)=0 ↔ _
  rw [(fieldLocalisation (shortModel a b) (inclusion P)).forget_commutes]

/-- The canonical local Tate pairings via the elliptic Weil pairing, with
the reciprocity law for their global restrictions. A linear isomorphism on
geometric two-torsion preserves the Weil pairing: in dimension two over
the field of two elements every automorphism preserves the alternating form. -/
abbrev Pairings (k : Type) [Field k] := ∀ (P : Place k) (E : WeierstrassCurve (FieldAt P)), TatePairing E

def FieldPerfect {F : Type} [Field F] (B : ∀ E : WeierstrassCurve F, TatePairing E) : Prop :=
  ∀ (E : WeierstrassCurve F), E.IsElliptic → Function.Bijective (B E)

def FieldOrthogonal {F : Type} [Field F] (B : ∀ E : WeierstrassCurve F, TatePairing E) : Prop :=
  ∀ (E : WeierstrassCurve F), E.IsElliptic → ∀ y : curveH E, (∀ z ∈ curveKummer E, B E y z=0) ↔ y∈curveKummer E

def FieldNatural {F : Type} [Field F] (B : ∀ E : WeierstrassCurve F, TatePairing E) : Prop :=
  ∀ (E E' : WeierstrassCurve F), E.IsElliptic → E'.IsElliptic →
    ∀ (e : Points E (SeparableClosure F) ≃+ Points E' (SeparableClosure F))
      (he : EquivariantOnTwo (Γ:=Gal(SeparableClosure F/F)) e) (x y : curveH E),
      B E' (transportHOneTwo (Γ:=Gal(SeparableClosure F/F)) e he x)
        (transportHOneTwo (Γ:=Gal(SeparableClosure F/F)) e he y)=B E x y

def GlobalReciprocity (B : Pairings k) : Prop :=
  ∀ (a b : RatFunc k), a≠0 →
  Selmer.Reciprocity (k:=ZMod 2) (C:=globalH a b) (H:=localH a b) (localization a b)
    (fun P => B P ((shortModel a b).map (inclusion P)))

structure TateSystem (k : Type) [Field k] where
  pairing : Pairings k
  perfect (P : Place k) : FieldPerfect (pairing P)
  self_orthogonal (P : Place k) : FieldOrthogonal (pairing P)
  naturality (P : Place k) : FieldNatural (pairing P)
  reciprocity : GlobalReciprocity pairing

end
end Fpt.MilneDuality
