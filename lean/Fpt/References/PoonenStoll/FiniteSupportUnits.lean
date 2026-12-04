import Fpt.References.MilneTate.BrauerLocal.TauCocycleClass
import Fpt.References.PoonenStoll.AngularTwisted
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Unramified

/-! A scalar Brauer class of a locally soluble genus-one torsor vanishes if
the angular components of a representative factor through a finite
unramified layer and are units of its valuation ring. -/
namespace Fpt.PoonenStoll
open Fpt.MilneTate.BrauerLocal Fpt.MilneTate.BrauerStage Connecting
open TauCeti TauCeti.ClassFieldTheory ValuativeRel
noncomputable section
set_option maxHeartbeats 1500000

namespace Brauer
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (E : Stage K) [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [ValuativeExtension K E] [IsUnramified K E]

/-- It suffices to check a factorization of the values as a function.  The
finite collection of unit values need not be supplied with a cocycle proof. -/
theorem class_eq_zero_of_unramified_units
    (z : twoCocycles Gal(SeparableClosure K/K) (Scalars K))
    (u : Gal(E/K) × Gal(E/K) → Eˣ) (hu : ∀ p, u p ∈ unitFiltration E 0)
    (hz : ∀ g h : Gal(SeparableClosure K/K),
      (z.val (g,h)).toMul.val = (u (res E g,res E h)).val.val) :
    (QuotientAddGroup.mk' _ z : Group K) = 0 := by
  apply (tauBrauerEquiv K).injective
  rw [map_zero, tauBrauerEquiv_mk]
  refine (congrArg (unitsRepH2Equiv K) ?_).trans (map_zero _)
  apply mk_eq_zero_of_forall_mem_unitFiltration_zero K E E.val (tauScalarCocycle z) u hu
  intro g h
  apply Additive.toMul.injective
  apply Units.ext
  rw [embeddedUnitsEquivInvariants_apply, toMul_coe_embeddedUnitsInvariants,
    E.toIntermediateField.restrictNormalHom_val]
  exact hz g h

/-- Factoring the arguments is enough to descend the values to that same
stage. The remaining test is that each descended value is a valuation unit. -/
theorem class_eq_zero_of_unramified_factor
    (z : twoCocycles Gal(SeparableClosure K/K) (Scalars K))
    (t : Gal(E/K) → Gal(E/K) → Scalars K)
    (fac : ∀ g h : Gal(SeparableClosure K/K), t (res E g) (res E h) = z.val (g,h))
    (units : ∀ p q (a : Eˣ), (a.val : SeparableClosure K) = (t p q).toMul.val →
      valuation E a.val = 1) : (QuotientAddGroup.mk' _ z : Group K) = 0 := by
  have inside (p q : Gal(E/K)) : (t p q).toMul.val ∈ E.toIntermediateField := by
    obtain ⟨g,rfl⟩ := res_surjective E p
    obtain ⟨h,rfl⟩ := res_surjective E q
    let b : (SeparableClosure K)ˣ := (t (res E g) (res E h) : Additive (SeparableClosure K)ˣ).toMul
    change (b : SeparableClosure K) ∈ E.toIntermediateField
    rw [← InfiniteGalois.fixedField_fixingSubgroup E.toIntermediateField,IntermediateField.mem_fixedField_iff]
    intro n hn
    have hn' : res E n = 1 := by
      change n ∈ (AlgEquiv.restrictNormalHom E).ker
      rw [IntermediateField.restrictNormalHom_ker]
      exact hn
    have en := z.property n g h
    have e1 := z.property 1 g h
    simp only [← fac,map_mul,hn',map_one,one_mul,one_smul] at en e1
    exact congrArg (fun c : Scalars K => c.toMul.val) (add_right_cancel (en.symm.trans e1))
  let u (p : Gal(E/K) × Gal(E/K)) : Eˣ := Units.mk0
    (⟨(t p.1 p.2).toMul.val,inside p.1 p.2⟩ : E)
    (fun h => (t p.1 p.2).toMul.ne_zero (congrArg Subtype.val h))
  apply class_eq_zero_of_unramified_units E z u
  · intro p
    exact (mem_unitFiltration_zero (u p)).mpr (units p.1 p.2 (u p) rfl)
  · intro g h
    exact congrArg (fun c : Scalars K => c.toMul.val) (fac g h).symm

end Brauer

namespace EllipticFunction
open Fpt.Kummer Fpt.EllipticGalois
attribute [local instance] Classical.decEq
variable {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]
variable (z : cocycles Gal(SeparableClosure K/K) (Points W (SeparableClosure K)))
variable (P : Points W (SeparableClosure K)) (hP : Divisor.IsFixedPoint z P)

/-- On classes coming from the local Brauer group, the angular component at
any local torsor point computes the unique scalar lift. -/
theorem class_eq_zero_of_angular_eq_zero
    (c : twoCocycles Gal(SeparableClosure K/K) (torsorFunctionFieldAction W z).Functions)
    (hc : QuotientAddGroup.mk' _ c ∈ (torsorFunctionFieldAction W z).constantHTwo.range)
    (h : (QuotientAddGroup.mk' _
      (mapTwoCocycles (ContinuousMonoidHom.id _) (atTorsorPoint W z P)
        continuous_of_discreteTopology (atTorsorPoint_equivariant W z P hP) c) : Brauer.Group K) = 0) :
    (QuotientAddGroup.mk' _ c : hTwo Gal(SeparableClosure K/K) (torsorFunctionFieldAction W z).Functions) = 0 := by
  obtain ⟨b,hb⟩ := hc
  let e := mapHTwo (ContinuousMonoidHom.id _) (atTorsorPoint W z P)
    continuous_of_discreteTopology (atTorsorPoint_equivariant W z P hP)
  have split : e ((torsorFunctionFieldAction W z).constantHTwo b) = b := by
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk'_surjective
      (differential : C(Gal(SeparableClosure K/K),Brauer.Scalars K) →+ _).range b
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    exact ContinuousMap.ext fun p => atTorsorPoint_constant W z P (s.val p)
  have hb0 : b = 0 := split.symm.trans ((congrArg e hb).trans h)
  rw [← hb, hb0, map_zero]

end EllipticFunction
end
end Fpt.PoonenStoll
