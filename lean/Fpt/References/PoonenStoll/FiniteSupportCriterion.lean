import Fpt.References.PoonenStoll.FiniteSupportLocalization
import Fpt.References.PoonenStoll.FiniteSupportStageAt
import Fpt.References.PoonenStoll.FiniteSupportStages
import Fpt.References.PoonenStoll.FiniteSupportPoint

/-! Finite support of a Cassels–Tate lift reduces to choosing a local
point where a prescribed finite collection of rational functions has
unit angular component. -/
namespace Fpt.PoonenStoll.HomogeneousSpace
open Fpt.CharThree Fpt.Kummer Fpt.EllipticGalois Fpt.CompletedPlace
open Fpt.MilneTate.BrauerStage Fpt.MilneTate.BrauerLocal Fpt.BrauerReciprocity
open Connecting EllipticFunction ValuativeRel TauCeti
open scoped PlaceStage
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Classical.decEq
variable {k : Type} [Field k] [CharP k 3] [Finite k] {a b : RatFunc k} (ha : a ≠ 0)

private theorem finiteRepresentative {K F : Type} [Field K] [Field F] [Algebra (SeparableClosure K) F]
    (ρ : Brauer.FunctionFieldAction K F) (f : hTwo Gal(SeparableClosure K/K) ρ.Functions) :
    ∃ (c : twoCocycles Gal(SeparableClosure K/K) ρ.Functions) (E : Stage K)
      (Y : Gal(E/K) → Gal(E/K) → ρ.Functions), QuotientAddGroup.mk' _ c = f ∧
      ∀ g h : Gal(SeparableClosure K/K), Y (res E g) (res E h) = c.val (g,h) := by
  obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective
    (differential : C(Gal(SeparableClosure K/K),ρ.Functions) →+ twoCocycles Gal(SeparableClosure K/K) ρ.Functions).range f
  obtain ⟨E,Y,fac,_⟩ := exists_fixed_finite_stage (K := K) (A := ρ.Functions) c
  exact ⟨c,E,Y,hc,fac⟩

private theorem supportOfAngularTests {K F I : Type} [Field K] [Field F] [Algebra (SeparableClosure K) F]
    (ρ : Brauer.FunctionFieldAction K F) (D : I → Type) [∀ p, AddCommGroup (D p)]
    (loc : ∀ p, hTwo Gal(SeparableClosure K/K) ρ.Functions →+ D p)
    (stageAt : Stage K → I → Prop) (pointAt : Finset ρ.Functions → I → Prop)
    (stages : ∀ E, {p | ¬ stageAt E p}.Finite) (points : ∀ A, {p | ¬ pointAt A p}.Finite)
    (f : hTwo Gal(SeparableClosure K/K) ρ.Functions)
    (kill : ∀ (c : twoCocycles Gal(SeparableClosure K/K) ρ.Functions) (E : Stage K)
      (Y : Gal(E/K) → Gal(E/K) → ρ.Functions), QuotientAddGroup.mk' _ c = f →
      (∀ g h : Gal(SeparableClosure K/K), Y (res E g) (res E h) = c.val (g,h)) →
      ∀ p A, (∀ g h, Y g h ∈ A) → stageAt E p → pointAt A p → loc p f = 0) :
    {p | loc p f ≠ 0}.Finite := by
  classical
  obtain ⟨c,E,Y,hc,fac⟩ := finiteRepresentative ρ f
  let A : Finset ρ.Functions := Finset.univ.image (fun g : Gal(E/K) × Gal(E/K) => Y g.1 g.2)
  apply ((stages E).union (points A)).subset
  intro p hp
  by_contra hn
  apply hp
  apply kill c E Y hc fac p A (fun g h => Finset.mem_image.mpr ⟨(g,h),Finset.mem_univ _,rfl⟩)
  · by_contra h
    exact hn (Or.inl h)
  · by_contra h
    exact hn (Or.inr h)

private theorem localized_zero_at_unit_point (x : shaGroup a b)
    (c : twoCocycles Gal(SeparableClosure (RatFunc k)/RatFunc k) (globalFunctions a b ha x).Functions)
    (E : Stage (RatFunc k)) (Y : Gal(E/RatFunc k) → Gal(E/RatFunc k) → (globalFunctions a b ha x).Functions)
    (fac : ∀ g h : Gal(SeparableClosure (RatFunc k)/RatFunc k), Y (res E g) (res E h) = c.val (g,h))
    (p : Place k) (A : Finset (globalFunctions a b ha x).Functions) (hY : ∀ g h, Y g h ∈ A)
    (hr : StageUnramifiedAt E p) (hpt : HasUnitAngularPoint ha x A p)
    (hlocal : Brauer.FunctionTransportAlong.onHTwo (canonicalTransport ha x p) (QuotientAddGroup.mk' _ c) ∈
      (completedFunctions a b ha x p).constantHTwo.range) :
    Brauer.FunctionTransportAlong.onHTwo (canonicalTransport ha x p) (QuotientAddGroup.mk' _ c) = 0 := by
  letI : (shortModel a b).IsElliptic := shortModel_elliptic ha
  let W := (shortModel a b).map (inclusion p)
  let z := Divisor.localPointCocycle a b (representative a b x) p
  let K := RatFunc k
  let L := FieldAt p
  letI algL : Algebra K L := (inclusion p).toAlgebra
  letI algS : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp (inclusion p)).toAlgebra
  let h : @IsScalarTower K L (SeparableClosure L) algL.toSMul (Algebra.toSMul : SMul L _) algS.toSMul :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : ValuativeRel L := placeValuativeRel p
  letI : IsNonarchimedeanLocalField L := placeIsLocalField p
  let j : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  let step := hr j
  let n := step.choose
  let : NeZero n := ⟨step.choose_spec.1⟩
  have inside := step.choose_spec.2
  let P := hpt.choose
  have hP := hpt.choose_spec.1
  have hunits := hpt.choose_spec.2
  let T : Brauer.FunctionTransport j (globalFunctions a b ha x) (torsorFunctionFieldAction W z) :=
    canonicalTransport ha x p
  exact transport_eq_zero_of_angular_unit_values j (globalFunctions a b ha x) W z T c hlocal
    E Y fac (unramifiedPlaceStage p n) inside P hP (fun g h => hunits (Y g h) (hY g h) n)

theorem finite_support_of_unit_angular_points_of_unramified_stages (x y : shaGroup a b)
    (stages : ∀ E : Stage (RatFunc k), {p : Place k | ¬ StageUnramifiedAt E p}.Finite)
    (points : ∀ A : Finset (globalFunctions a b ha x).Functions, {p | ¬ HasUnitAngularPoint ha x A p}.Finite)
    (f : hTwo Gal(SeparableClosure (RatFunc k)/RatFunc k) (globalFunctions a b ha x).Functions)
    (hf : (globalFunctions a b ha x).principalHTwo f =
      functionBoundary (shortTorsorCoordinates a b ha (representative a b x)) (-y.val)) :
    {p : Place k | Brauer.FunctionTransportAlong.onHTwo (canonicalTransport ha x p) f ≠ 0}.Finite := by
  let ρ := globalFunctions a b ha x
  let D (p : Place k) := hTwo Gal(SeparableClosure (FieldAt p)/FieldAt p) (completedFunctions a b ha x p).Functions
  let loc (p : Place k) := Brauer.FunctionTransportAlong.onHTwo (canonicalTransport ha x p)
  apply supportOfAngularTests ρ D loc StageUnramifiedAt (HasUnitAngularPoint ha x) stages points f
  intro c E Y hc fac p A hY hr hpt
  have eq := congrArg (loc p) hc
  refine eq.symm.trans (localized_zero_at_unit_point ha x c E Y fac p A hY hr hpt ?_)
  exact (congrArg (fun w => w ∈ (completedFunctions a b ha x p).constantHTwo.range) eq).mpr
    (globalLift_local_constant ha x y hf p)

end
end Fpt.PoonenStoll.HomogeneousSpace
