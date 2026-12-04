import Fpt.References.MilneSelmer.DivisorClassesNormal
import Fpt.References.MilneSelmer.DivisorClassesGlobal
import Fpt.References.MilneSelmer.SpectralCenter
import Fpt.References.MilneSelmer.UnramifiedParityGlobal
import Fpt.References.MilneSelmer.ExceptionalPrimes

/-! A square root whose conjugates are fixed by inertia outside a finite
set determines a square class of even order outside the primes over that
set. This compares the chosen embeddings of separable closures in Fpt
with every prime of the possibly nonnormal orbit field. -/
namespace Fpt.MilneSelmer
noncomputable section
open Fpt.CompletedPlace Fpt.MilneLocalEuler IsDedekindDomain Polynomial NNReal
variable {k : Type} [Field k] [CharP k 3] [Finite k]
local notation "F" => RatFunc k
local notation "Sg" => SeparableClosure F
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

theorem evenOutside_of_inertia_fixes_conjugates
    (L : IntermediateField F Sg) [FiniteDimensional F L]
    [Algebra k[X] L] [IsScalarTower k[X] F L]
    (B : Set (FinitePlace k)) (a : Lˣ) (t : Sg) (rt : t^2 = (a.val : Sg))
    (fixes : ∀ ν : FinitePlace k, ν ∉ B → ∀ σ : Gal(Sg/F), ∀ g : absoluteInertia ν,
      placeRestriction ν g.val (σ t) = σ t) :
    QuotientGroup.mk a ∈ evenOutside L (HeightOneSpectrum.under k[X] ⁻¹' B :
      Set (HeightOneSpectrum (FunctionField.ringOfIntegers k L))) := by
  intro w good
  let ν := w.under k[X]
  let P : Place k := some ν
  let Kv := FieldAt P
  let T := SeparableClosure Kv
  let i := inclusion P
  let : Algebra F Kv := i.toAlgebra
  let : Algebra F T := ((algebraMap Kv T).comp i).toAlgebra
  obtain ⟨j,hj⟩ := fieldRestriction_embedding i
  have agrees (u : F) : j (algebraMap F Sg u) = algebraMap Kv T (i u) := j.commutes u
  let v := (localAbsoluteVal ν).comap j.toRingHom
  obtain ⟨σ,hs⟩ := finite_place_center L ν w rfl v
    (fun f => (spectral_center_base ν (j:=j.toRingHom) agrees f).1)
    (fun f => (spectral_center_base ν (j:=j.toRingHom) agrees f).2)
  let e := (j.toRingHom.comp σ.toRingHom).comp L.val.toRingHom
  have comm (u : F) : e (algebraMap F L u) = algebraMap Kv T (inclusion P u) := by
    change j (σ (L.val (algebraMap F L u))) = _
    rw [L.val.commutes, σ.commutes, agrees]
  have hroot : (j (σ t))^2 = e (a:L) := by rw [← map_pow, ← map_pow, rt]; rfl
  obtain ⟨b,hb⟩ := global_value_square_of_inertia_fixes_root ν e comm a (j (σ t)) hroot (fun g hg =>
    (hj g.val (σ t)).symm.trans (congrArg j (fixes ν good σ ⟨g.val,hg⟩)))
  have he : localAbsoluteVal ν (e (a:L)) = (localAbsoluteVal ν (e (b:L)))^2 := by
    apply NNReal.eq
    simpa only [NNReal.coe_pow, localAbsoluteVal_spectral] using hb
  letI : IsDedekindDomain (integralClosure k[X] L) :=
    IsIntegralClosure.isDedekindDomain k[X] F L _
  letI : IsFractionRing (integralClosure k[X] L) L :=
    integralClosure.isFractionRing_of_finite_extension F L
  apply valuation_mod_two_of_square w a
  exact ⟨w.valuation L (b:L), (hs.adic_value_square a b he).trans (pow_two _)⟩

end
end Fpt.MilneSelmer
