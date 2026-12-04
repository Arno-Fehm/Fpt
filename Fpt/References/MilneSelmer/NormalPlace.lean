import Fpt.References.MilneSelmer.ValuationCenter
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Profinite

/-! Choose an embedding of a finite normal subfield in an absolute
Galois extension that realizes a prescribed height-one prime. -/
namespace Fpt.MilneSelmer
noncomputable section
open IsDedekindDomain

variable {A K S Γ : Type*} [CommRing A] [IsDedekindDomain A] [Field K]
  [Algebra A K] [IsFractionRing A K] [Field S] [Algebra K S] [IsGalois K S]
  [LinearOrderedCommGroupWithZero Γ]

/-- Every prime above the given center is obtained by conjugating the
fixed embedding into the separable closure. -/
theorem normal_place_center (N : FiniteGaloisIntermediateField K S) [Algebra A N]
    [IsScalarTower A K N] (ν : HeightOneSpectrum A) (q : HeightOneSpectrum (integralClosure A N))
    (under : q.asIdeal.under A = ν.asIdeal) (v : Valuation S Γ)
    (integral : ∀ a : A, v (algebraMap K S (algebraMap A K a)) ≤ 1)
    (small : ∀ a : A, v (algebraMap K S (algebraMap A K a)) < 1 ↔ a ∈ ν.asIdeal) :
    ∃ σ : Gal(S/K), Centered q (v.comap (σ.toRingHom.comp N.toIntermediateField.val.toRingHom)) := by
  let w := v.comap N.toIntermediateField.val.toRingHom
  have val (a : A) : w (algebraMap A N a) = v (algebraMap K S (algebraMap A K a)) := by
    change v (N.toIntermediateField.val (algebraMap A N a)) = _
    rw [IsScalarTower.algebraMap_apply A K N, AlgHom.commutes]
  obtain ⟨s,hs⟩ := exists_conjugate_center (K:=K) ν q under w
    (fun a => (val a).trans_le (integral a)) (fun a => (val a) ▸ small a)
  obtain ⟨σ,hσ⟩ := AlgEquiv.restrictNormalHom_surjective (E:=S) (F:=K) (K₁:=N) s
  have same (x : N) : (s x : S) = σ (x:S) := by
    rw [← hσ]
    exact σ.restrictNormal_commutes N x
  refine ⟨σ, ⟨fun z => ?_, fun z => ?_⟩⟩
  · change v (σ ((z:N):S)) ≤ 1
    rw [← same]
    exact hs.integral z
  · change v (σ ((z:N):S)) < 1 ↔ _
    rw [← same]
    exact hs.small z

end
end Fpt.MilneSelmer
