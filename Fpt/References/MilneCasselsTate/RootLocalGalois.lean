import Fpt.References.MilneConstant.LocalRestriction
import Fpt.References.MilneTate.LocalNormTransferClosures
import Fpt.Section03.General.PlaceRestriction

/-! Comparison of decomposition homomorphisms through the field of a root
and through a completion of the ground field. -/
namespace Fpt.MilneCasselsTate
open Fpt.MilneConstant Fpt.CompletedPlace Fpt.MilneLocalEuler.Shapiro Fpt.MilneTate
noncomputable section
variable {K B D : Type} [Field K] [Field B] [Field D]

private theorem galois_conjugate (a b : SeparableClosure K →+* SeparableClosure D)
    (same : ∀ t : K, a (algebraMap K (SeparableClosure K) t) = b (algebraMap K (SeparableClosure K) t))
    (r₁ r₂ : Galois D →ₜ* Galois K)
    (h₁ : ∀ (h : Galois D) x, a (r₁ h x) = h (a x))
    (h₂ : ∀ (h : Galois D) x, b (r₂ h x) = h (b x)) :
    ∃ s : Galois K, ∀ h, s * r₂ h = r₁ h * s := by
  letI : Algebra K (SeparableClosure D) := (a.comp (algebraMap K (SeparableClosure K))).toAlgebra
  let f : SeparableClosure K →ₐ[K] SeparableClosure D := ⟨a,fun _ => rfl⟩
  let g : SeparableClosure K →ₐ[K] SeparableClosure D := ⟨b,fun t => (same t).symm⟩
  obtain ⟨s,hs⟩ := f.exists_comp_eq_of_normal g
  have hl (t : SeparableClosure K) : a (s t) = b t := DFunLike.congr_fun hs t
  refine ⟨s,fun h => AlgEquiv.ext (fun t => a.injective ?_)⟩
  exact (hl _).trans ((h₂ h t).trans
    ((congrArg (fun y => h y) (hl t)).symm.trans (h₁ h (s t)).symm))

variable (H : Subgroup (Galois K)) (ho : IsOpen (H : Set (Galois K)))
local notation "L" => IntermediateField.fixedField H

/-- Local restriction to the field fixed by H, viewed in the original
absolute Galois group. Its image is contained in H. -/
def rootDecomposition (u : L →+* D) : Galois D →ₜ* Galois K :=
  (⟨H.subtype,continuous_subtype_val⟩ : H →ₜ* Galois K).comp
    (((stabilizerAbsoluteGaloisEquiv H ho).symm : Galois L →ₜ* H).comp (fieldRestriction u))

theorem rootDecomposition_conjugate (i : K →+* B) (j : B →+* D) (u : L →+* D)
    (comm : ∀ t : K, j (i t) = u (algebraMap K L t)) :
    ∃ s : Galois K, ∀ h, s * rootDecomposition H ho u h = fieldRestriction i (fieldRestriction j h) * s := by
  let W : WeierstrassCurve K := ⟨0,0,0,0,0⟩
  let f := canonicalLocalMap W i
  let g := canonicalLocalMap (W.map i) j
  let V : WeierstrassCurve L := ⟨0,0,0,0,0⟩
  let m := canonicalLocalMap V u
  letI : IsSepClosure L (SeparableClosure K) := ⟨inferInstance,inferInstance⟩
  let q := IsSepClosure.equiv L (SeparableClosure K) (SeparableClosure L)
  let e := stabilizerAbsoluteGaloisEquiv H ho
  have eqv (σ : H) (t : SeparableClosure K) : q (σ.val t) = (e σ) (q t) := by
    change q (σ.val t) = q ((openSubgroupGaloisEquiv H ho σ) (q.symm (q t)))
    rw [q.symm_apply_apply, openSubgroupGaloisEquiv_apply]
  refine galois_conjugate (g.lift.comp f.lift) (m.lift.comp q.toRingHom) ?_
      ((fieldRestriction i).comp (fieldRestriction j)) (rootDecomposition H ho u) ?_ ?_
  · intro t
    change g.lift (f.lift (algebraMap K (SeparableClosure K) t)) =
      m.lift (q (algebraMap K (SeparableClosure K) t))
    have qt : q (algebraMap K (SeparableClosure K) t) =
        algebraMap L (SeparableClosure L) (algebraMap K L t) :=
      q.commutes (algebraMap K L t)
    rw [qt, canonicalLocalMap_base, canonicalLocalMap_base, canonicalLocalMap_base,comm]
  · intro h t
    exact (f.comp g).intertwines h t
  · intro h t
    change m.lift (q ((e.symm (fieldRestriction u h)).val t)) = _
    rw [eqv,e.apply_symm_apply]
    exact m.intertwines h (q t)

end
end Fpt.MilneCasselsTate
