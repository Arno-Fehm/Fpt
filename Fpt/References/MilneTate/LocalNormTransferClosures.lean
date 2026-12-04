import Fpt.References.MilneTate.WeilTwoSigns
import Fpt.References.MilneLocalEuler.ShapiroGalois
import Fpt.References.MilneLocalEuler.QuadraticCharacters

/-! Changing the chosen separable closure in stabilizer characters. -/
namespace Fpt.MilneTate
open Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
noncomputable section

variable {K S T : Type*} [Field K] [Field S] [Field T] [Algebra K S] [Algebra K T]

private theorem continuous_autCongr (e : S ≃ₐ[K] T) : Continuous e.autCongr := by
  apply continuous_of_continuousAt_one e.autCongr.toMonoidHom (continuousAt_def.mpr ?_)
  intro N hN
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨D,hD,hN⟩ := hN
  rw [krullTopology_mem_nhds_one_iff]
  refine ⟨D.map e.symm.toAlgHom,
    (D.equivMap e.symm.toAlgHom).toLinearEquiv.finiteDimensional, ?_⟩
  intro g hg
  apply hN
  apply (IntermediateField.mem_fixingSubgroup_iff D _).mpr
  intro x hx
  have hg' := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg (e.symm x) ⟨x,hx,rfl⟩
  change e (g (e.symm x)) = x
  rw [hg', e.apply_symm_apply]

/-- Conjugation by a field-algebra isomorphism respects both Krull topologies. -/
def galoisConjugation (e : S ≃ₐ[K] T) : Gal(S/K) ≃ₜ* Gal(T/K) where
  __ := e.autCongr
  continuous_toFun := continuous_autCongr e
  continuous_invFun := continuous_autCongr e.symm

variable [IsGalois K S] [IsGalois K T] [IsSepClosed S] [IsSepClosed T]
  [NeZero (2:S)] [NeZero (2:T)]

/-- The sign of a square root is invariant under change of separable closure. -/
theorem quadraticCharacter_galoisConjugation (e : S ≃ₐ[K] T) (a : Kˣ) (g : Gal(S/K)) :
    quadraticCharacterMap (S:=T) a (galoisConjugation e g) =
      quadraticCharacterMap (S:=S) a g := by
  obtain ⟨t,ht⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K S (a:K)) 2
  have root : (e t)^2 = algebraMap K T (a:K) := by rw [← map_pow, ht, e.commutes]
  have nonzero : e t ≠ 0 := by
    intro h
    exact a.ne_zero ((algebraMap K T).injective (by simpa [h] using root.symm))
  apply (signToRoots_bijective T).injective
  apply Subtype.ext
  apply Units.ext
  apply mul_right_cancel₀ nonzero
  change (signUnit T _ : T) * e t = (signUnit T _ : T) * e t
  rw [← quadraticCharacterMap_on_root a (e t) root (galoisConjugation e g)]
  change e (g (e.symm (e t))) = _
  rw [e.symm_apply_apply, quadraticCharacterMap_on_root a t ht g, map_mul]
  exact congrArg (fun z : T => z * e t) (signUnit_map e.toRingHom _)

omit [NeZero (2:S)] in
/-- The Galois group fixing the fixed field, expressed using that field's
canonical separable closure. -/
def stabilizerAbsoluteGaloisEquiv (H : Subgroup Gal(S/K)) (ho : IsOpen (H : Set Gal(S/K))) :
    H ≃ₜ* Gal(SeparableClosure (IntermediateField.fixedField H)/IntermediateField.fixedField H) := by
  let L := IntermediateField.fixedField H
  letI : IsSepClosure L S := ⟨inferInstance,inferInstance⟩
  exact (openSubgroupGaloisEquiv H ho).trans (galoisConjugation (IsSepClosure.equiv L S (SeparableClosure L)))

end
end Fpt.MilneTate
