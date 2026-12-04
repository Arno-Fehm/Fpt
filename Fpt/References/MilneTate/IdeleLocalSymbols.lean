import Fpt.References.MilneTate.IdeleReciprocity

/-! The finite product law for actual local components over the
rational function field, indexed and evaluated in Fpt's completions. -/
namespace Fpt.MilneTate
open Fpt.CompletedPlace FunctionField Filter
noncomputable section
variable {k D : Type} [Field k] [AlgebraicCurve.HasPrincipalDivisors k (RatFunc k)]
  [CommGroup D] [TopologicalSpace D] [IsTopologicalGroup D]

def ideleCompletion (p : Fpt.Place k) : FieldAt p ≃+* (curvePlace k p).adicCompletion :=
  (curvePlaceCompletion k p).trans
    (IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv (RatFunc k) (curvePlace k p).heightOneSpectrum).symm

def localIdeleCharacter (χ : IdeleClassGroup k (RatFunc k) →ₜ* D) (p : Fpt.Place k) :
    (FieldAt p)ˣ →* D :=
  χ.toMonoidHom.comp ((QuotientGroup.mk' _).comp
    ((IdeleGroup.placeIdele (curvePlace k p)).comp
      (Units.map (ideleCompletion p).toRingHom.toMonoidHom)))

theorem localIdeleCharacter_global (χ : IdeleClassGroup k (RatFunc k) →ₜ* D)
    (p : Fpt.Place k) (x : (RatFunc k)ˣ) :
    localIdeleCharacter χ p (Units.map (inclusion p).toMonoidHom x) =
      ideleClassSymbol χ (curvePlace k p) x := by
  have h : Units.map (ideleCompletion p).toRingHom.toMonoidHom
      (Units.map (inclusion p).toMonoidHom x) =
      Units.map (algebraMap (RatFunc k) (curvePlace k p).adicCompletion) x :=
    Units.ext (congrArg (IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv (RatFunc k)
      (curvePlace k p).heightOneSpectrum).symm (curvePlaceCompletion_inclusion k p x.val))
  exact congrArg (fun u => χ (QuotientGroup.mk (IdeleGroup.placeIdele (curvePlace k p) u))) h

theorem localIdeleCharacter_reciprocity [DiscreteTopology D]
    (χ : IdeleClassGroup k (RatFunc k) →ₜ* D) (x : (RatFunc k)ˣ) :
    ∃ s : Finset (Fpt.Place k),
      (∀ p ∉ s, localIdeleCharacter χ p (Units.map (inclusion p).toMonoidHom x) = 1) ∧
      ∏ p ∈ s, localIdeleCharacter χ p (Units.map (inclusion p).toMonoidHom x) = 1 := by
  classical
  simp_rw [localIdeleCharacter_global]
  let f (p : Fpt.Place k) := ideleClassSymbol χ (curvePlace k p) x
  have h : HasProd f 1 := hasProd_ideleClassSymbol_rational χ x
  have hf : (Function.mulSupport f).Finite := eventually_cofinite.mp
    (h.multipliable.tendsto_cofinite_one (IsOpen.mem_nhds (isOpen_discrete ({1}:Set D)) rfl))
  have hs (p : Fpt.Place k) (hp : p ∉ hf.toFinset) : f p = 1 := by
    by_contra hn
    exact hp (hf.mem_toFinset.mpr hn)
  exact ⟨hf.toFinset,hs,(hasProd_prod_of_ne_finset_one hs).unique h⟩

end
end Fpt.MilneTate
