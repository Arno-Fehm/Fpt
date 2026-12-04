import WeilConjectures.Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! Compatible primitive roots in the finite-level Kummer descriptions. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section

/-- The compatible dyadic roots of the Weil library, as elements of the groups
of roots of unity used for the finite-level torsors. -/
theorem exists_dyadic_primitive_roots (K : Type*) [Field K] [IsSepClosed K] [NeZero (2 : K)] :
    ∃ ζ : (n : ℕ) → rootsOfUnity (2^n) K,
      (∀ n, IsPrimitiveRoot (ζ n : Kˣ) (2^n)) ∧ ∀ n, (ζ (n+1) : Kˣ)^2 = (ζ n : Kˣ) := by
  obtain ⟨f,prim,square⟩ := IsSepClosed.exists_isPrimitiveRoot_pow_eq K 2
  exact ⟨fun n => (prim n).toRootsOfUnity, fun n => IsPrimitiveRoot.coe_units_iff.mp (prim n),
    fun n => Units.ext (square n)⟩

end
end Fpt.MilneConstant.ShaTate
