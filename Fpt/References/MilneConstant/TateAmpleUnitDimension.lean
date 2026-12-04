import WeilConjectures.AlgebraicGeometry.Modules.HilbertPolynomial

/-! The triviality obstruction to positive-dimensional fibers of an ample projective map. -/

namespace Fpt.MilneConstant

open CategoryTheory AlgebraicGeometry MonoidalCategory Scheme Scheme.Modules

universe u

private noncomputable def trivialTensorPowIso {X : Scheme.{u}} {L : X.Modules}
    (e : L ≅ 𝟙_ X.Modules) :
    (n : ℕ) → L.tensorPow n ≅ 𝟙_ X.Modules
  | 0 => Iso.refl _
  | n + 1 => (e ⊗ᵢ trivialTensorPowIso e n) ≪≫ λ_ _

/-- If the structure sheaf of a nonempty proper scheme is ample, its Hilbert polynomial is
constant and the scheme has dimension zero. -/
theorem topologicalKrullDim_eq_zero_of_isAmple_iso_unit {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [Nonempty X]
    {L : X.Modules} (h : IsAmple (X ↘ Spec (.of k)) L) (e : L ≅ 𝟙_ X.Modules) :
    topologicalKrullDim X = 0 := by
  obtain ⟨P, hd, -, hP⟩ := exists_polynomial_natDegree_eq_leadingCoeff_pos k h
  let c : ℚ := ((𝟙_ X.Modules).eulerChar k : ℤ)
  have hPC : P = Polynomial.C c := by
    refine Polynomial.eq_of_infinite_eval_eq _ _
      ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_)
    rintro _ ⟨n, rfl⟩
    change P.eval (n : ℚ) = (Polynomial.C c).eval (n : ℚ)
    rw [hP, Polynomial.eval_C, eulerChar_congr k (λ_ _ ≪≫ trivialTensorPowIso e n)]
  have hdim : ((topologicalKrullDim X).unbotD 0).toNat = 0 := by
    rw [← hd, hPC, Polynomial.natDegree_C]
  apply le_antisymm
  · simpa only [hdim, Nat.cast_zero] using topologicalKrullDim_le_unbotD_toNat k (X := X)
  · obtain ⟨x⟩ := ‹Nonempty X›
    have : Nonempty (TopologicalSpace.IrreducibleCloseds X) :=
      ⟨⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact Order.krullDim_nonneg

end Fpt.MilneConstant
