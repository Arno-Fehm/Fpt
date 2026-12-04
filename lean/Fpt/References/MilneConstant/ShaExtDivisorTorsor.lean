import WeilConjectures.AlgebraicGeometry.FundamentalGroup.ResidueSequence

/-! Extending a geometric Kummer torsor from its generic character and the orders of its function. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
variable {C U : Scheme.{u}} (p : C ⟶ Spec (.of k)) [IsCurve p] [SmoothOfRelativeDimension 1 p]
  [ConnectedSpace C] [ConnectedSpace U] [IsIntegral C] [IsLocallyNoetherian C]
  (j : U ⟶ C) [IsOpenImmersion j] [Nonempty U]
variable {N : ℕ} [NeZero N] [NeZero (N : k)]
local notation "Ω" => SeparableClosure C.functionField

omit [IsAlgClosed k] [NeZero (N : k)] in
private theorem residue_eq_zero_iff_generator (ζ : rootsOfUnity N k)
    (hζ : IsPrimitiveRoot (ζ : kˣ) N) (r : Additive (rootsOfUnity N k) →+ ZMod N) :
    r = 0 ↔ r (Additive.ofMul ζ) = 0 := by
  constructor
  · intro h
    rw [h]
    rfl
  · intro h
    apply AddMonoidHom.ext
    intro t
    change r t = 0
    obtain ⟨i, _, hi⟩ := hζ.eq_pow_of_mem_rootsOfUnity t.toMul.2
    have ht : i • Additive.ofMul ζ = t :=
      Additive.toMul.injective (Subtype.ext hi)
    rw [← ht, map_nsmul, h, nsmul_zero]

/-- For a `ℤ/N`-torsor on a dense open, the function in its generic Kummer equation tests
extension over the smooth curve. The generic character is the action on the chosen root. -/
theorem extends_iff_dvd_order_of_kummer_character
    (T : EtaleTorsor (ULift.{u + 1} (ZMod N)) U)
    (ζ : rootsOfUnity N k) (hζ : IsPrimitiveRoot (ζ : kˣ) N)
    {x : Ω} {f : C.functionField} (hx : x ≠ 0) (hf : algebraMap C.functionField Ω f = x ^ N)
    (hχ : ∀ σ : Gal(Ω/C.functionField), σ x =
      algebraMap C.functionField Ω (p.functionFieldConstants ((ζ : kˣ) : k)) ^
        (T.galoisCharacter j σ).val * x) :
    (∃ T' : EtaleTorsor (ULift.{u + 1} (ZMod N)) C, (T'.pullback j).IsIsomorphic T) ↔
      ∀ z ∉ Set.range j.base, (N : ℤ) ∣ C.ord f z := by
  rw [EtaleTorsor.exists_isIsomorphic_pullback_iff_residue_eq_zero (p := p)]
  apply forall_congr' fun z => forall_congr' fun _ => ?_
  rw [residue_eq_zero_iff_generator ζ hζ,
    T.residue_eq_ord j p z (Additive.ofMul ζ) hx hf hχ]
  exact ZMod.intCast_zmod_eq_zero_iff_dvd _ N

end
end Fpt.MilneConstant.ShaExt
