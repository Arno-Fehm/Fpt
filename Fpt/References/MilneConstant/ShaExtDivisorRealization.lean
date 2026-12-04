import Fpt.References.MilneConstant.ShaExtDivisorCover
import Fpt.References.MilneConstant.ShaExtDivisorFunctions

/-! The precise image of geometric étale torsors on generic Kummer characters. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.EtaleTorsor
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
variable (C : Scheme.{u}) [C.Over (Spec (.of k))] [IsIntegral C] [IsNoetherian C]
  [IsCurve (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
variable {N : ℕ} [NeZero N] [NeZero (N : k)]
local notation "Ω" => SeparableClosure C.functionField

/-- A generic cyclic Kummer character comes from a finite étale torsor on the whole
geometric curve if and only if every closed-point valuation of its defining function
is divisible by `N`. The chosen root records the actual Galois character. -/
theorem exists_global_torsor_iff_divisibleDivisor
    (ζ : rootsOfUnity N k) (hζ : IsPrimitiveRoot (ζ : kˣ) N) (f : Additive C.functionFieldˣ) :
    (∃ (T : EtaleTorsor (ULift.{u + 1} (ZMod N)) C) (x : Ω), x ≠ 0 ∧
      algebraMap C.functionField Ω (f.toMul : C.functionField) = x ^ N ∧
      ∀ σ : Gal(Ω/C.functionField), σ x =
        algebraMap C.functionField Ω ((C ↘ Spec (.of k)).functionFieldConstants ((ζ : kˣ) : k)) ^
          (T.galoisCharacter (𝟙 C) σ).val * x) ↔
      f ∈ DivisorClasses.divisibleDivisor C.div N := by
  let p := C ↘ Spec (.of k)
  rw [mem_divisibleDivisor_iff_valuation]
  constructor
  · rintro ⟨T, x, hx, hf, hχ⟩ P
    have hr := T.residue_eq_ord (𝟙 C) p P (Additive.ofMul ζ) hx hf hχ
    have hz := residue_eq_zero_of_mem_range (p := p) (j := 𝟙 C) T
      (y := P.1) ⟨P.1, rfl⟩ P.2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).1 (by rw [← hr, hz]; rfl)
  · intro hd
    obtain ⟨W, hW, s, hs, hsf⟩ := Scheme.exists_isUnit_germToFunctionField_eq f.toMul.ne_zero
    let g := W.topIso.inv s
    have hg : IsUnit g := hs.map W.topIso.inv.hom
    have hgen : genericPoint C ∈ W :=
      ((genericPoint_spec C).mem_open_set_iff W.isOpen).mpr (by simpa using hW)
    have hag : toFunctionField W.ι g = (f.toMul : C.functionField) := by
      have h := toFunctionField_appTop_topIso_inv W.ι W (𝟙 W.toScheme) (by simp) s hgen
      exact (by simpa [g] using h : toFunctionField W.ι g = C.presheaf.germ W (genericPoint C) hgen s).trans hsf
    have hζk : IsPrimitiveRoot ((ζ : kˣ) : k) N := IsPrimitiveRoot.coe_units_iff.mpr hζ
    obtain ⟨T, x, hx, hxN, hχ⟩ := exists_open_torsor_with_kummer_character p W.ι hζk hg
    rw [hag] at hxN
    obtain ⟨T', hT'⟩ :=
      (extends_iff_dvd_order_of_kummer_character p W.ι T ζ hζ hx hxN hχ).2 (by
        intro z _
        by_cases hzc : IsClosed ({z} : Set C)
        · exact hd ⟨z, hzc⟩
        · have hz : C.ord (f.toMul : C.functionField) z = 0 :=
            not_ne_iff.mp (fun h => hzc (Scheme.isClosed_of_ord_ne_zero k h))
          rw [hz]; exact dvd_zero _)
    have he : T'.galoisCharacter (𝟙 C) = T.galoisCharacter W.ι := by
      have h := galoisCharacter_pullback (𝟙 C) W.ι T'
      change (T'.pullback W.ι).galoisCharacter W.ι = T'.galoisCharacter (𝟙 C) at h
      exact h.symm.trans (galoisCharacter_eq_of_isIsomorphic W.ι hT')
    exact ⟨T', x, hx, hxN, fun σ => he.symm ▸ hχ σ⟩

end
end Fpt.MilneConstant.ShaExt
