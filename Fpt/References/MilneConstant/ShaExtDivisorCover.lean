import Fpt.References.MilneConstant.ShaExtDivisorTorsor
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.ResidueSequenceKummer
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.ResidueSequenceRestrict

/-! Realizing unramified rational-function Kummer characters by finite étale torsors on the curve. -/
namespace Fpt.MilneConstant.ShaExt
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.FiniteEtale AlgebraicGeometry.Scheme.EtaleTorsor
universe u
variable {k : Type u} [Field k] {C U : Scheme.{u}} [IsIntegral C]
variable (p : C ⟶ Spec (.of k)) {N : ℕ} [NeZero N] [NeZero (N : k)]
local notation "Ω" => SeparableClosure C.functionField

set_option backward.isDefEq.respectTransparency false in
/-- The generic equation and character of the actual finite étale torsor of roots of a unit.
The evaluation on the root follows the Kummer-algebra calculation in the Weil library's
`EtaleTorsor.exists_residue_eq_ord_of_isUnit`. Recording the equation retains the generic class. -/
theorem exists_open_torsor_with_kummer_character (j : U ⟶ C) [IsOpenImmersion j]
    [Nonempty U] [ConnectedSpace U] {ζ : k} (hζ : IsPrimitiveRoot ζ N)
    {g : Γ(U, ⊤)} (hg : IsUnit g) :
    ∃ (T : EtaleTorsor (ULift.{u + 1} (ZMod N)) U) (x : Ω), x ≠ 0 ∧
      algebraMap C.functionField Ω (toFunctionField j g) = x ^ N ∧
      ∀ σ : Gal(Ω/C.functionField), σ x =
        algebraMap C.functionField Ω (p.functionFieldConstants ζ) ^
          (T.galoisCharacter j σ).val * x := by
  let c : k →+* Γ(U, ⊤) := ((ΓSpecIso (.of k)).inv ≫ (j ≫ p).appTop).hom
  have hn : IsUnit (N : Γ(U, ⊤)) := by simpa using (NeZero.ne (N : k)).isUnit.map c
  let ζU := c ζ
  have hζU : ζU ^ N = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
  let s := (Etale.genericGeometricPoint (C := C) j : Spec (.of Ω) ⟶ _)
  have hs : pointRingHom s =
      CommRingCat.ofHom (toFunctionField j) ≫ CommRingCat.ofHom (algebraMap _ Ω) := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, specMap_toFunctionField]
    simp only [s, Etale.genericGeometricPoint, pointOfAlgebra, Category.assoc]
  have hc (r : k) : (pointRingHom s).hom (c r) =
      algebraMap C.functionField Ω (p.functionFieldConstants r) := by
    rw [hs]
    change algebraMap C.functionField Ω (toFunctionField j (c r)) = _
    apply congrArg (algebraMap C.functionField Ω)
    rw [show c = ((ΓSpecIso (.of k)).inv ≫ (j ≫ p).appTop).hom from rfl, CommRingCat.hom_comp,
      RingHom.comp_apply, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
      toFunctionField_appTop]
    rfl
  have hζs : IsPrimitiveRoot ((pointRingHom s).hom ζU) N := by
    rw [hc]
    exact hζ.map_of_injective ((algebraMap C.functionField Ω).comp p.functionFieldConstants).injective
  let T := EtaleTorsor.kummer ζU hζU hn hg s hζs
  let t := T.genericFiberPoint j
  have ht : t ≫ T.π = s := T.genericFiberPoint_comp j
  let α : CommRingCat.of (KummerAlgebra U N g) ⟶ CommRingCat.of Ω :=
    Spec.preimage (t ≫ pullback.snd _ _)
  have hα : kummerStructureMap N g ≫ α = pointRingHom s := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc,
      ← pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ U.toSpecΓ) ht
  have hαr (r : Γ(U, ⊤)) : α (algebraMap _ _ r) = (pointRingHom s).hom r :=
    congrArg (fun φ : Γ(U, ⊤) ⟶ CommRingCat.of Ω => φ r) hα
  let x := α (AdjoinRoot.root _)
  have hx : x ^ N = algebraMap C.functionField Ω (toFunctionField j g) := by
    have hr := AdjoinRoot.eval₂_root (Polynomial.X ^ N - Polynomial.C g : Polynomial _)
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at hr
    rw [← map_pow, hr]
    exact (hαr g).trans (congrArg (fun a : Γ(U, ⊤) ⟶ CommRingCat.of Ω => a g) hs)
  have hx0 : x ≠ 0 := by
    intro h0
    have hu := (hg.map (toFunctionField j)).map (algebraMap C.functionField Ω)
    rw [← hx, h0, zero_pow (NeZero.ne N)] at hu
    exact not_isUnit_zero hu
  refine ⟨T, x, hx0, hx.symm, fun σ => ?_⟩
  let n := (T.galoisCharacter j σ).val
  have hσ := T.specMap_comp_eq_comp_vadd_galoisCharacter j σ t ht
  have hσα : α ≫ CommRingCat.ofHom (σ : Ω →+* Ω) =
      CommRingCat.ofHom (kummerAlgHom ζU hζU (f := g) n).toRingHom ≫ α := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, ← Category.assoc, hσ, Category.assoc]
    change t ≫ kummerVadd ζU hζU n ≫ pullback.snd _ _ = _
    rw [kummerVadd, pullback.lift_snd, ← Category.assoc]
  have h := congrArg (fun φ : CommRingCat.of (KummerAlgebra U N g) ⟶ CommRingCat.of Ω =>
    φ (AdjoinRoot.root _)) hσα
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, kummerAlgHom_root, map_mul, map_pow] at h
  change σ x = _
  rw [h, hαr, hc]

end
end Fpt.MilneConstant.ShaExt
