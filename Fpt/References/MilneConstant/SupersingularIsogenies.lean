import Fpt.References.MilneConstant.WeierstrassIsogenyAction
import Fpt.References.MilneConstant.SupersingularTate

/-! Algebraic endomorphisms of the constant curve acting on its Tate module. -/
namespace Fpt.MilneConstant.Supersingular
open TauCeti TauCeti.Isogeny WeierstrassCurve WeierstrassCurve.Affine Fpt.CharThree AddCommGroup
noncomputable section
attribute [local instance] Classical.decEq
variable {K : Type} [Field K]

/-- Evaluation of algebraic endomorphisms on the point group is a ring homomorphism. -/
def pointRepresentation (W : WeierstrassCurve K) [W.IsElliptic] :
    Isogeny.Hom W.toAffine W.toAffine →+* AddMonoid.End W.toAffine.Point where
  toFun := Isogeny.Hom.pointMapHom
  map_one' := AddMonoidHom.ext (Isogeny.Hom.id_pointMap)
  map_zero' := AddMonoidHom.ext (Isogeny.Hom.zero_pointMap)
  map_mul' f g := AddMonoidHom.ext (Isogeny.Hom.comp_pointMap f g)
  map_add' f g := AddMonoidHom.ext (Isogeny.Hom.add_pointMap f g)

private theorem inverse_model_point (W V : WeierstrassCurve K) [W.IsElliptic] [V.IsElliptic]
    (D : VariableChange K) (hv : D • W = V) {x y : K} (h : W.toAffine.Nonsingular x y) :
    ∃ h', (Isogeny.Hom.ofIsogeny (variableChangeIsogeny D hv)).pointMap (.some x y h) =
      .some ((D⁻¹.u:K)^2*x+D⁻¹.r) ((D⁻¹.u:K)^3*y+(D⁻¹.u:K)^2*D⁻¹.s*x+D⁻¹.t) h' := by
  subst V
  rw [variableChange_on_points,Point.coe_addEquivVariableChange_symm, Point.equivVariableChange_symm_some]
  exact ⟨_,rfl⟩

/-- The point automorphism attached to a self-change of variables comes from
an algebraic endomorphism over the field of definition of that change. -/
theorem modelPoints_algebraic {W : WeierstrassCurve K} [W.IsElliptic] (C : VariableChange K) (h : C • W=W) :
    (modelPoints C h).toAddMonoidHom ∈ (pointRepresentation W).range := by
  have inv : C⁻¹ • W = W := (inv_smul_eq_iff).mpr h.symm
  refine ⟨Isogeny.Hom.ofIsogeny (variableChangeIsogeny C⁻¹ inv), AddMonoidHom.ext fun P => ?_⟩
  cases P with
  | zero => exact (Isogeny.Hom.pointMap_zero _).trans (map_zero _).symm
  | some x y hxy =>
    obtain ⟨_,he⟩ := inverse_model_point W W C⁻¹ inv hxy
    obtain ⟨_,hm⟩ := modelPoints_some C h hxy
    change (Isogeny.Hom.ofIsogeny (variableChangeIsogeny C⁻¹ inv)).pointMap (.some x y hxy) = modelPoints C h _
    rw [hm]
    simpa only [inv_inv] using he

variable [CharP K 3]
private local instance : (constantModel K).IsElliptic := shortModel_elliptic one_ne_zero

theorem coordinate_endomorphisms_algebraic (i : Kˣ) (hi : (i:K)^2 = -1) :
    coordinateRingOfEndomorphisms i hi ≤ (pointRepresentation (constantModel K)).range := by
  apply Subring.closure_le.mpr
  rintro f (rfl|hr)
  · exact modelPoints_algebraic _ (fixes_model (1:Kˣ) 1 (by simp) (by simp))
  · obtain rfl : f = (reflection i hi).toAddMonoidHom := hr
    have h4 : (i:K)^4=1 := by rw [show (4:ℕ)=2*2 from rfl, pow_mul, hi]; norm_num
    exact modelPoints_algebraic _ (fixes_model i 0 h4 (by simp))

/-- Over a separably closed field the Tate endomorphisms of the supersingular
elliptic curve are spanned integrally by algebraic endomorphisms. -/
theorem tate_span_of_isogenies [IsSepClosed K] (i : Kˣ) (hi : (i:K)^2 = -1) :
    Submodule.span ℤ_[2] (tateModule.map (ℓ:=2) ''
      ((pointRepresentation (constantModel K)).range : Set (AddMonoid.End (E K)))) = ⊤ := by
  apply top_unique
  rw [← tate_endomorphism_span i hi]
  exact Submodule.span_mono (Set.image_mono (coordinate_endomorphisms_algebraic i hi))

end
end Fpt.MilneConstant.Supersingular
