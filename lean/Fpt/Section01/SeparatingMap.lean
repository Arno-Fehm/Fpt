import Fpt.References.ProjectiveLinePlaces
import Fpt.Section01.DepthLaws
import Mathlib.FieldTheory.SeparableDegree

/-! The separating root in §1.2 defines a separable extension of rational
function fields. The derivative of the equation for the source coordinate is
nonzero precisely where the Wronskian test used in Section 2 applies. -/
namespace Fpt
open Polynomial IntermediateField algebraAdjoinAdjoin
noncomputable section
variable {k : Type*} [Field k] [Finite k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]

theorem isSeparable_of_no_pth_root {v : RatFunc k} (hs : ¬HasRootAtDepth p v 1) :
    Algebra.IsSeparable (IntermediateField.adjoin k {v}) (RatFunc k) := by
  let E := IntermediateField.adjoin k {v}
  let j := algebraMap k[X] (RatFunc k)
  have hfree : ∀ w : RatFunc k, w^p ≠ v := fun w e => hs ⟨w,by simpa using e⟩
  have hW := wronskian_ne_zero_of_no_pth_root hfree
  have hn : ¬IsConstant v := by
    intro hc
    have hh := (depth_eq_top_iff (p:=p) v).mpr hc
    exact hs ((natCast_le_depth_iff p 1 v).mp (by simp [hh]))
  have hd : (v.minpolyX E).derivative ≠ 0 := by
    intro hzero
    have he := congrArg (aeval (R := E) (RatFunc.X : RatFunc k)) hzero
    simp only [RatFunc.minpolyX,derivative_map,derivative_C_mul,map_sub,
      aeval_map_algebraMap,RatFunc.aeval_X_left_eq_algebraMap,map_mul,aeval_C,map_zero] at he
    change j v.num.derivative - v * j v.denom.derivative = 0 at he
    have hAB : j v.num = v*j v.denom :=
      (div_eq_iff (RatFunc.algebraMap_ne_zero v.denom_ne_zero)).mp v.num_div_denom
    apply (RatFunc.algebraMap_ne_zero hW)
    change j (v.num.derivative * v.denom-v.num*v.denom.derivative)=0
    rw [map_sub,map_mul,map_mul,hAB]
    linear_combination (j v.denom)*he
  have hsep : (v.minpolyX E).Separable :=
    (separable_iff_derivative_ne_zero (v.irreducible_minpolyX hn)).mpr hd
  have hx : IsSeparable E (RatFunc.X : RatFunc k) :=
    hsep.of_dvd (minpoly.dvd E RatFunc.X v.minpolyX_aeval_X)
  let := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable E (RatFunc k)).mpr hx
  exact AlgEquiv.Algebra.isSeparable (RatFunc.IntermediateField.adjoinXEquiv E)

/-- Maximal p-power descent together with field-theoretic separability of
the resulting map and the exact factor in its degree. -/
theorem exists_separating_map {x : RatFunc k} (hx : ¬IsConstant x) :
    ∃ d : ℕ, ∃ v : RatFunc k, x = v^(p^d) ∧ depth p x = d ∧
      height x = p^d * height v ∧ Algebra.IsSeparable (IntermediateField.adjoin k {v}) (RatFunc k) := by
  obtain ⟨d,v,hv,hm,hs⟩ := separating_root (p := p) hx
  exact ⟨d,v,hv.symm,depth_eq_of_max ⟨v,hv⟩ hm,by rw [← hv,height_pow],
    isSeparable_of_no_pth_root hs⟩

end
end Fpt
