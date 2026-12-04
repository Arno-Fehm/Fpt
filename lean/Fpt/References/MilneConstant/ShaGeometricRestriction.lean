import Fpt.References.MilneConstant.ShaGeometricProlongation

/-! The restriction from the geometric model fixes its entire constant compositum. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open Fpt.CharThree Fpt.EllipticGalois FunctionField

variable {k D F : Type} [Field k] [Field D] [Field F] [Algebra k (SeparableClosure D)]
local notation "S" => SeparableClosure D
local notation "Δ" => geometricConstantExtension k D S

theorem geometricCurveMap_res_mem (e : (Δ) →+* F) (σ : Galois F) :
    (geometricCurveMap (k:=k) (D:=D) e).res σ ∈ (Δ).fixingSubgroup := by
  let g := geometricCurveMap (k:=k) (D:=D) e
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro y hy
  let t : Δ := ⟨y,hy⟩
  have h := geometricCurveMap_lift (k:=k) (D:=D) e t
  exact g.lift.injective ((g.intertwines σ y).trans
    ((congrArg (fun z => σ z) h).trans ((σ.commutes (e t)).trans h.symm)))

/-- Transport a generic Kummer equation and all its character values from an
arithmetic constant stage to the separable closure of the geometric function field. -/
theorem transport_geometric_Kummer_root (e : (Δ) →+* F) (m : ℕ)
    (a ξ : Δ) (x : Sˣ) (χ : (Δ).fixingSubgroup → ZMod m)
    (root : (x:S)^m = (a:S))
    (char : ∀ h : (Δ).fixingSubgroup, h.1 (x:S) = (ξ:S)^(χ h).val * (x:S)) :
    ∃ u : SeparableClosure F, u ≠ 0 ∧ u^m = algebraMap F (SeparableClosure F) (e a) ∧
      ∀ σ : Galois F, σ u = (algebraMap F (SeparableClosure F) (e ξ)) ^
        (χ ⟨(geometricCurveMap (k:=k) (D:=D) e).res σ, geometricCurveMap_res_mem (k:=k) (D:=D) e σ⟩).val * u := by
  let g := geometricCurveMap (k:=k) (D:=D) e
  refine ⟨g.lift (x:S), (map_ne_zero g.lift).2 x.ne_zero, ?_, ?_⟩
  · rw [← map_pow, root]
    exact geometricCurveMap_lift (k:=k) (D:=D) e a
  · intro σ
    let h : (Δ).fixingSubgroup := ⟨g.res σ, geometricCurveMap_res_mem (k:=k) (D:=D) e σ⟩
    rw [← g.intertwines σ, char h, map_mul, map_pow, geometricCurveMap_lift (k:=k) (D:=D) e ξ]

end
end Fpt.MilneConstant.ShaTate
