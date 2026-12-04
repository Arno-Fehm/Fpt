import Fpt.References.MilneLocalEuler.SquareClasses
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.RingTheory.Noetherian.Basic

/-! Finite generation from finitely many integer valuations and finite kernel. -/

namespace Fpt.MilneSelmer
noncomputable section

variable {G : Type*} [CommGroup G]

theorem fg_of_finite_valuation_kernel {I : Type*} [Finite I]
    (d : G →* I → Multiplicative ℤ) [Finite d.ker] : Group.FG G := by
  let a : Additive G →+ (I → ℤ) :=
    { toFun := fun g j => (d g.toMul j).toAdd
      map_zero' := by ext j; change (d 1 j).toAdd = 0; rw [map_one]; rfl
      map_add' := by intro x y; ext j; change (d (x.toMul*y.toMul) j).toAdd = _
                     rw [map_mul]; rfl }
  let f := a.toIntLinearMap
  have : Finite f.ker := by
    let m (x : f.ker) : d.ker := ⟨x.val.toMul,funext fun j => Multiplicative.toAdd.injective
      (congrFun (show a x.val = 0 from x.property) j)⟩
    exact Finite.of_injective m (fun x y h => Subtype.ext (congrArg (fun z : d.ker => Additive.ofMul z.val) h))
  apply GroupFG.iff_add_fg.mpr
  apply Module.Finite.iff_addGroup_fg.mp
  refine ⟨Submodule.fg_of_fg_map_of_fg_inf_ker f (IsNoetherian.noetherian _) ?_⟩
  simpa only [top_inf_eq] using Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℤ f.ker)

theorem finite_modSquares_of_fg [Group.FG G] : Finite (MilneLocalEuler.modSquares G) :=
  Subgroup.finiteIndex_iff_finite_quotient.mp
    (Subgroup.finiteIndex_range_powMonoidHom_of_fg G (n := 2) (by decide))

end
end Fpt.MilneSelmer
