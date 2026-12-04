import Fpt.References.PoonenStoll.BrauerEvaluation

/-! Finite support of a global function-field lift is independent of
the lift, since a global scalar class has finitely supported localization. -/
namespace Fpt.PoonenStoll.BrauerDiagram
open scoped DirectSum
noncomputable section
variable {C F P I D : Type*} [AddCommGroup C] [AddCommGroup F] [AddCommGroup P] [AddCommGroup D]
  {Cv Fv : I → Type*} [∀ i, AddCommGroup (Cv i)] [∀ i, AddCommGroup (Fv i)]
  (d : BrauerDiagram C F P Cv Fv D)

theorem finite_support_of_same_principal {f g : F} (eq : d.principal f = d.principal g)
    (finite : {i | d.restrictFunction i f ≠ 0}.Finite) : {i | d.restrictFunction i g ≠ 0}.Finite := by
  classical
  have hg : g-f ∈ d.constant.range := by
    rw [d.exact_global,AddMonoidHom.mem_ker,map_sub,eq,sub_self]
  obtain ⟨a,ha⟩ := hg
  apply (finite.union (d.restrictConstant a).support.finite_toSet).subset
  intro i hi
  by_contra! h
  have hf : d.restrictFunction i f = 0 := by
    by_contra hf
    exact h (Or.inl hf)
  have ho : (d.restrictConstant a) i = 0 := by
    by_contra ho
    exact h (Or.inr (DFinsupp.mem_support_iff.mpr ho))
  have e := d.commutes a i
  rw [ha,map_sub,hf,sub_zero,ho,map_zero] at e
  exact hi e.symm

end
end Fpt.PoonenStoll.BrauerDiagram
