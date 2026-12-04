import Fpt.References.MilneConstant.AbelianVariety
import Fpt.References.MilneConstant.KummerExt

/-! Combining the Kummer extension sequence with the finite-field Tate
homomorphism criterion. For the big étale or fppf site, `Jₛ,Eₛ` denote
the represented abelian sheaves. The finite étale comparison identifies
maps out of `Jₛ[2^n]` with equivariant maps on geometric torsion points.
This theorem states exactly the remaining comparisons used in this step. -/

namespace Fpt.MilneConstant.Variety
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits MonObj AlgebraicGeometry
open Fpt.MilneConstant.JacobianTate
noncomputable section
universe w v u s
variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ 2)]
variable (J E : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
variable {C : Type s} [Category.{v} C] [Abelian C] [HasExt.{w} C] (Jₛ Eₛ : C)

/-- Finiteness of the two-torsion in Ext follows already at level one.
Only the vanishing of the Tate module needs the Tate theorem. -/
theorem finite_two_ext [Epi (KummerExt.power Jₛ 1)]
    (realize : (KummerExt.torsion Jₛ 1 ⟶ Eₛ) ≃+
        equivariantHom (frobenius J) (frobenius E) 1) :
    Finite (Fpt.Kummer.torsionTwo (Ext.{w} Jₛ Eₛ 1)) := by
  have : Finite (torsion (geometric J) 1) := IsAbelianVariety.finite_torsionBy_geometricPoints J 2 1
  have : Finite (torsion (geometric E) 1) := IsAbelianVariety.finite_torsionBy_geometricPoints E 2 1
  have := Finite.of_equiv _ realize.symm.toEquiv
  let R := (KummerExt.boundary Jₛ Eₛ 1).range
  have : Finite R := Set.finite_range (KummerExt.boundary Jₛ Eₛ 1)
  let embed (x : Fpt.Kummer.torsionTwo (Ext.{w} Jₛ Eₛ 1)) : R := ⟨x.1,by
    apply KummerExt.boundary_cover
    have h : (2 : ℕ) • x.1 = 0 := x.2
    simpa only [pow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul] using h⟩
  exact Finite.of_injective embed (fun _ _ h => Subtype.ext (congrArg (fun y : R => y.1) h))

theorem finite_primary_ext [Epi (KummerExt.power Jₛ 1)]
    (realize : (KummerExt.torsion Jₛ 1 ⟶ Eₛ) ≃+
        equivariantHom (frobenius J) (frobenius E) 1)
    [Subsingleton (AddCommGroup.tateModule 2 (Ext.{w} Jₛ Eₛ 1))] :
    Finite (AddCommGroup.primaryComponent (Ext.{w} Jₛ Eₛ 1) 2) := by
  have := finite_two_ext J E Jₛ Eₛ realize
  exact finite_primary_of_subsingleton_tate

/-- Two-adic vanishing for the actual derived `Ext¹(Jₛ,Eₛ)` from the
rational Tate homomorphism theorem and the geometric realization on
finite torsion, using the canonical Kummer boundary at every level. -/
theorem subsingleton_tate_ext
    [∀ n : ℕ, Epi (KummerExt.power Jₛ n)]
    (span : ∀ u : AddCommGroup.tateModule 2 (geometric J) →ₗ[ℤ_[2]]
        AddCommGroup.tateModule 2 (geometric E),
      (∀ t, u (AddCommGroup.tateModule.map (frobenius J) t) = AddCommGroup.tateModule.map (frobenius E) (u t)) →
      ∃ r : ℕ, (2 : ℤ)^r • u ∈ Submodule.span ℤ_[2]
        (AddCommGroup.tateModule.map (ℓ := 2) '' (algebraic J E : Set (geometric J →+ geometric E))))
    (realize : ∀ n : ℕ, (KummerExt.torsion Jₛ n ⟶ Eₛ) ≃+
        equivariantHom (frobenius J) (frobenius E) n)
    (inc : ∀ (n : ℕ) (g : KummerExt.torsion Jₛ (n+1) ⟶ Eₛ),
      realize n (KummerExt.inclusion Jₛ n ≫ g) =
        restrict (frobenius J) (frobenius E) (Nat.le_succ n) (realize (n+1) g))
    (global : ∀ (n : ℕ) (f : J ⟶ E) [IsMonHom f], ∃ h : Jₛ ⟶ Eₛ,
      realize n (kernel.ι (KummerExt.power Jₛ n) ≫ h) = restriction f n) :
    Subsingleton (AddCommGroup.tateModule 2 (Ext.{w} Jₛ Eₛ 1)) := by
  let δ (n : ℕ) := (KummerExt.boundary Jₛ Eₛ n).comp (realize n).symm.toAddMonoidHom
  apply subsingleton_tate_of_extension_sequence J E span δ
  · intro n x
    obtain ⟨g,hg⟩ := KummerExt.boundary_cover Jₛ Eₛ n x.1 x.2
    exact ⟨realize n g,by simpa only [δ,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,
      AddEquiv.symm_apply_apply] using hg⟩
  · intro n f
    obtain ⟨g,rfl⟩ := (realize (n+1)).surjective f
    rw [← inc]
    simpa only [δ,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]
      using KummerExt.boundary_next Jₛ Eₛ n g
  · intro n f hf
    obtain ⟨h,hh⟩ := global n f
    rw [← hh]
    simpa only [δ,AddMonoidHom.comp_apply,AddEquiv.coe_toAddMonoidHom,AddEquiv.symm_apply_apply]
      using KummerExt.boundary_restriction Jₛ Eₛ n h

end
end Fpt.MilneConstant.Variety
