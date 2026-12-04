import Fpt.References.MilneConstant.ShaGeometricPointCharacter

/-! The integral Tate-module realization criterion for the arithmetic
Sha tower. Arbitrary 2-adic coefficients in a finite span of actual
Kummer characters can be used, with a single field of definition. -/
namespace Fpt.MilneConstant.ShaTate
open AddCommGroup Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
noncomputable section
attribute [local instance] Classical.decEq

variable (k : Type) {D : Type} [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
  [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "E₀" => constantModel D
local notation "G" => Galois D
local notation "A" => GeometricPoints E₀
local notation "H" => geometricSubgroup k (E:=D)

theorem subsingleton_constantSha_of_point_character_span
    (realization : ∀ z : tateModule 2 (cocycles G A),
      (∀ (w : AlgebraicCurve.Place k D) (n : ℕ), ∃ P,
        geometricCoboundary ((E₀).map (completionInclusion w)) P =
          (fieldLocalisation E₀ (completionInclusion w)).cocycles (z.1 n)) →
      ∃ e : ℤ, e ≠ 0 ∧ e • (fun h : H => evaluateTower z h.val) ∈
        Submodule.span ℤ_[2] (Set.range (geometricPointCharacter k (D:=D)))) :
    Subsingleton (tateModule 2 (absoluteSha k E₀)) := by
  apply subsingleton_constantSha_of_finite_point_span k
  intro z localSol
  obtain ⟨e,he,hspan⟩ := realization z localSol
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hspan
  let s := c.support
  let p : Fin (Fintype.card s) → A := fun i => ((Fintype.equivFin s).symm i).val.val
  refine ⟨_,p,e,he,fun n => ?_⟩
  choose b hb using fun a : fixedGeometricPoints k (D:=D) => exists_geometricPoint_division a.val n
  let coeff (a : fixedGeometricPoints k (D:=D)) : ℤ := ((c a).appr n : ℕ)
  let P := ∑ a ∈ s, coeff a • b a
  refine ⟨P,?_,fun h => ?_⟩
  · change (2:ℤ)^n • (∑ a ∈ s, coeff a • b a) ∈ _
    rw [Finset.smul_sum]
    apply AddSubgroup.sum_mem
    intro a ha
    rw [smul_comm, hb]
    refine AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _
    exact ⟨(Fintype.equivFin s) ⟨a,ha⟩, congrArg (fun x : s => x.val.val)
      ((Fintype.equivFin s).symm_apply_apply ⟨a,ha⟩)⟩
  · let ev : ((H) → tateModule 2 A) →+ A :=
      ((Pi.evalAddMonoidHom (fun _ : ℕ => A) n).comp (tateModule 2 A).subtype).comp
        (Pi.evalAddMonoidHom (fun _ : H => tateModule 2 A) h)
    have eq := congrArg ev hc
    change ev (∑ a ∈ s, c a • geometricPointCharacter k a) = ev (e • _) at eq
    rw [map_sum, map_zsmul] at eq
    refine eq.symm.trans ?_
    change (∑ a ∈ s, (coeff a) • ((geometricPointCharacter k a h).val n)) =
      h.val • (∑ a ∈ s, coeff a • b a) - ∑ a ∈ s, coeff a • b a
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [geometricPointCharacter_at k a h n (b a) (hb a), smul_sub, smul_comm (coeff a)]

end
end Fpt.MilneConstant.ShaTate
