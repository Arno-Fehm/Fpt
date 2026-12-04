import Fpt.References.MilneConstant.ShaWeilCurveMapPicard
import Mathlib.NumberTheory.Padics.RingHoms

/-! A finite 2-adic linear combination of curve pullbacks may be
restricted to the dominant maps, independently of the level. -/
namespace Fpt.MilneConstant.ShaTate
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C Y : Scheme.{u}}
    [C.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [IsIntegral C] [IsIntegral Y] [IsProper (C ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of k))]

theorem exists_dominant_picard_sum {m : ℕ} (q : Fin m → (C ⟶ Y)) (c : Fin m → ℤ_[2])
    (hbase : ∀ i, (q i).IsOver (Spec (.of k))) :
    ∃ (s : ℕ) (g : Fin s → (C ⟶ Y)) (b : Fin s → ℤ_[2]),
      (∀ j, IsDominant (g j)) ∧ (∀ j, (g j).IsOver (Spec (.of k))) ∧
      ∀ n (L : Additive Y.Pic), (∑ i, (c i).appr n • (Pic.mapHom (q i)).toAdditive L) =
        ∑ j, (b j).appr n • (Pic.mapHom (g j)).toAdditive L := by
  classical
  let e := (Fintype.equivFin {i : Fin m // IsDominant (q i)}).symm
  refine ⟨_,fun j => q (e j).val,fun j => c (e j).val,fun j => (e j).property,fun j => hbase _,?_⟩
  intro n L
  let term (i : Fin m) := (c i).appr n • (Pic.mapHom (q i)).toAdditive L
  have zero (i : {i : Fin m // ¬ IsDominant (q i)}) : term i.val = 0 := by
    have := hbase i.val
    rcases curveMap_finiteFlat_or_zero_picard (k:=k) (q i.val) with ⟨h,_,_⟩ | vanish
    · exact (i.property h).elim
    · dsimp only [term]
      rw [vanish,AddMonoidHom.zero_apply,smul_zero]
  calc
    _ = (∑ i : {i : Fin m // IsDominant (q i)}, term i.val) + ∑ i : {i : Fin m // ¬ IsDominant (q i)}, term i.val :=
      (Fintype.sum_subtype_add_sum_subtype (fun i => IsDominant (q i)) term).symm
    _ = ∑ i : {i : Fin m // IsDominant (q i)}, term i.val := by simp [zero]
    _ = _ := (e.sum_comp (fun j => term j.val)).symm

end
end Fpt.MilneConstant.ShaTate
