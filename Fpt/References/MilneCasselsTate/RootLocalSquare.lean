import Fpt.References.MilneCasselsTate.RootLocalGalois
import Fpt.References.MilneCasselsTate.RootSquareClasses

/-! If a permutation cocycle becomes a coboundary over a completion, its
square class on every orbit field is a square above that completion. The
decomposition maps may come from different prolongations. -/
namespace Fpt.MilneCasselsTate
open Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro Fpt.MilneSelmer Fpt.MilneTate
open Fpt.Kummer Fpt.MilneConstant Fpt.EllipticGalois Fpt.CompletedPlace MulAction
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000

private theorem value_conjugate {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]
    (c : cocycles G (Functions X)) {s h j : G} (eq : s*h = j*s) (r : X) (fix : h • r = r) :
    c.val h r = c.val j (s • r) := by
  have fixed : j • (s • r) = s • r := by rw [← mul_smul, ← eq, mul_smul, fix]
  have inv : j⁻¹ • (s • r) = s • r := inv_smul_eq_iff.mpr fixed.symm
  have e := congrFun ((c.property.2 s h).symm.trans ((congrArg c.val eq).trans (c.property.2 j s))) (s • r)
  change c.val s (s • r) + c.val h (s⁻¹ • (s • r)) = c.val j (s • r) + c.val s (j⁻¹ • (s • r)) at e
  rw [inv_smul_smul, inv, add_comm] at e
  exact add_right_cancel e

variable {K B D X : Type} [Field K] [Field B] [Field D] [NeZero (2 : SeparableClosure K)]
    [MulAction (Galois K) X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul (Galois K) X]
    (c : cocycles (Galois K) (Functions X)) (r : X)
local notation "H" => stabilizer (Galois K) r
local notation "L" => IntermediateField.fixedField H

theorem rootSquare_isSquare_of_coboundary (i : K →+* B) (j : B →+* D) (u : L →+* D)
    (comm : ∀ t, j (i t) = u (algebraMap K L t))
    (loc : ∃ f : Functions X, ∀ h : Galois B, c.val (fieldRestriction i h) = fieldRestriction i h • f - f)
    (a : Lˣ) (ha : QuotientGroup.mk a =
      openSubgroupSquareClassEquiv H (stabilizer_isOpen (Galois K) r) (evaluateCocycles r c)) :
    ∃ b : D, b^2 = u (a : L) := by
  let ho := stabilizer_isOpen (Galois K) r
  let e := stabilizerAbsoluteGaloisEquiv H ho
  letI : IsSepClosure L (SeparableClosure K) := ⟨inferInstance,inferInstance⟩
  let q := IsSepClosure.equiv L (SeparableClosure K) (SeparableClosure L)
  let V : WeierstrassCurve L := ⟨0,0,0,0,0⟩
  let m := canonicalLocalMap V u
  obtain ⟨t, ht⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap L (SeparableClosure K) (a : L)) 2
  obtain ⟨s, hs⟩ := rootDecomposition_conjugate H ho i j u comm
  obtain ⟨f, hf⟩ := loc
  have fixed (g : Galois D) : g (m.lift (q t)) = m.lift (q t) := by
    let h := e.symm (fieldRestriction u g)
    let v := fieldRestriction i (fieldRestriction j g)
    have eq : s * h.val = v * s := hs g
    have fix : v • (s • r) = s • r := by rw [← mul_smul, ← eq, mul_smul, h.property]
    have inv : v⁻¹ • (s • r) = s • r := inv_smul_eq_iff.mpr fix.symm
    have zero := value_conjugate c eq r h.property
    have ev := congrFun (hf (fieldRestriction j g)) (s • r)
    change c.val v (s • r) = f (v⁻¹ • (s • r)) - f (s • r) at ev
    rw [inv, sub_self] at ev
    have rt := stabilizer_fixes_square_root H ho (evaluateCocycles r c) a ha t ht h (zero.trans ev)
    have hq : q (h.val t) = (e h) (q t) := by
      change q (h.val t) = q ((openSubgroupGaloisEquiv H ho h) (q.symm (q t)))
      rw [q.symm_apply_apply, openSubgroupGaloisEquiv_apply]
    have hq' : fieldRestriction u g (q t) = q t := by
      rw [show fieldRestriction u g = e h from (e.apply_symm_apply _).symm, ← hq, rt]
    exact (m.intertwines g (q t)).symm.trans (congrArg m.lift hq')
  obtain ⟨b, hb⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fixed
  refine ⟨b, (algebraMap D (SeparableClosure D)).injective ?_⟩
  rw [map_pow, hb, ← map_pow, ← map_pow, ht, q.commutes (a : L)]
  exact canonicalLocalMap_base V u (a : L)

end
end Fpt.MilneCasselsTate
