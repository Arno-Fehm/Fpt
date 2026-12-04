import Fpt.Section03.General.RamificationGroups
import Fpt.Section03.General.EllipticReduction
import Fpt.Section03.General.EllipticGalois

/-! At good reduction every automorphism in the actual inertia group
leaves the reduction of an elliptic point fixed. -/
namespace Fpt.LocalRamification
noncomputable section
open IsLocalRing IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum
open WeierstrassCurve WeierstrassCurve.ReducePointAddPort Fpt.EllipticGalois
attribute [local instance] Classical.decEq

variable {K L Γ : Type*} [Field K] [Field L] [Algebra K L] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation L Γ) [IsDiscreteValuationRing v.integer]
variable (hv : ∀ (σ : L ≃ₐ[K] L) (x : L), v (σ x)=v x)

theorem normalized_le_one_iff (x : L) :
    (IsDiscreteValuationRing.maximalIdeal v.integer).valuation L x ≤ 1 ↔ v x ≤ 1 := by
  constructor
  · intro hx
    obtain ⟨r,rfl⟩ := exists_algebraMap_eq_of_valuation_le_one v.integer hx
    exact r.property
  · intro hx
    let r : v.integer := ⟨x,hx⟩
    exact valuation_le_one _ r

theorem normalized_unit_iff (x : L) :
    (IsDiscreteValuationRing.maximalIdeal v.integer).valuation L x=1 ↔ v x=1 := by
  let ν := IsDiscreteValuationRing.maximalIdeal v.integer
  constructor
  · intro h
    let r : v.integer := ⟨x,(normalized_le_one_iff v x).1 h.le⟩
    have hn : r ∉ν.asIdeal := ν.valuation_eq_one_iff_notMem.mp
      (show ν.valuation L (algebraMap v.integer L r)=1 from h)
    change r∉IsLocalRing.maximalIdeal v.integer at hn
    exact (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mp
      (by simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using hn : IsUnit r)
  · intro h
    let r : v.integer := ⟨x,h.le⟩
    have hu : IsUnit r := (Valuation.integer.integers v).isUnit_iff_valuation_eq_one.mpr h
    change ν.valuation L (algebraMap v.integer L r)=1
    apply ν.valuation_eq_one_iff_notMem.mpr
    change r∉IsLocalRing.maximalIdeal v.integer
    simpa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff] using hu

theorem reduce_inertia (W : WeierstrassCurve K) [(W.baseChange L).HasGoodReduction v.integer]
    (σ : inertia v hv) (P : Points W L) :
    Fpt.EllipticReduction.reductionHom v.integer (W.baseChange L) (σ.val • P) =
      Fpt.EllipticReduction.reductionHom v.integer (W.baseChange L) P := by
  let R := v.integer
  let w := (IsDiscreteValuationRing.maximalIdeal R).valuation L
  let E := W.baseChange L
  have int (x : L) : w (σ.val x)≤1 ↔ w x≤1 := by
    rw [normalized_le_one_iff,normalized_le_one_iff,hv]
  have coord (x : L) (hx : w x≤1) : reduceCoord R (σ.val x)=reduceCoord R x := by
    let r : R := ⟨x,(normalized_le_one_iff v x).mp hx⟩
    let r' : R := integersAction v hv σ.val r
    have hr : (algebraMap R L) r'=σ.val x := rfl
    have h : residue R r'=residue R r := by
      change residue R (integersAction v hv σ.val r)=residue R r
      rw [←residueAction_apply,show residueAction v hv σ.val=1 from σ.property]
      rfl
    exact ((hr ▸ reduceCoord_algebraMap R r').trans h).trans (reduceCoord_algebraMap R r).symm
  cases P with
  | zero => rfl
  | some x y h =>
    have h' : E.toAffine.Nonsingular (σ.val x) (σ.val y) :=
      (W.toAffine.baseChange_nonsingular σ.val.toAlgHom.injective ..).mpr h
    change reducePoint_alt R E (.some (σ.val x) (σ.val y) h') = reducePoint_alt R E (.some x y h)
    by_cases hx : w x≤1
    · have hy := valuation_le_one_of_equation R E h.1 hx
      obtain ⟨_,hP⟩ := reducePoint_some R E h hx hy
      obtain ⟨_,hσ⟩ := reducePoint_some R E h' ((int x).mpr hx) ((int y).mpr hy)
      rw [hP,hσ,Affine.Point.some.injEq]
      exact ⟨coord x hx,coord y hy⟩
    · rw [(reducePoint_some_eq_zero_iff R E h).mpr hx,
        (reducePoint_some_eq_zero_iff R E h').mpr (fun hs => hx ((int x).mp hs))]

end
end Fpt.LocalRamification
