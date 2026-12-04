import Fpt.Section03.General.ContinuousKummer
import WeilConjectures.GroupTheory.TateModule

/-! Sah's calculation on arithmetic cocycles that vanish on the geometric subgroup. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open AddCommGroup Fpt.Kummer

variable {G D A : Type*} [Group G] [TopologicalSpace G] [CommGroup D]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [DistribMulAction G A] [ContinuousSMul G A]

/-- In an abelian quotient, an element acting by an integer on the values of a cocycle
gives an explicit primitive after multiplication by that integer minus one. -/
theorem sah_coboundary (degree : G →* D) (z : cocycles G A) (s : G) (r : ℤ)
    (vanish : ∀ g, degree g = 1 → z.1 g = 0)
    (scalar : ∀ g, s • z.1 g = r • z.1 g) :
    coboundary G A (z.1 s) = (r - 1) • z := by
  apply Subtype.ext
  funext g
  have hdeg : degree ((g*s)⁻¹*(s*g)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, mul_comm (degree s) (degree g), inv_mul_cancel]
  have eq := z.2.2 (g*s) ((g*s)⁻¹*(s*g))
  rw [mul_inv_cancel_left, vanish _ hdeg, smul_zero, add_zero, z.2.2, z.2.2, scalar] at eq
  change g • z.1 s - z.1 s = (r - 1) • z.1 g
  rw [sub_smul, one_smul, sub_eq_sub_iff_add_eq_add]
  exact (add_comm _ _).trans (eq.symm.trans (add_comm _ _))

/-- The corresponding arithmetic kernel vanishes on the Tate module. A uniform nonzero
annihilator kills the entire inverse system, which is torsion-free over the 2-adic integers. -/
theorem towerClass_zero_of_sah (degree : G →* D) (z : tateModule 2 (cocycles G A))
    (s : G) (r : ℤ) (hr : r ≠ 1)
    (vanish : ∀ n g, degree g = 1 → (z.1 n).1 g = 0)
    (scalar : ∀ n g, s • (z.1 n).1 g = r • (z.1 n).1 g) :
    tateModule.map (QuotientAddGroup.mk' (coboundary G A).range) z = 0 := by
  let t := tateModule.map (QuotientAddGroup.mk' (coboundary G A).range) z
  have killed : (r-1) • t = 0 := by
    apply Subtype.ext
    funext n
    change (r-1) • QuotientAddGroup.mk' (coboundary G A).range (z.1 n) = 0
    rw [← map_zsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, sah_coboundary degree _ s r (vanish n) (scalar n)⟩
  rw [← Int.cast_smul_eq_zsmul ℤ_[2]] at killed
  exact (smul_eq_zero.mp killed).resolve_left (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hr))

end
end Fpt.MilneConstant.ShaTate
