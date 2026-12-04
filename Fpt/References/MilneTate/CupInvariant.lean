import Fpt.References.MilneTate.CupTwo
import Fpt.References.PoonenStoll.EllipticBrauerData

/-! The two-torsion part of a Brauer invariant in ℚ/ℤ has a canonical
value in 𝔽₂: the class of one half is one. -/

namespace Fpt.MilneTate
open Fpt.Kummer Fpt.PoonenStoll Fpt.PoonenStoll.Connecting
open Fpt.PoonenStoll.HomogeneousSpace
noncomputable section

abbrev rationalClass : ℚ →+ QModZ := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1:ℚ))

private def halfInt : ℤ →+ QModZ where
  toFun n := rationalClass ((n:ℚ)/2)
  map_zero' := by simp
  map_add' n m := by simp [add_div]

def halfClass : ZMod 2 →+ QModZ := ZMod.lift 2 ⟨halfInt, by
  change rationalClass ((2:ℚ)/2) = 0
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  exact ⟨1,by norm_num⟩⟩

theorem halfClass_int (n : ℤ) : halfClass (n:ZMod 2) = rationalClass ((n:ℚ)/2) :=
  ZMod.lift_coe _ _ _

private theorem half_ne_zero : halfClass 1 ≠ 0 := by
  have h1 := halfClass_int 1
  simp only [Int.cast_one] at h1
  rw [h1]
  intro h
  obtain ⟨n,hn⟩ := (QuotientAddGroup.eq_zero_iff _).mp h
  have hq : (n:ℚ) * 2 = 1 := by
    change n • (1:ℚ) = 1/2 at hn
    rw [zsmul_eq_mul,mul_one] at hn
    linarith
  have : n * 2 = 1 := by exact_mod_cast hq
  omega

def halfEquiv : ZMod 2 ≃+ torsionTwo QModZ := by
  let f := halfClass.codRestrict (torsionTwo QModZ) (fun x => by
    change 2 • halfClass x = 0
    rw [← map_nsmul, two_nsmul, ZModModule.add_self, map_zero])
  apply AddEquiv.ofBijective f
  constructor
  · intro x y he
    have eq : halfClass x = halfClass y := congrArg Subtype.val he
    have cases (u : ZMod 2) : u=0 ∨ u=1 := (by decide : ∀ w : ZMod 2, w=0 ∨ w=1) u
    rcases cases x with rfl | rfl <;> rcases cases y with rfl | rfl <;>
      first | rfl | simp [half_ne_zero, Ne.symm half_ne_zero] at eq
  · rintro ⟨z,hz⟩
    obtain ⟨q,rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1:ℚ)) z
    change 2 • rationalClass q = 0 at hz
    rw [← map_nsmul] at hz
    obtain ⟨n,hn⟩ := (QuotientAddGroup.eq_zero_iff _).mp hz
    refine ⟨(n:ZMod 2),Subtype.ext ?_⟩
    change halfClass (n:ZMod 2) = rationalClass q
    rw [halfClass_int]
    apply congrArg rationalClass
    change n • (1:ℚ) = 2 • q at hn
    rw [zsmul_eq_mul,mul_one,two_nsmul] at hn
    linarith

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

theorem two_smul_sign_class (c : hTwo G MuTwo) : 2 • c = 0 := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective
    (differential : C(G,MuTwo) →+ twoCocycles G MuTwo).range c
  rw [← map_nsmul, ← map_zero (QuotientAddGroup.mk' _)]
  apply congrArg; apply Subtype.ext; apply ContinuousMap.ext; intro x
  change 2 • (u.val x : ZMod 2) = 0
  exact (by decide : ∀ w : ZMod 2, 2 • w = 0) (u.val x)

def signToBrauerTwo (K : Type*) [Field K] :
    hTwo Gal(SeparableClosure K/K) MuTwo →+ torsionTwo (Brauer.Group K) :=
  (signToBrauer K).codRestrict _ (fun x => by
    change 2 • signToBrauer K x = 0
    rw [← map_nsmul,two_smul_sign_class,map_zero])

/-- Convert the restriction of a ℚ/ℤ-valued invariant to two-torsion
into the unique bit with the same half-integer invariant. -/
def invariantOnTwo {A : Type*} [AddCommGroup A] (inv : A →+ QModZ) :
    torsionTwo A →+ ZMod 2 :=
  halfEquiv.symm.toAddMonoidHom.comp ((inv.comp (torsionTwo A).subtype).codRestrict _ (fun x => by
    change 2 • inv x.val = 0
    rw [← map_nsmul,show 2 • x.val = 0 from x.property,map_zero]))

theorem halfClass_invariantOnTwo {A : Type*} [AddCommGroup A] (inv : A →+ QModZ) (u : torsionTwo A) :
    halfClass (invariantOnTwo inv u) = inv u.val :=
  congrArg Subtype.val (halfEquiv.apply_symm_apply _)

end
end Fpt.MilneTate
