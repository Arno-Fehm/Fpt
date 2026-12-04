import Fpt.References.MilneTate.BrauerKummerExact
import Fpt.References.MilneTate.CupInvariant
import Fpt.References.MilneTate.WeilTwoSigns
import Fpt.References.MilneTate.LocalHilbertNinety

/-! The Kummer sequence identifies second cohomology with sign
coefficients with the two-torsion of the cohomological Brauer group.
All cochains here are continuous on the absolute Galois group. -/
namespace Fpt.MilneTate
open Fpt.PoonenStoll Fpt.PoonenStoll.Connecting Fpt.Kummer
noncomputable section
variable (K : Type*) [Field K]
local notation "S" => SeparableClosure K
local notation "G" => Gal(S/K)
local notation "A" => Brauer.Scalars K

private abbrev signInclusion : MuTwo →+ A := muTwoSign S
private abbrev twice : A →+ A := 2 • AddMonoidHom.id A

private theorem sign_equivariant (g : G) (s : MuTwo) :
    signInclusion K (g • s) = g • signInclusion K s := by
  apply Units.ext
  exact (Fpt.MilneLocalEuler.signUnit_map g.toRingHom (Multiplicative.ofAdd s)).symm

private theorem twice_equivariant (g : G) (x : A) :
    twice K (g • x) = g • twice K x := by
  change 2 • (g • x) = g • (2 • x)
  rw [two_nsmul,two_nsmul,smul_add]

private theorem brauer_hilbert90 (c : C(G,A)) (hc : ∀ g h, c g + g • c h = c (g*h)) :
    ∃ b : A, ∀ g, c g = g • b - b := by
  have ho : IsOpen {g : G | c g = 0} := c.continuous.isOpen_preimage ({0} : Set A) (isOpen_discrete _)
  obtain ⟨b,hb⟩ := continuous_hilbert90 (fun g : G => (c g).toMul)
    (fun g h => by
      rw [← hc]
      change ((c g).toMul : S) * g ((c h).toMul : S) = _
      rw [mul_comm]) ho
  refine ⟨Additive.ofMul b,fun g => congrArg Additive.ofMul (Units.ext ?_)⟩
  rw [Units.val_div_eq_div_val]
  exact (hb g).symm

variable [NeZero (2:SeparableClosure K)]

private theorem sign_injective : Function.Injective (signInclusion K) := by
  intro s t h
  exact (signToRoots_bijective S).1 (Subtype.ext (congrArg Additive.toMul h) :
    signToRoots S (Multiplicative.ofAdd s) = signToRoots S (Multiplicative.ofAdd t))

private theorem twice_surjective : Function.Surjective (twice K) := by
  intro u
  obtain ⟨t,ht⟩ := IsSepClosed.exists_pow_nat_eq (u.toMul:S) 2
  have hn : t ≠ 0 := by intro h; exact u.toMul.ne_zero (by simpa [h] using ht.symm)
  refine ⟨Additive.ofMul (Units.mk0 t hn),congrArg Additive.ofMul (Units.ext ?_)⟩
  exact ht

private theorem sign_exact : (signInclusion K).range = (twice K).ker := by
  ext u
  constructor
  · rintro ⟨s,rfl⟩
    change (Additive.ofMul _ : A) = 0
    exact congrArg Additive.ofMul (Units.ext (Fpt.MilneLocalEuler.signUnit_sq S (Multiplicative.ofAdd s)))
  · intro hu
    let r : rootsOfUnity 2 S := ⟨u.toMul,(mem_rootsOfUnity' 2 _).mpr
      (congrArg (fun w : A => (w.toMul : S)) (show twice K u = 0 from hu))⟩
    let s := (muTwoRootsEquiv S).symm (Additive.ofMul r)
    refine ⟨s,?_⟩
    exact congrArg (fun z : Additive (rootsOfUnity 2 S) => Additive.ofMul z.toMul.val)
      ((muTwoRootsEquiv S).apply_symm_apply (Additive.ofMul r))

private theorem mapHTwo_twice (x : Brauer.Group K) :
    mapHTwo (ContinuousMonoidHom.id G) (twice K) continuous_of_discreteTopology
      (twice_equivariant K) x = 2 • x := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (differential : C(G,A) →+ _).range x
  change QuotientAddGroup.mk' (differential : C(G,A) →+ _).range
    (mapTwoCocycles (ContinuousMonoidHom.id G) (twice K) continuous_of_discreteTopology
      (twice_equivariant K) z) = 2 • QuotientAddGroup.mk' _ z
  rw [← map_nsmul]
  apply congrArg
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  rfl

/-- In characteristic different from two, passage from signs to
separable-closure scalars is injective in degree two. -/
theorem signToBrauer_injective : Function.Injective (signToBrauer K) :=
  injective_mapHTwo_of_hOne_zero (signInclusion K) (twice K) (sign_equivariant K)
    (twice_equivariant K) (sign_injective K) (twice_surjective K) (sign_exact K) (brauer_hilbert90 K)

/-- Every class killed by two is represented by a continuous sign-valued cocycle. -/
theorem signToBrauerTwo_surjective : Function.Surjective (signToBrauerTwo K) := by
  intro z
  have e := range_mapHTwo_eq_ker (signInclusion K) (twice K) (sign_equivariant K)
    (twice_equivariant K) (sign_injective K) (twice_surjective K) (sign_exact K)
  have hz : z.val ∈ (signToBrauer K).range := by
    rw [show (signToBrauer K).range = _ from e]
    exact (mapHTwo_twice K z.val).trans z.property
  obtain ⟨c,hc⟩ := hz
  exact ⟨c,Subtype.ext hc⟩

def signBrauerEquiv : hTwo G MuTwo ≃+ torsionTwo (Brauer.Group K) :=
  AddEquiv.ofBijective (signToBrauerTwo K) ⟨fun _ _ h => signToBrauer_injective K
    (congrArg Subtype.val h),signToBrauerTwo_surjective K⟩

end
end Fpt.MilneTate
