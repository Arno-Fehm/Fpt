import Fpt.References.PoonenStoll.AngularTwisted
import Fpt.References.PoonenStoll.HalfTorsorPullback
import Fpt.References.MilneTate.CupTwo

/-! On a local half-torsor the scalar differential of a function cochain
with the prescribed deck-translation character evaluates to the Weil cup. -/

namespace Fpt.PoonenStoll.EllipticFunction
open Fpt.Kummer Fpt.EllipticGalois Fpt.MilneTate
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 350000
set_option synthInstance.maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [kField : Field K] (W : WeierstrassCurve K) [elliptic : W.IsElliptic]
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(Ks/K)
local notation "A" => Points W Ks
private def scalarSign : MuTwo →+ Brauer.Scalars K := muTwoSign Ks

private def scalarClass (u : @ScalarTwoCocycle K kField) : Brauer.Group K :=
  QuotientAddGroup.mk' _ u

private def twoClass (w : torsionTwo (cocycles G A)) : HOneTwo (geometricCoboundary W) :=
  QuotientAddGroup.mk' (boundaryTwo (geometricCoboundary W)).range w

variable [IsAddKleinFour (torsionTwo (Points W (SeparableClosure K)))]

/-- The cup of the local half with the marked class is the class of the
scalar differential. -/
theorem signToBrauer_twoCup_eq_scalar_differential (z : cocycles G A)
    {P Q : A}
    (fixed : Divisor.IsFixedPoint (show cocycles G A from (2 : ℕ) • z) P)
    (hQ : (2 : ℕ) • Q = P)
    (f : @FunctionCochain K kField W elliptic z)
    (u : @ScalarTwoCocycle K kField)
    (hu : @IsScalarDifferential K kField W elliptic z f u)
    (w : torsionTwo (cocycles G A))
    (ratio : ∀ (h : G) (S : torsionTwo A),
      @TranslationScales K kField W elliptic z S.val (f h)
        (scalarSign (K := K) (weilTwo (torsionTwo A) S ((torsionCocyclesEquiv G A w).val h)))) :
    signToBrauer K (twoCup G A (twoClass W (Divisor.localHalfCocycle z fixed hQ))
      (twoClass W w)) = scalarClass u := by
  let c := Divisor.localHalfCocycle z fixed hQ
  let b := cupCocycle (weilTwo (torsionTwo A)) weilTwo_equivariant
    (torsionCocyclesEquiv G A c) (torsionCocyclesEquiv G A w)
  let signs := scalarSign (K := K)
  let signeq (g : G) (x : MuTwo) : signs (g • x) = g • signs x := by
    change signs x = g • signs x
    apply congrArg Additive.ofMul
    apply Units.ext
    exact (Fpt.MilneLocalEuler.signUnit_map g.toRingHom (Multiplicative.ofAdd x)).symm
  let b' := Connecting.mapTwoCocycles (ContinuousMonoidHom.id G) signs
    continuous_of_discreteTopology signeq b
  have eq : u - Connecting.differential (atTorsorPointCochain W z Q f) = b' := by
    apply Subtype.ext
    apply ContinuousMap.ext
    rintro ⟨g,h⟩
    let cG := (torsionCocyclesEquiv G A c).val g
    let wH := (torsionCocyclesEquiv G A w).val h
    let R : A := g⁻¹ • (Q - z.val g)
    let S : torsionTwo A := g⁻¹ • cG
    have moved : z.val g + g • Q = Q + cG.val := by
      simpa only [add_zero, ZeroMemClass.coe_zero, smul_zero] using
        Divisor.localHalfCocycle_fibre_action z fixed hQ g 0
    have hR : z.val g + g • R = Q := by
      dsimp [R]
      rw [smul_inv_smul]
      abel
    have hS : g • S = cG := smul_inv_smul g cG
    have hRT : z.val g + g • (R + S.val) = z.val g + g • Q := by
      rw [smul_add, ← add_assoc, hR, moved]
      exact congrArg (fun t : torsionTwo A => Q + t.val) hS
    let s := weilTwo (torsionTwo A) S wH
    have key := scalar_differential_defect_of_translate W z Q f g h
      (u.val (g,h)) (signs s) (hu g h) R S.val hR hRT (ratio h S)
    have hs : s = weilTwo (torsionTwo A) cG (g • wH) := by
      simpa only [hS, smul_muTwo] using (weilTwo_equivariant g S wH).symm
    change u.val (g,h) - (Connecting.differential (atTorsorPointCochain W z Q f)).val (g,h) =
      signs (weilTwo (torsionTwo A) cG (g • wH))
    have neg_s : -s = s := (by decide : ∀ x : ZMod 2, -x = x) s
    exact key.trans (by rw [← signeq, smul_muTwo, ← map_neg, neg_s, hs])
  have hclass : (QuotientAddGroup.mk' _ b' : Brauer.Group K) = QuotientAddGroup.mk' _ u := by
    rw [← eq, map_sub, sub_eq_self]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨_, rfl⟩
  change signToBrauer K (twoCup G A (twoClass W c) (twoClass W w)) = _
  unfold twoClass
  rw [twoCup_mk]
  exact hclass

end
end Fpt.PoonenStoll.EllipticFunction
