import Fpt.References.PoonenStoll.OriginTwisted
import Fpt.References.PoonenStoll.CanonicalEvaluation

/-! The sum of chosen cocycles and the chosen cocycle for a sum of Sha
classes give equivariantly isomorphic function fields. The isomorphism
is translation by the point effecting the coboundary change. -/

namespace Fpt.PoonenStoll.EllipticFunction
open WeierstrassCurve WeierstrassCurve.Affine Fpt.EllipticGalois Fpt.Kummer
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq
set_option quotPrecheck false
variable {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
local notation "S" => SeparableClosure k
local notation "G" => Gal(SeparableClosure k/k)
local notation "V" => (W.toAffine⁄(SeparableClosure k))
local notation "F" => (W.toAffine⁄(SeparableClosure k)).FunctionField
variable (z w : cocycles Gal(SeparableClosure k/k) (Points W (SeparableClosure k)))
  (Q : Points W (SeparableClosure k)) (h : ∀ σ : Gal(SeparableClosure k/k), w.val σ = z.val σ + (σ • Q - Q))
local instance : (V).IsElliptic := inferInstanceAs (W.map (algebraMap k S)).IsElliptic

include h in
theorem translate_change_twist (σ : G) (f : F) :
    translateFunction V Q (twistedAction W z σ f) = twistedAction W w σ (translateFunction V Q f) := by
  have eq : Q + -z.val σ = -w.val σ + σ • Q := by rw [h]; abel
  let g := coefficientEquiv W σ f
  exact (DFunLike.congr_fun (translateFunction_add V Q (-z.val σ)) g).symm.trans <|
    (congrArg (fun P : Points W S => translateFunction V P g) eq).trans <|
    (DFunLike.congr_fun (translateFunction_add V (-w.val σ) (σ • Q)) g).trans <|
    congrArg (translateFunction V (-w.val σ)) (coefficient_translate W σ Q f).symm

end
end Fpt.PoonenStoll.EllipticFunction

namespace Fpt.PoonenStoll.HomogeneousSpace
open Fpt.Kummer Fpt.CharThree Fpt.EllipticGalois
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
variable {k : Type} [Field k] {a b : RatFunc k}

theorem representative_sum_translation (x y : shaGroup a b) :
    ∃ Q : Points (shortModel a b) (SeparableClosure (RatFunc k)), ∀ σ : Gal(SeparableClosure (RatFunc k)/RatFunc k),
      (representative a b x + representative a b y).val σ =
        (representative a b (x+y)).val σ + (σ • Q - Q) := by
  let z := representative a b (x+y)
  let w := representative a b x + representative a b y
  let ρ := QuotientAddGroup.mk' (geometricCoboundary (shortModel a b)).range
  have hz : ρ (w-z) = 0 := by
    change ρ ((representative a b x + representative a b y) - representative a b (x+y)) = 0
    rw [map_sub,map_add]
    exact sub_eq_zero.mpr ((congrArg₂ (·+·) (representative_spec a b x) (representative_spec a b y)).trans
      (representative_spec a b (x+y)).symm)
  obtain ⟨Q,hQ⟩ := (QuotientAddGroup.eq_zero_iff (w-z)).mp hz
  refine ⟨Q, fun σ => ?_⟩
  have eq := congrArg (fun c : cocycles Gal(SeparableClosure (RatFunc k)/RatFunc k)
      (Points (shortModel a b) (SeparableClosure (RatFunc k))) => c.val σ) hQ
  change σ • Q - Q = w.val σ - z.val σ at eq
  change w.val σ = z.val σ + _
  rw [eq]
  abel

end
end Fpt.PoonenStoll.HomogeneousSpace
