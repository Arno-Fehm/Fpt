import Fpt.References.PoonenStoll.AngularEvaluation
import Fpt.References.PoonenStoll.AngularTwisted

/-! Evaluation of a torsor function presented as an affine fraction on the
geometric Weierstrass curve. -/

open WeierstrassCurve WeierstrassCurve.Affine Fpt.Kummer Fpt.EllipticGalois
open scoped WeierstrassCurve.Affine

namespace Fpt.PoonenStoll.EllipticFunction

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Classical.decEq

private theorem baseChangedFraction {L : Type*} [Field L] [dec : DecidableEq L]
    (V : WeierstrassCurve L) [V.IsElliptic] {r s : L} (h : V.toAffine.Nonsingular r s)
    (n d : V.toAffine.CoordinateRing) (hn : AngularComponent.affineValue V h n ≠ 0)
    (hd : AngularComponent.affineValue V h d ≠ 0) :
    AngularComponent.functionLeading V.toAffine (translateFunction V
      (.some r s (V.toAffine.baseChange_self.symm ▸ h))
      (algebraMap V.toAffine.CoordinateRing _ n / algebraMap V.toAffine.CoordinateRing _ d)) =
        AngularComponent.affineValue V h n / AngularComponent.affineValue V h d := by
  obtain rfl : dec = Classical.decEq L := Subsingleton.elim _ _
  simpa only [Point.equivBaseChangeSelf_some] using
    AngularComponent.functionLeading_translate_fraction V h n d hn hd

variable {k : Type} [Field k] (W : WeierstrassCurve k) [W.IsElliptic]
local notation "S" => SeparableClosure k
local notation "V" => (W.toAffine⁄S)
local instance : (V).IsElliptic := inferInstanceAs (W.map (algebraMap k S)).IsElliptic

/-- The angular evaluation used in the Cassels–Tate local splitting agrees
with an ordinary affine fraction at every point where both factors are nonzero. -/
theorem atTorsorPoint_fraction
    (z : cocycles (Gal(S/k)) (Points W S)) {r s : S} (h : (V).Nonsingular r s)
    (f : (torsorFunctionFieldAction W z).Functions) (n d : (V).CoordinateRing)
    (presentation : f.toMul.val = algebraMap (V).CoordinateRing (V).FunctionField n /
      algebraMap (V).CoordinateRing (V).FunctionField d)
    (hn : AngularComponent.affineValue V h n ≠ 0) (hd : AngularComponent.affineValue V h d ≠ 0) :
    (atTorsorPoint W z (.some r s h) f).toMul.val =
      AngularComponent.affineValue V h n / AngularComponent.affineValue V h d := by
  change AngularComponent.functionLeading V (translateFunction V (.some r s _) f.toMul.val) = _
  rw [presentation]
  exact @baseChangedFraction S _ inferInstance V _ _ _ h n d hn hd

end
end Fpt.PoonenStoll.EllipticFunction
