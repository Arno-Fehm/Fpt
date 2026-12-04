import Fpt.References.PoonenStoll.ProductRigidification
import Fpt.References.PoonenStoll.OriginChordFunctions

/-! The normalized Miller function of two points is symmetric and
satisfies the cocycle identity as an equality of rational functions.
The identities include tangencies, opposite points and the origin. -/

namespace Fpt.PoonenStoll.Divisor
open Fpt.Kummer
noncomputable section
variable {G A : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
  (z : cocycles G A)

theorem chord_comm (P Q : A) : chord z P Q = chord z Q P := by
  apply Subtype.ext
  apply Subtype.ext
  change point z P + point z Q - point z (P + Q) - point z 0 = _
  rw [add_comm P Q, add_comm (point z P) (point z Q)]
  rfl

theorem chord_cocycle (P Q R : A) :
    chord z P Q + chord z (P+Q) R = chord z Q R + chord z P (Q+R) := by
  apply Subtype.ext
  apply Subtype.ext
  change (point z P + point z Q - point z (P+Q) - point z 0) +
    (point z (P+Q) + point z R - point z ((P+Q)+R) - point z 0) =
    (point z Q + point z R - point z (Q+R) - point z 0) +
    (point z P + point z (Q+R) - point z (P+(Q+R)) - point z 0)
  rw [add_assoc P Q R]
  abel

end
end Fpt.PoonenStoll.Divisor

namespace Fpt.PoonenStoll.PrincipalDivisors
open WeierstrassCurve.Affine Fpt.Kummer Divisor
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve.Affine K)

def millerFunction (P Q : W.Point) : W.FunctionFieldˣ := rigidifyUnit W (chordFunction W P Q)

variable {G : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace W.Point]
  [IsTopologicalAddGroup W.Point] [DistribMulAction G W.Point] (z : cocycles G W.Point)

theorem millerFunction_eq (P Q : W.Point) :
    millerFunction W P Q = rigidify W (functionOfPrincipalDivisor W z (chord z P Q)).toMul := by
  rw [functionOfPrincipalDivisor_chord]
  rfl

include z in
theorem millerFunction_comm (P Q : W.Point) : millerFunction W P Q = millerFunction W Q P := by
  rw [millerFunction_eq W z P Q, chord_comm, ← millerFunction_eq]

include z in
theorem millerFunction_cocycle (P Q R : W.Point) :
    millerFunction W P Q * millerFunction W (P+Q) R = millerFunction W Q R * millerFunction W P (Q+R) := by
  let m := (rigidify W).toAdditive.comp (functionOfPrincipalDivisor W z)
  have h := (m.map_add (chord z P Q) (chord z (P+Q) R)).symm.trans <|
    (congrArg m (chord_cocycle z P Q R)).trans (m.map_add (chord z Q R) (chord z P (Q+R)))
  simp only [millerFunction_eq W z]
  exact congrArg Additive.toMul h

end
end Fpt.PoonenStoll.PrincipalDivisors
