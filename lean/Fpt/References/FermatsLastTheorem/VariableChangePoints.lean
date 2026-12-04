/-
Copyright (c) 2026 Kevin Buzzard. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Claude
Upstream source: https://github.com/ImperialCollegeLondon/FLT/blob/main/FLT/Mathlib/AlgebraicGeometry/EllipticCurve/Affine/Point.lean
Git blob 8eacfee1d4508d5c33120de5d45addbf6c7fe859. Retained for the Fpt native Mathlib version.

-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-! TauCeti supplies the change of variables on affine point groups. The
following FLT lemmas transport that equivalence across an equality of models. -/

@[expose] public section

namespace WeierstrassCurve.Affine.Point

variable {F : Type*} [Field F] [DecidableEq F]

/-- Transport of the affine point group along an equality of Weierstrass curves. -/
def equivOfEq {V V' : WeierstrassCurve F} (h : V = V') :
    V.toAffine.Point ≃+ V'.toAffine.Point := by
  subst h; exact AddEquiv.refl _

@[simp] lemma equivOfEq_some {V V' : WeierstrassCurve F} (h : V = V') {x y : F}
    (hns : V.toAffine.Nonsingular x y) :
    equivOfEq h (some x y hns) = some x y (h ▸ hns) := by
  subst h; rfl

end WeierstrassCurve.Affine.Point
