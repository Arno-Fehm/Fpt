import Fpt.References.MilneConstant.LocalCoordinates
import Fpt.References.FermatsLastTheorem.VariableChangePoints

/-! Compatibility of an isomorphism of Weierstrass models with an
embedding of their coordinate fields. -/
namespace Fpt.MilneConstant
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
variable {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]

def modelPoints {W V : WeierstrassCurve K} [W.IsElliptic]
    (C : VariableChange K) (hV : C • W = V) : V.toAffine.Point ≃+ W.toAffine.Point :=
  (Point.equivOfEq hV.symm).trans (Point.addEquivVariableChange W C)

theorem modelPoints_some {W V : WeierstrassCurve K} [W.IsElliptic]
    (C : VariableChange K) (hV : C • W = V) {x y : K} (h : V.toAffine.Nonsingular x y) :
    ∃ h', modelPoints C hV (.some x y h) =
      .some ((C.u:K)^2*x+C.r) ((C.u:K)^3*y+(C.u:K)^2*C.s*x+C.t) h' := by
  subst V
  exact ⟨_,Point.equivVariableChange_some W C h⟩

theorem modelPoints_natural {W V : WeierstrassCurve K} {W' V' : WeierstrassCurve L}
    [W.IsElliptic] [W'.IsElliptic] (j : K →+* L)
    {f : W.toAffine.Point →+ W'.toAffine.Point} (hf : OnCoordinates j f)
    {g : V.toAffine.Point →+ V'.toAffine.Point} (hg : OnCoordinates j g)
    (C : VariableChange K) (D : VariableChange L) (hD : C.map j = D)
    (hV : C • W = V) (hV' : D • W' = V') (P : V.toAffine.Point) :
    modelPoints D hV' (g P) = f (modelPoints C hV P) := by
  subst D
  cases P with
  | zero => change modelPoints _ _ (g 0) = f (modelPoints _ _ 0); rw [map_zero,map_zero,map_zero,map_zero]
  | some x y h =>
    obtain ⟨hx,ex⟩ := hg x y h
    obtain ⟨_,ee⟩ := modelPoints_some (C.map j) hV' hx
    obtain ⟨hy,ey⟩ := modelPoints_some C hV h
    obtain ⟨_,ef⟩ := hf _ _ hy
    rw [ex,ee,ey,ef,Point.some.injEq]
    simp [VariableChange.map]

end
end Fpt.MilneConstant
