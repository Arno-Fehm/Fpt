import Fpt.Section03.General.EllipticLocalisation

/-! A change of coefficient field sends the two coordinates of a geometric
point through the field embedding. Recording this property lets one compare
the maps through different intermediate fields and Weierstrass models. -/
namespace Fpt.MilneConstant
open WeierstrassCurve WeierstrassCurve.Affine Fpt.EllipticGalois
open scoped WeierstrassCurve.Affine
noncomputable section
attribute [local instance] Classical.decEq

variable {K L M : Type} [Field K] [Field L] [Field M]
  [DecidableEq K] [DecidableEq L] [DecidableEq M]
  {W : WeierstrassCurve K} {V : WeierstrassCurve L} {U : WeierstrassCurve M}

def OnCoordinates (j : K →+* L) (f : W.toAffine.Point →+ V.toAffine.Point) : Prop :=
  ∀ x y (h : W.toAffine.Nonsingular x y), ∃ h',
    f (.some x y h) = .some (j x) (j y) h'

theorem OnCoordinates.congr {i j : K →+* L} {f g : W.toAffine.Point →+ V.toAffine.Point}
    (hf : OnCoordinates i f) (hg : OnCoordinates j g) (eq : ∀ x, i x = j x) :
    f = g := by
  ext P
  cases P with
  | zero => exact (map_zero f).trans (map_zero g).symm
  | some x y h =>
    obtain ⟨_,ef⟩ := hf x y h
    obtain ⟨_,eg⟩ := hg x y h
    rw [ef,eg]
    simp only [Point.some.injEq]
    exact ⟨eq x,eq y⟩

theorem OnCoordinates.comp {i : K →+* L} {j : L →+* M}
    {f : W.toAffine.Point →+ V.toAffine.Point} {g : V.toAffine.Point →+ U.toAffine.Point}
    (hg : OnCoordinates j g) (hf : OnCoordinates i f) :
    OnCoordinates (j.comp i) (g.comp f) := by
  intro x y h
  obtain ⟨h',ef⟩ := hf x y h
  obtain ⟨h'',eg⟩ := hg _ _ h'
  exact ⟨h'',by rw [AddMonoidHom.comp_apply,ef,eg]; rfl⟩

def mapCoordinates (j : K →+* L) (e : W.map j = V) : W.toAffine.Point →+ V.toAffine.Point := by
  subst V
  letI := j.toAlgebra
  exact Point.baseChange (W' := W.toAffine) K L

theorem mapCoordinates_spec (j : K →+* L) (e : W.map j = V) :
    OnCoordinates j (mapCoordinates j e) := by
  subst V
  intro x y h
  exact ⟨_,rfl⟩

variable (W : WeierstrassCurve K)
abbrev geometricModel := W.map (algebraMap K (SeparableClosure K))

def galoisPoints (s : Gal(SeparableClosure K/K)) :
    (geometricModel W).toAffine.Point →+ (geometricModel W).toAffine.Point :=
  Point.map (W':=W.toAffine) s.toAlgHom

omit [DecidableEq K] in
theorem galoisPoints_spec (s : Gal(SeparableClosure K/K)) :
    OnCoordinates s.toRingHom (galoisPoints W s) := by
  intro x y h
  exact ⟨_,rfl⟩

end
end Fpt.MilneConstant
