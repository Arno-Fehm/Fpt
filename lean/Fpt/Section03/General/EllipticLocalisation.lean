import Fpt.Section03.General.EllipticGalois
import Fpt.Section03.General.Localisation

/-! The maps defining the local conditions on the actual elliptic Galois cohomology
groups. A chosen embedding of separable closures suffices for all coordinates. -/
namespace Fpt.EllipticGalois
noncomputable section
open WeierstrassCurve WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

private def congrPoints {F : Type*} [Field F] [DecidableEq F] {W V : WeierstrassCurve.Affine F}
    (e : W=V) : W.Point ≃+ V.Point := e ▸ AddEquiv.refl _

private theorem congrPoints_some {F : Type*} [Field F] [DecidableEq F] {W V : WeierstrassCurve.Affine F}
    (e : W=V) {x y : F} (h : W.Nonsingular x y) :
    congrPoints e (.some x y h) = .some x y (e ▸ h) := by subst V; rfl

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (L S T : Type*)
  [Field L] [Field S] [Field T] [Algebra K L] [Algebra K S] [Algebra K T]
  [Algebra L T] [Algebra S T] [IsScalarTower K S T] [IsScalarTower K L T]
  [Normal K S] [Algebra.IsAlgebraic L T] [DecidableEq S] [DecidableEq T]

omit [Algebra.IsAlgebraic L T] [DecidableEq T] in
private theorem towerModel : W.toAffine⁄T = (W.baseChange L).toAffine⁄T := by
  change W.map (algebraMap K T) = (W.map (algebraMap K L)).map (algebraMap L T)
  rw [WeierstrassCurve.map_map,IsScalarTower.algebraMap_eq K L T]

/-- Extend coordinates along S → T, with the target model defined over L. -/
def extendPoints : Points W S →+ Points (W.baseChange L) T :=
  (congrPoints (towerModel W L T)).toAddMonoidHom.comp
    (Point.map (W':=W.toAffine) (IsScalarTower.toAlgHom K S T))

omit [Normal K S] [Algebra.IsAlgebraic L T] in
/-- Extension of an affine geometric point sends both coordinates through
the specified embedding of fields. -/
theorem extendPoints_some {x y : S} (h : (W.toAffine⁄S).Nonsingular x y) :
    ∃ h' : ((W.baseChange L).toAffine⁄T).Nonsingular (algebraMap S T x) (algebraMap S T y),
      extendPoints W L S T (Point.some x y h)=Point.some _ _ h' := by
  let f := IsScalarTower.toAlgHom K S T
  have hn : (W.toAffine⁄T).Nonsingular (algebraMap S T x) (algebraMap S T y) :=
    (W.toAffine.baseChange_nonsingular f.injective ..).mpr h
  refine ⟨towerModel W L T ▸ hn,?_⟩
  change congrPoints _ (Point.map _ (Point.some x y h))=_
  simp only [Point.map_some,congrPoints_some]
  rfl

/-- Equivariance for the actual action on the geometric coordinates. -/
theorem extendPoints_smul (σ : Gal(T/L)) (P : Points W S) :
    extendPoints W L S T (Kummer.restrictGalois K L S T σ • P) = σ • extendPoints W L S T P := by
  cases P with
  | zero =>
    change extendPoints W L S T (_ • 0) = _ • extendPoints W L S T 0
    rw [smul_zero,map_zero,smul_zero]
  | some x y h =>
    change congrPoints _ (Point.map _ (Point.map _ (.some x y h))) =
      Point.map _ (congrPoints _ (Point.map _ (.some x y h)))
    simp only [Point.map_some,congrPoints_some,Point.some.injEq]
    exact ⟨Kummer.restrictGalois_apply K L S T σ x,Kummer.restrictGalois_apply K L S T σ y⟩

/-- The maps on points and crossed homomorphisms entering the Selmer and
Tate–Shafarevich groups for W. -/
def localCochainMap :
    Kummer.CochainMap (Kummer.coboundary Gal(S/K) (Points W S))
      (Kummer.coboundary Gal(T/L) (Points (W.baseChange L) T)) :=
  Kummer.localisation (Kummer.restrictGalois K L S T) (extendPoints W L S T)
    continuous_of_discreteTopology (extendPoints_smul W L S T)

end

noncomputable section
attribute [local instance] Classical.decEq
variable {K F : Type} [Field K] [Field F]

/-- Coboundary on elliptic points over the separable closure of K. -/
abbrev geometricCoboundary (W : WeierstrassCurve K) :=
  Kummer.coboundary Gal(SeparableClosure K/K) (Points W (SeparableClosure K))

/-- Localisation for an arbitrary field embedding, choosing its extension
to separable closures. In particular this applies to a completion map. -/
def fieldLocalisation (W : WeierstrassCurve K) (ι : K →+* F) :
    Kummer.CochainMap (geometricCoboundary W) (geometricCoboundary (W.map ι)) := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure F) := ((algebraMap F (SeparableClosure F)).comp ι).toAlgebra
  have : IsScalarTower K F (SeparableClosure F) := IsScalarTower.of_algebraMap_eq' rfl
  let j : SeparableClosure K →ₐ[K] SeparableClosure F := IsSepClosed.lift
  letI := j.toAlgebra
  exact localCochainMap W F (SeparableClosure K) (SeparableClosure F)

end
end Fpt.EllipticGalois
