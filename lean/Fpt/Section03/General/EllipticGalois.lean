import Fpt.Section03.General.FiniteRestriction
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Galois.Infinite

/-! Rational and geometric points in the Galois modules used for descent.
The point group carries its discrete topology. Its Galois action is continuous
because an affine point is determined by two algebraic coordinates. -/
namespace Fpt.EllipticGalois
noncomputable section
open WeierstrassCurve
open WeierstrassCurve.Affine
open scoped WeierstrassCurve.Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve K)
  (L : Type*) [Field L] [Algebra K L]

/-- The group of L-points of W, with the discrete topology used in Galois cohomology. -/
def Points := (W.toAffine⁄L).Point
instance [DecidableEq L] : AddCommGroup (Points W L) := inferInstanceAs (AddCommGroup (W.toAffine⁄L).Point)
instance : TopologicalSpace (Points W L) := ⊥
instance : DiscreteTopology (Points W L) := ⟨rfl⟩

instance [DecidableEq L] : DistribMulAction Gal(L/K) (Points W L) where
  smul σ P := Point.map (W':=W.toAffine) σ.toAlgHom P
  one_smul P := by cases P <;> rfl
  mul_smul σ τ P := by cases P <;> rfl
  smul_zero σ := (Point.map (W':=W.toAffine) σ.toAlgHom).map_zero
  smul_add σ := (Point.map (W':=W.toAffine) σ.toAlgHom).map_add

instance [DecidableEq L] [Algebra.IsIntegral K L] : ContinuousSMul Gal(L/K) (Points W L) := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  rintro (_ | ⟨x,y,h⟩)
  · change IsOpen {σ : Gal(L/K) | σ • (0 : Points W L) = 0}
    simpa only [smul_zero,Set.ofPred_true] using (isOpen_univ : IsOpen (Set.univ : Set Gal(L/K)))
  · convert (stabilizer_isOpen_of_isIntegral (K:=K) x).inter (stabilizer_isOpen_of_isIntegral (K:=K) y) using 1
    ext σ
    change Point.some (σ.toAlgHom x) (σ.toAlgHom y) _ = Point.some x y h ↔ σ.toAlgHom x=x ∧ σ.toAlgHom y=y
    constructor
    · exact fun e => Point.some.inj e
    · rintro ⟨hx,hy⟩
      congr

variable [DecidableEq K] [DecidableEq L] [Algebra.IsIntegral K L]

/-- Rational points give fixed points in the geometric Galois module. -/
def rationalToFixed : Points W K →+ (Kummer.coboundary Gal(L/K) (Points W L)).ker :=
  (show Points W K →+ Points W L from Point.baseChange (W':=W.toAffine) K L).codRestrict _ (by
    intro P
    apply (Kummer.fixed_iff Gal(L/K) (Points W L) _).mpr
    intro σ
    exact Point.map_baseChange σ.toAlgHom P)

/-- Over a Galois extension these are precisely all the fixed geometric points. -/
theorem rationalToFixed_bijective [IsGalois K L] : Function.Bijective (rationalToFixed W L) := by
  constructor
  · intro x y h
    exact Point.map_injective (Algebra.ofId K L) (congrArg Subtype.val h)
  · rintro ⟨P,hP⟩
    have h := (Kummer.fixed_iff ..).mp hP
    rcases P with (_ | ⟨x,y,hxy⟩)
    · exact ⟨0,Subtype.ext rfl⟩
    have hcoord (σ : Gal(L/K)) : σ x=x ∧ σ y=y := by
      exact Point.some.inj (h σ)
    obtain ⟨u,hu⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr (fun σ => (hcoord σ).1)
    obtain ⟨v,hv⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr (fun σ => (hcoord σ).2)
    subst x; subst y
    have hp : (W.toAffine⁄K).Nonsingular u v :=
      (W.toAffine.baseChange_nonsingular (Algebra.ofId K L).injective ..).mp hxy
    exact ⟨.some _ _ hp,Subtype.ext rfl⟩

/-- The additive identification of rational and Galois-invariant points. -/
def rationalEquivFixed [IsGalois K L] :
    Points W K ≃+ (Kummer.coboundary Gal(L/K) (Points W L)).ker :=
  AddEquiv.ofBijective _ (rationalToFixed_bijective W L)

end
end Fpt.EllipticGalois
