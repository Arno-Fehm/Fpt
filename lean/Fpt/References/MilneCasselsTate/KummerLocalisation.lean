import Fpt.References.MilneCasselsTate.KummerObstruction
import Fpt.References.PoonenStoll.BoundaryNaturality

/-! Restriction of the finite-level Kummer obstruction to completions.
The same prolongation of the field embedding is used in degrees one and two. -/
namespace Fpt.MilneCasselsTate
open Fpt.PoonenStoll.Connecting Fpt.Kummer Fpt.EllipticGalois Fpt.CharThree Fpt.CompletedPlace
noncomputable section
attribute [local instance] Classical.decEq

section Fields
variable {K L : Type} [Field K] [Field L] (W : WeierstrassCurve K) (j : K →+* L)
  (m : ℕ)

private def multiplicationPresentation :
    PresentationMap Gal(SeparableClosure K/K) Gal(SeparableClosure L/L)
      (nsmulAddMonoidHom (α := Points W (SeparableClosure K)) m)
      (nsmulAddMonoidHom (α := Points (W.map j) (SeparableClosure L)) m) := by
  letI := j.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp j).toAlgebra
  let : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  let i : SeparableClosure K →ₐ[K] SeparableClosure L := IsSepClosed.lift
  letI := i.toAlgebra
  let r := restrictGalois K L (SeparableClosure K) (SeparableClosure L)
  let f := extendPoints W L (SeparableClosure K) (SeparableClosure L)
  exact {
    group := r.toMonoidHom
    group_continuous := r.continuous
    divisors := f
    divisors_continuous := continuous_of_discreteTopology
    divisors_equivariant := extendPoints_smul W L _ _
    classes := f
    classes_continuous := continuous_of_discreteTopology
    classes_equivariant := extendPoints_smul W L _ _
    commutes := fun P => (map_nsmul f m P).symm }

/-- Restriction on H² of the geometric m-torsion group. -/
def restrictKummerObstruction :
    torsionHTwo Gal(SeparableClosure K/K) (Points W (SeparableClosure K)) m →+
      torsionHTwo Gal(SeparableClosure L/L) (Points (W.map j) (SeparableClosure L)) m :=
  (multiplicationPresentation W j m).onKernelHTwo _ _

theorem restrict_multiplicationBoundary
    (onto : Function.Surjective (nsmulAddMonoidHom (α := Points W (SeparableClosure K)) m))
    (onto' : Function.Surjective (nsmulAddMonoidHom (α := Points (W.map j) (SeparableClosure L)) m))
    (x : HOne (geometricCoboundary W)) :
    restrictKummerObstruction W j m (multiplicationBoundary _ _ m onto x) =
      multiplicationBoundary _ _ m onto' ((fieldLocalisation W j).hOne x) :=
  (multiplicationPresentation W j m).connecting_natural _ _ onto onto' x
end Fields

section Sha
variable {k : Type} [Field k] [CharP k 3] (a b : RatFunc k) (ha : a ≠ 0) (n : ℕ)

/-- The everywhere locally trivial subgroup of H²(k(T), E[2ⁿ]). -/
def shaTorsionHTwo : AddSubgroup
    (torsionHTwo Gal(SeparableClosure (RatFunc k)/RatFunc k)
      (Points (shortModel a b) (SeparableClosure (RatFunc k))) (2^n)) :=
  ⨅ p : Place k, (restrictKummerObstruction (shortModel a b) (inclusion p) (2^n)).ker

theorem kummerObstruction_sha_local (x : shaGroup a b) (p : Place k) :
    restrictKummerObstruction (shortModel a b) (inclusion p) (2^n)
      (kummerObstruction a b ha n x.val) = 0 := by
  let : CharP (FieldAt p) 3 := charP_of_injective_ringHom (inclusion p).injective 3
  have localTwo : Function.Surjective (nsmulAddMonoidHom
      (α := Points ((shortModel a b).map (inclusion p)) (SeparableClosure (FieldAt p))) 2) := by
    rw [shortModel_map]
    exact geometric_doubling _ _ (by simpa using (inclusion p).injective.ne ha)
  have hx : (fieldLocalisation (shortModel a b) (inclusion p)).hOne x.val = 0 :=
    AddSubgroup.mem_iInf.mp x.property p
  exact (restrict_multiplicationBoundary (shortModel a b) (inclusion p) (2^n)
    (twoPow_surjective (geometric_doubling a b ha) n) (twoPow_surjective localTwo n) x.val).trans
      ((congrArg (multiplicationBoundary _ _ _ (twoPow_surjective localTwo n)) hx).trans (map_zero _))

/-- The finite-level Kummer boundary with the arithmetic domains restricted
to the locally trivial subgroups in degrees one and two. -/
def shaKummerObstruction : shaGroup a b →+ shaTorsionHTwo a b n :=
  ((kummerObstruction a b ha n).comp (shaGroup a b).subtype).codRestrict _ fun x =>
    AddSubgroup.mem_iInf.mpr (kummerObstruction_sha_local a b ha n x)

theorem shaKummerObstruction_eq_zero_iff (x : shaGroup a b) :
    shaKummerObstruction a b ha n x = 0 ↔
      ∃ y : HOne (geometricCoboundary (shortModel a b)), (2^n : ℕ) • y = x.val :=
  Subtype.ext_iff.trans (kummerObstruction_eq_zero_iff a b ha n x.val)

end Sha
end
end Fpt.MilneCasselsTate
