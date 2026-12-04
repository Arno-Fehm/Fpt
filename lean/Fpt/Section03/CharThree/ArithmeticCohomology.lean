import Fpt.Section03.General.EllipticLocalisation
import Fpt.Section03.General.SelmerExact
import Fpt.Section03.General.CompletedPlace
import Fpt.Section03.CharThree.GeometricPoints

/-! The global and local Kummer sequence for the characteristic-three short
Weierstrass models over k(T), using every closed place. The arithmetic groups
are expressed with continuous cocycles on separable closures. -/
namespace Fpt.CharThree
open Fpt.EllipticGalois Fpt.Kummer Fpt.CompletedPlace
noncomputable section
attribute [local instance] Classical.decEq

/-- Doubling is surjective on the geometric points of the short model
over the separable closure of the given field. -/
theorem geometric_doubling {K : Type} [Field K] [CharP K 3] (a b : K) (ha : a≠0) :
    Function.Surjective (nsmulAddMonoidHom (α := Points (shortModel a b) (SeparableClosure K)) 2) := by
  let S := SeparableClosure K
  change Function.Surjective (nsmulAddMonoidHom
    (α := ((shortModel a b).map (algebraMap K S)).toAffine.Point) 2)
  rw [shortModel_map]
  exact double_surjective _ _ (by simpa using (algebraMap K S).injective.ne ha)

variable {k : Type} [Field k]
private abbrev W (a b : RatFunc k) := shortModel a b
private abbrev localCoboundary (a b : RatFunc k) (P : Place k) :=
  geometricCoboundary ((W a b).map (inclusion P))
private abbrev res (a b : RatFunc k) (P : Place k) := (fieldLocalisation (W a b) (inclusion P)).hOne
private abbrev resTwo (a b : RatFunc k) (P : Place k) := (fieldLocalisation (W a b) (inclusion P)).hOneTwo

/-- The group of everywhere locally trivial H¹ classes of the elliptic curve. -/
abbrev shaGroup (a b : RatFunc k) := sha (geometricCoboundary (W a b)) (localCoboundary a b) (res a b)

variable [CharP k 3]
private theorem local_doubling (a b : RatFunc k) (ha : a ≠ 0) (P : Place k) :
    Function.Surjective (nsmulAddMonoidHom
      (α := Points ((W a b).map (inclusion P)) (SeparableClosure (FieldAt P))) 2) := by
  let : CharP (FieldAt P) 3 := charP_of_injective_ringHom (inclusion P).injective 3
  dsimp only [W]
  rw [shortModel_map]
  exact geometric_doubling _ _ (by simpa using (inclusion P).injective.ne ha)

/-- The two-Selmer group cut out by the images of the local Kummer maps. -/
abbrev selmerGroup (a b : RatFunc k) (ha : a ≠ 0) :=
  selmer (geometricCoboundary (W a b)) (localCoboundary a b) (resTwo a b) (local_doubling a b ha)

set_option synthInstance.maxHeartbeats 100000 in
/-- A global two-torsion class satisfies every local Kummer condition
exactly when its elliptic obstruction vanishes at every completion. -/
theorem mem_selmerGroup_iff_locally_trivial (a b : RatFunc k) (ha : a≠0)
    (z : HOneTwo (geometricCoboundary (W a b))) :
    z∈selmerGroup a b ha ↔ ∀ P : Place k, (fieldLocalisation (W a b) (inclusion P)).hOne
      (forget (geometricCoboundary (W a b)) z)=0 := by
  apply (mem_selmer_iff (geometricCoboundary (W a b)) (localCoboundary a b) (res a b) (resTwo a b)
    (local_doubling a b ha) (fun P => (fieldLocalisation (W a b) (inclusion P)).forget_commutes) z).trans
  simp only [sha,AddSubgroup.mem_iInf,AddMonoidHom.mem_ker,res]

set_option synthInstance.maxHeartbeats 100000 in
/-- The short exact 2-descent sequence for the actual elliptic curve over k(T).
The source is the group of rational points modulo two and the target consists
of the everywhere locally trivial cohomology classes killed by two. -/
theorem elliptic_descent_exact (a b : RatFunc k) (ha : a ≠ 0) :
    ∃ δ : modTwo (Points (W a b) (RatFunc k)) →+ selmerGroup a b ha,
      ∃ obs : selmerGroup a b ha →+ ShaTwo (geometricCoboundary (W a b)) (localCoboundary a b) (res a b),
      Function.Injective δ ∧ δ.range = obs.ker ∧ Function.Surjective obs :=
  descent_on_rational_points (geometricCoboundary (W a b)) (localCoboundary a b)
    (fun P => fieldLocalisation (W a b) (inclusion P))
    (rationalEquivFixed (W a b) (SeparableClosure (RatFunc k))) (geometric_doubling a b ha) (local_doubling a b ha)

end
end Fpt.CharThree
