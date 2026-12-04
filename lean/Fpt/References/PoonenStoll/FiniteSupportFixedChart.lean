import Fpt.References.PoonenStoll.GeometricChartAvoidance
import Fpt.References.PoonenStoll.FiniteSupportPlaceModel
import Fpt.References.PoonenStoll.EllipticBrauerData
import Fpt.References.PoonenStoll.OriginLocalisation

/-! At a sufficiently large good place, a locally soluble torsor admits
an integral affine point avoiding any prescribed finite family of charts. -/
namespace Fpt.PoonenStoll.GeometricModel
open Fpt.CharThree Fpt.CompletedPlace Fpt.EllipticGalois Fpt.Kummer
open Fpt.EllipticReduction HomogeneousSpace WeierstrassCurve IsLocalRing Polynomial
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

private def rationalImage {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (R : W.toAffine.Point) : Points W L :=
  pointMap (algebraMap K L) W R

private theorem smul_rationalImage {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (R : W.toAffine.Point) (g : Gal(L/K)) :
    g • rationalImage (L := L) W R = rationalImage (L := L) W R :=
  WeierstrassCurve.Affine.Point.map_baseChange (W' := W.toAffine) g.toAlgHom R

private theorem geometric_add_eq {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : WeierstrassCurve K) (d e : DecidableEq L) (P Q : Points W L) :
    (@instAddCommGroupPointsOfDecidableEq K _ W L _ _ d).add P Q =
      (@Affine.Point.instAdd L _ (W.map (algebraMap K L)).toAffine e).add P Q := by
  obtain rfl : d = e := Subsingleton.elim _ _
  rfl

variable {k : Type} [Field k] [CharP k 3] [Finite k] {p : Place k} {a b : RatFunc k}

/-- Choose the affine representative simultaneously for all the charts.
The numerical hypothesis involves only their weighted degrees and the
size of the residue field of the completion. -/
theorem exists_sha_fixed_chart_point (ha : a ≠ 0) (x : shaGroup a b)
    (goodA : p.val a = 1) (goodB : p.val b ≤ 1) {ι : Type} [Fintype ι]
    (A B : ι → (ResidueField (geometricValue p).valuationSubring)[X])
    (nonzero : ∀ i, A i ≠ 0 ∨ B i ≠ 0)
    (large : 4 * (2 * (∑ i, max (2 * (A i).natDegree) (3 + 2 * (B i).natDegree)) + 2) ≤
      Nat.card (ResidueField (localValue p).valuationSubring)) :
    ∃ (X Y : (geometricValue p).valuationSubring)
      (H : (geometricCurve p a b).toAffine.Nonsingular (X : SeparableClosure (FieldAt p))
        (Y : SeparableClosure (FieldAt p))),
      Divisor.IsFixedPoint (Divisor.localPointCocycle a b (representative a b x) p)
        (.some (X : SeparableClosure (FieldAt p)) (Y : SeparableClosure (FieldAt p)) H) ∧
      ∀ i, (A i).eval (residue _ X) + residue _ Y * (B i).eval (residue _ X) ≠ 0 := by
  let : (shortModel a b).IsElliptic := shortModel_elliptic ha
  have hx : QuotientAddGroup.mk' _ (representative a b x) ∈ shaGroup a b :=
    (representative_spec a b x).symm ▸ x.property
  obtain ⟨P,hP⟩ := (Divisor.mem_sha_iff_local_fixed_point a b (representative a b x)).mp hx p
  let := local_integral p goodA.le goodB
  let := local_elliptic (b := b) p goodA
  let := geometric_integral p goodA.le goodB
  let := geometric_elliptic (b := b) p goodA
  let := henselian p
  let := finite_residue p
  obtain ⟨R,X,Y,H,he,hn⟩ := exists_integral_translate_with_nonzero_chart_values
    (localValue p) (geometricValue p) (completionCurve p a b) (geometricInclusion p)
    (integerMap _ _ _ (compatible p)) (integerMap_coe _ _ _ (compatible p))
    (residueMap _ _ _ (compatible p)) (residueMap_residue _ _ _ (compatible p))
    (fun _ => (compatible p).le_one_iff_le_one) (geometric_residue_model p goodA.le goodB)
    P Finset.univ A B (fun i _ => nonzero i) large
  let Q := rationalImage (L := SeparableClosure (FieldAt p)) (completionCurve p a b) R
  have e : P + Q = .some (X : SeparableClosure (FieldAt p)) (Y : SeparableClosure (FieldAt p)) H := by
    refine Eq.trans ?_ he
    exact geometric_add_eq (completionCurve p a b) _ _ P Q
  refine ⟨X,Y,H,?_,fun i => hn i (Finset.mem_univ i)⟩
  rw [← e]
  intro g
  have hQ : g • Q = Q := smul_rationalImage (completionCurve p a b) R g
  rw [smul_add, ←add_assoc, hP g, hQ]

end
end Fpt.PoonenStoll.GeometricModel
