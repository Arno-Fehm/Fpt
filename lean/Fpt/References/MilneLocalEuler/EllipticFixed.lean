import Fpt.References.MilneLocalEuler.TwoTorsion
import Fpt.Section03.General.EllipticLocalisation
import Fpt.Section03.General.TorsionCohomology

/-! Rational two-torsion consists of the invariants of the geometric
two-torsion module. Its three nonidentity geometric points form the
permutation set used in the characteristic-three local calculation. -/
namespace Fpt.MilneLocalEuler
noncomputable section
open Fpt.Kummer Fpt.EllipticGalois
open scoped WeierstrassCurve.Affine
attribute [local instance] Classical.decEq

section Fixed
variable {G A M : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction G A]
  [ContinuousSMul G A] [AddCommGroup M]

/-- Taking the kernel of doubling commutes with taking invariant points. -/
def twoFixedEquiv (e : M ≃+ (coboundary G A).ker) :
    torsionTwo M ≃ (coboundary G (torsionTwo A)).ker := by
  let f : M →+ A := (coboundary G A).ker.subtype.comp e.toAddMonoidHom
  have fi : Function.Injective f := Subtype.val_injective.comp e.injective
  let φ (x : torsionTwo M) : (coboundary G (torsionTwo A)).ker :=
    ⟨⟨f x.val, by
      change 2 • f x.val = 0
      rw [← map_nsmul, show 2 • x.val = 0 from x.property, map_zero]⟩,
      (fixed_iff ..).mpr (fun g => Subtype.ext ((fixed_iff ..).mp (e x.val).property g))⟩
  apply Equiv.ofBijective φ
  refine ⟨fun x y he => Subtype.ext (fi (congrArg (fun u : (coboundary G (torsionTwo A)).ker =>
    u.val.val) he)), ?_⟩
  intro v
  have h := (fixed_iff ..).mp v.property
  obtain ⟨x,hx⟩ := e.surjective ⟨v.val.val, (fixed_iff ..).mpr
    (fun g => congrArg Subtype.val (h g))⟩
  have he : f x = v.val.val := congrArg Subtype.val hx
  have ht : 2 • x = 0 := fi (by rw [map_nsmul, map_zero, he]; exact v.val.property)
  exact ⟨⟨x, ht⟩, Subtype.ext (Subtype.ext he)⟩

end Fixed

variable {K : Type} [Field K] (W : WeierstrassCurve K)
abbrev GeometricTwo := torsionTwo (Points W (SeparableClosure K))

def rationalTwoEquivFixed :
    torsionTwo (Points W K) ≃ (coboundary Gal(SeparableClosure K/K) (GeometricTwo W)).ker :=
  twoFixedEquiv (rationalEquivFixed W (SeparableClosure K))

/-- The point count applies to the geometric Galois module with its actual
group-operation instance, regardless of the decidable equality on the field. -/
theorem three_geometric_nonzero [W.IsElliptic] [NeZero (2 : SeparableClosure K)] :
    Nat.card (NonzeroPoints (GeometricTwo W)) = 3 := by
  let : (W.toAffine⁄(SeparableClosure K)).IsElliptic :=
    inferInstanceAs (W.map (algebraMap K (SeparableClosure K))).IsElliptic
  exact card_nonzero_twoTorsion (W.toAffine⁄(SeparableClosure K))

end
end Fpt.MilneLocalEuler
