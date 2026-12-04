import Fpt.References.MilneSelmer.GlobalRootClasses

/-! Degree-one Shapiro in both directions for the étale algebra of nonzero
two-torsion. Each orbit field contributes one square-class factor. Keeping
the scalar character as a separate summand also covers reducible cubics. -/
namespace Fpt.MilneCasselsTate
open Fpt.MilneSelmer Fpt.MilneLocalEuler Fpt.MilneLocalEuler.Shapiro
open Fpt.Kummer Fpt.EllipticGalois MulAction
noncomputable section
attribute [local instance] Classical.decEq

private theorem transported_character {G : Type*} [Group G] [TopologicalSpace G]
    {H J : Subgroup G} (eq : H = J) (c : Character H) (g : J) :
    (((eq ▸ AddEquiv.refl (Character H)) : Character H ≃+ Character J) c).toMul g =
      c.toMul ⟨g.val, eq.symm ▸ g.property⟩ := by
  cases eq
  rfl

private theorem orbit_character {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulAction G X] [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul G X]
    (z : continuousHOne G (Functions X)) (o : orbitRel.Quotient G X) :
    orbitEquiv G X z o = evaluate o.out z := by
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (coboundary G (Functions X)).range z
  apply ContinuousMonoidHom.ext
  intro g
  unfold orbitEquiv componentEquiv
  apply (transported_character _ _ g).trans
  rfl

variable {K : Type} [Field K] [CharP K 3] (W : WeierstrassCurve K) [W.IsElliptic]
local notation "G" => Gal(SeparableClosure K/K)
local notation "V" => GeometricTwo W
local notation "X" => NonzeroPoints V

private local instance : NeZero (2 : SeparableClosure K) :=
  ⟨fun h => by have := (CharP.cast_eq_zero_iff (SeparableClosure K) 3 2).mp h; omega⟩
private local instance : Finite X := Nat.finite_of_card_ne_zero ((three_geometric_nonzero W) ▸ (by decide))
private local instance : Fintype X := Fintype.ofFinite _

/-- Every family of root-field square classes has a unique decomposition into
a scalar square class and an elliptic two-torsion cocycle class. -/
def rootSquareClassesEquiv :
    (Additive (squareClasses K) × HOneTwo (geometricCoboundary W)) ≃+
      ((o : orbitRel.Quotient G X) → Additive (squareClasses (rootField W o.out))) :=
  (((squareClassCharacterEquiv (K := K) (S := SeparableClosure K)).toAdditive.prodCongr
    (hOneTwoEquivContinuous G (Points W (SeparableClosure K)))).trans
      (permutationHOneEquiv G V (three_geometric_nonzero W)).symm).trans
    ((orbitEquiv G X).trans (AddEquiv.piCongrRight fun o =>
      (characterCongr (openSubgroupGaloisEquiv _ (stabilizer_isOpen G o.out))).trans
        (squareClassCharacterEquiv (K := rootField W o.out) (S := SeparableClosure K)).symm.toAdditive))

theorem rootSquareClassesEquiv_elliptic (z : HOneTwo (geometricCoboundary W)) (o : orbitRel.Quotient G X) :
    (rootSquareClassesEquiv W (0,z) o).toMul = ellipticRootClasses W z o.out := by
  let c := (permutationHOneEquiv G V (three_geometric_nonzero W)).symm
    (0, hOneTwoEquivContinuous G (Points W (SeparableClosure K)) z)
  have zero := map_zero (squareClassCharacterEquiv (K := K) (S := SeparableClosure K)).toAdditive
  change openSubgroupSquareClassEquiv _ (stabilizer_isOpen G o.out)
    (orbitEquiv G X ((permutationHOneEquiv G V (three_geometric_nonzero W)).symm
      ((squareClassCharacterEquiv (K := K) (S := SeparableClosure K)).toAdditive 0,
       hOneTwoEquivContinuous G (Points W (SeparableClosure K)) z)) o) = _
  rw [zero, orbit_character]
  rfl

end
end Fpt.MilneCasselsTate
