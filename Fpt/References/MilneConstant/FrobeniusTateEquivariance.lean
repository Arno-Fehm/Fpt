import Fpt.References.MilneConstant.FiniteEtaleFrobenius
import Fpt.References.MilneConstant.GeometricTateReduction

/-! Testing equivariance of geometric Tate homomorphisms after a finite
extension of the constant field only requires one power of Frobenius. -/

namespace Fpt.MilneConstant.TateGraph
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale MonoidalCategory MonObj AddCommGroup
open scoped Topology
universe u
noncomputable section

variable {k K : Type u} [Field k] [Fintype k] [Field K] [Algebra k K]

private theorem same_action_of_fixing {G Z : Type*} [Group G] [MulAction G Z]
    {g h : G} (y : Z) (hy : g⁻¹ * h ∈ MulAction.stabilizer G y) : h • y = g • y := by
  have eq := congrArg (g • ·) (MulAction.mem_stabilizer_iff.mp hy)
  change g • ((g⁻¹ * h) • y) = g • y at eq
  rwa [←mul_smul, mul_inv_cancel_left] at eq

private theorem equivariant_of_finite_approximation
    {X Y : Type*} [MulAction Gal(K/k) X] [MulAction Gal(K/k) Y]
    [TopologicalSpace X] [DiscreteTopology X] [ContinuousSMul Gal(K/k) X]
    [TopologicalSpace Y] [DiscreteTopology Y] [ContinuousSMul Gal(K/k) Y]
    (f : X → Y) (s g : Gal(K/k)) (hs : ∀ x, f (s • x) = s • f x)
    (agrees : ∀ A : Set K, A.Finite → ∃ n : ℕ, ∀ b∈A, g b = (s^n) b)
    (x : X) : f (g • x) = g • f x := by
  have powers (n : ℕ) (y : X) : f ((s^n) • y) = (s^n) • f y := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, mul_smul, hs, ih]
  let H := MulAction.stabilizer Gal(K/k) x ⊓ MulAction.stabilizer Gal(K/k) (f x)
  have ho : IsOpen (H : Set Gal(K/k)) :=
    (continuousSMul_iff_stabilizer_isOpen.mp inferInstance x).inter
      (continuousSMul_iff_stabilizer_isOpen.mp inferInstance (f x))
  obtain ⟨L, hL, hsub⟩ := (krullTopology_mem_nhds_one_iff k K H).mp (ho.mem_nhds H.one_mem)
  letI : FiniteDimensional k L := hL
  letI : Finite L := Module.finite_of_finite k
  obtain ⟨n, hn⟩ := agrees L (Set.toFinite _)
  have hfix : g⁻¹ * s^n ∈ L.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro b hb
    change g.symm ((s^n) b) = b
    rw [←hn b hb, AlgEquiv.symm_apply_apply]
  have h := hsub hfix
  exact (congrArg f (same_action_of_fixing x h.1).symm).trans
    ((powers n x).trans (same_action_of_fixing (f x) h.2))

variable [CharP k 3] [IsAlgClosed K] [IsSepClosure k K]
variable (J E : Over (Spec (.of k))) [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
variable (u : T (Gp (K:=K) J) →ₗ[ℤ_[2]] T (Gp (K:=K) E))

private theorem tate_equivariant_of_finite_approximation (s g : Gal(K/k))
    (commute : ∀ t, u (tateModule.map (pointAction J s) t) = tateModule.map (pointAction E s) (u t))
    (agrees : ∀ A : Set K, A.Finite → ∃ n : ℕ, ∀ b∈A, g b = (s^n) b)
    (t : T (Gp (K:=K) J)) :
    u (tateModule.map (pointAction J g) t) = tateModule.map (pointAction E g) (u t) := by
  apply Subtype.ext
  funext n
  letI : IsFiniteEtale (torsionSubgroupScheme J (2^n)).hom := torsion_two_power_etale J n
  letI : IsFiniteEtale (torsionSubgroupScheme E (2^n)).hom := torsion_two_power_etale E n
  let X := FiniteEtale.mk (torsionSubgroupScheme J (2^n)).hom
  let Y := FiniteEtale.mk (torsionSubgroupScheme E (2^n)).hom
  let f : (GPoint (k:=k) (K:=K) ⟶ X.toComma) → (GPoint (k:=k) (K:=K) ⟶ Y.toComma) := reduction J E u n
  letI : DiscreteTopology (GPoint (k:=k) (K:=K) ⟶ X.toComma) := discreteTopology_bot _
  letI : DiscreteTopology (GPoint (k:=k) (K:=K) ⟶ Y.toComma) := discreteTopology_bot _
  have eqv (x) : f (s • x) = s • f x := by
    obtain ⟨v,rfl⟩ := atLevel_surjective J n x
    change reduction J E u n (geometricBaseAut s ≫ atLevel J n v) = geometricBaseAut s ≫ reduction J E u n (atLevel J n v)
    rw [←atLevel_action, reduction_atLevel, reduction_atLevel, commute, atLevel_action]
  have h := equivariant_of_finite_approximation f s g eqv agrees (atLevel J n t)
  change reduction J E u n (geometricBaseAut g ≫ atLevel J n t) = geometricBaseAut g ≫ reduction J E u n (atLevel J n t) at h
  rw [←atLevel_action, reduction_atLevel, reduction_atLevel, ←atLevel_action] at h
  have e := congrArg (· ≫ torsionSubgroupScheme.ι E (2^n)) h
  rw [atLevel_ι, atLevel_ι] at e
  exact congrArg Additive.ofMul e

/-- Arithmetic Frobenius suffices to test equivariance over a finite field. -/
theorem tate_equivariant_of_frobenius
    (h : ∀ t, u (tateModule.map (pointAction J (FiniteField.frobeniusAlgEquivOfAlgebraic k K)) t) =
      tateModule.map (pointAction E (FiniteField.frobeniusAlgEquivOfAlgebraic k K)) (u t))
    (g : Gal(K/k)) (t : T (Gp (K:=K) J)) :
    u (tateModule.map (pointAction J g) t) = tateModule.map (pointAction E g) (u t) :=
  tate_equivariant_of_finite_approximation J E u _ g h (FiniteEtale.agrees_on_finite g) t

/-- Over a constant extension of degree d, commuting with the d-th power
of the original Frobenius gives equivariance for every automorphism
fixing the enlarged constant field. In particular d = 2 applies to the
squared-Frobenius relation on the constant elliptic curve. -/
theorem tate_equivariant_after_constant_extension (l : Type u) [Field l] [Fintype l]
    [Algebra k l] [Algebra l K] [IsScalarTower k l K] [IsGalois l K] [Algebra.IsAlgebraic l K]
    (d : ℕ) (hd : Module.finrank k l = d)
    (h : ∀ t, u (tateModule.map (pointAction J (FiniteField.frobeniusAlgEquivOfAlgebraic k K ^ d)) t) =
      tateModule.map (pointAction E (FiniteField.frobeniusAlgEquivOfAlgebraic k K ^ d)) (u t))
    (g : Gal(K/l)) (t : T (Gp (K:=K) J)) :
    u (tateModule.map (pointAction J (g.restrictScalars k)) t) =
      tateModule.map (pointAction E (g.restrictScalars k)) (u t) := by
  apply tate_equivariant_of_finite_approximation J E u _ _ h _ t
  intro A hA
  obtain ⟨n,hn⟩ := FiniteEtale.agrees_on_finite g A hA
  refine ⟨n,fun b hb => ?_⟩
  have eq := hn b hb
  have card : Fintype.card l = Fintype.card k ^ d := hd ▸ (Module.card_eq_pow_finrank (K:=k) (V:=l))
  change g b = _
  rw [eq, ←pow_mul]
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, card, pow_mul, pow_iterate]

end
end Fpt.MilneConstant.TateGraph
