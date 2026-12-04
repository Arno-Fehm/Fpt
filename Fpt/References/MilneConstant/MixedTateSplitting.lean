import Fpt.References.MilneConstant.ShaQuadraticTateVanishing
import Fpt.References.MilneConstant.ConstantDescent
import Fpt.References.MilneConstant.RestrictedTateSplitting
import Fpt.References.MilneSelmer.Finiteness

/-! Applying the finite-field mixed Hom comparison on a splitting field of
the twist gives the two-primary splitting condition used in Section 3. -/
namespace Fpt.MilneConstant
open CategoryTheory CategoryTheory.MonObj AlgebraicGeometry Fpt.CharThree TateGraph
noncomputable section
attribute [local instance] Classical.decEq

private instance constantElliptic (l : Type) [Field l] [CharP l 3] :
    (constantModel l).IsElliptic := shortModel_elliptic one_ne_zero

attribute [local instance] ShaTate.constantProjectiveIsAbelian

/-- The finite-field comparison with the fixed elliptic source y² = x³ − x. -/
def ConstantEllipticMixedHom : Prop :=
  ∀ (l K : Type) [Field l] [Fintype l] [CharP l 3] [Field K] [Algebra l K]
    [IsAlgClosed K] [IsSepClosure l K] (J : Over (Spec (.of l))) [GrpObj J]
    [IsAbelianVariety J],
    RationalMixedSpan (K := K) (Over.mk (constantModel l).projModelOver) J

section QuadraticField
open ShaTate
attribute [local instance] splitWeilAlgebra splitWeilScalar splitWeilClosed splitWeilChar
  quadraticFullConstantsFinite quadraticFullConstantsChar quadraticFullConstantsClosure
  quadraticClosureAlgebra quadraticClosureSep

private theorem constant_tate_of_mixedHom (mixed : ConstantEllipticMixedHom)
    (k D : Type) [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
    [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D] :
    Subsingleton (AddCommGroup.tateModule 2 (absoluteSha k (constantModel D))) := by
  let : Algebra k (SeparableClosure D) :=
    ((algebraMap D (SeparableClosure D)).comp (algebraMap k D)).toAlgebra
  let : IsScalarTower k D (SeparableClosure D) := IsScalarTower.of_algebraMap_eq' rfl
  apply ShaTate.constantSha_of_quadratic_rational_mixed_span k D
  intro J _ _
  exact mixed _ (↥(separableClosure k (SeparableClosure D))) J

end QuadraticField

private theorem subsingleton_of_tate_equiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (h : Subsingleton (AddCommGroup.tateModule 2 B)) :
    Subsingleton (AddCommGroup.tateModule 2 A) := by
  let f := AddCommGroup.tateModule.congr (ℓ := 2) e
  exact ⟨fun x y => f.injective (h.elim (f x) (f y))⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- Rational mixed Hom for the constant elliptic source suffices for every
smooth short twist over a rational function field in characteristic three. -/
theorem hasPrimaryTateSplitting_of_mixedHom (mixed : ConstantEllipticMixedHom)
    {k : Type} [Field k] [CharP k 3] [Finite k]
    (a b : RatFunc k) (ha : a ≠ 0) : HasPrimaryTateSplitting a b := by
  obtain ⟨L, C, hC⟩ := finite_galois_constant_model a b ha
  let : Algebra k L := ((algebraMap (RatFunc k) L).comp (algebraMap k (RatFunc k))).toAlgebra
  let : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq' rfl
  have vanish : Subsingleton (AddCommGroup.tateModule 2 (absoluteSha k (constantModel L))) :=
    constant_tate_of_mixedHom mixed k L
  have : Subsingleton (AddCommGroup.tateModule 2 (locallyTrivialUpstairs (1 : RatFunc k) 0 L)) :=
    subsingleton_of_tate_equiv
      (A := ↥(locallyTrivialUpstairs (1 : RatFunc k) 0 L))
      (B := ↥(absoluteSha k (constantModel L))) (constantKernelEquivSha (k := k) L) vanish
  have : Finite (selmerGroup a b ha) := Fpt.MilneSelmer.finite_global_selmer a b ha
  exact (hasPrimaryTateSplitting_iff a b ha).mpr (finite_primarySha_of_constant_local_tate L a b C hC ha)

end
end Fpt.MilneConstant
