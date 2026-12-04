import Fpt.References.MilneConstant.QuotientModel
import WeilConjectures.AlgebraicGeometry.AbelianVariety.GeometricPoints

/-! The dimension and the degree of the forward isogeny in the finite graph
construction. These give the exact scaling of the degree of a line bundle
pulled back from a graph quotient to the fixed product. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open CartesianMonoidalCategory MonObj AddCommGroup
universe u
noncomputable section
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K]
  [IsAlgClosed K] [IsSepClosure k K]

private theorem geometric_points_card (G : Over (Spec (.of k))) [GrpObj G]
    [IsFinite G.hom] [Etale G.hom] :
    Nat.card (GPoint (k := k) (K := K) ⟶ G) = G.hom.finrankΓ := by
  let g : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let G' := (Over.pullback g).obj G
  have : IsFinite G'.hom := inferInstanceAs (IsFinite (pullback.snd G.hom g))
  have : Etale G'.hom := inferInstanceAs (Etale (pullback.snd G.hom g))
  calc
    _ = Nat.card (𝟙_ (Over (Spec (.of K))) ⟶ G') :=
      Nat.card_congr (Scheme.pointsAddEquivBaseChangePoints G g).toEquiv
    _ = G'.hom.finrankΓ := card_points_eq_finrankΓ G'
    _ = G.hom.finrankΓ := Scheme.Hom.finrankΓ_pullback_snd G.hom g

/-- The degree of an étale isogeny is the order of its geometric kernel. -/
theorem isogenyDegree_eq_card_kernel {A B : Over (Spec (.of k))}
    [GrpObj A] [GrpObj B] [IsAbelianVariety A] (f : A ⟶ B) [IsIsogeny f] [Etale f.left] :
    isogenyDegree f = Nat.card ((onGeometricPoints (K := K) f).ker) := by
  have : Etale (GrpObj.ker f).hom :=
    MorphismProperty.of_isPullback ((GrpObj.isPullback_kerι f).map (Over.forget _))
      (inferInstance : Etale f.left)
  let e : (GPoint (k := k) (K := K) ⟶ GrpObj.ker f) ≃ (onGeometricPoints (K := K) f).ker :=
    (GrpObj.kerRepresentableBy f).homEquiv.trans
      (Equiv.subtypeEquiv Additive.ofMul fun _ => Iff.rfl)
  exact (geometric_points_card (K := K) (GrpObj.ker f)).symm.trans (Nat.card_congr e)

variable {J E : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
variable {u : T (Gp (K := K) J) →ₗ[ℤ_[2]] T (Gp (K := K) E)} {n : ℕ}

local instance : IsAbelianVariety (J ⊗ E) := product_abelian J E

/-- Every model of the graph quotient has the dimension of the fixed product. -/
theorem GraphModel.dim_eq_product (M : GraphModel u n) :
    IsAbelianVariety.dim M.carrier = IsAbelianVariety.dim (J ⊗ E) := by
  have := IsIsogeny.isFinite M.q
  simpa only [IsAbelianVariety.dim] using congrArg (fun d => d.unbotD 0 |>.toNat)
    M.q.left.topologicalKrullDim_eq_of_surjective.symm

/-- The two graph isogenies are étale, since their composites are multiplication
by a power of two in characteristic three. -/
theorem GraphModel.etale_isogenies (M : GraphModel u n) : Etale M.q.left ∧ Etale M.v.left := by
  have pos : 0 < (2 : ℕ)^n := by positivity
  have hprime : ¬ 3 ∣ (2 : ℕ)^n := fun h =>
    (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
  have : Etale (M.q.left ≫ M.v.left) := by
    change Etale (M.q ≫ M.v).left
    rw [M.qv]
    exact etale_npow_id 3 _ _ pos hprime
  have : Etale (M.v.left ≫ M.q.left) := by
    change Etale (M.v ≫ M.q).left
    rw [M.vq]
    exact etale_npow_id 3 _ _ pos hprime
  have := FormallyUnramified.of_comp M.q.left M.v.left
  have := FormallyUnramified.of_comp M.v.left M.q.left
  have := IsIsogeny.isFinite M.q
  have := IsIsogeny.isFinite M.v
  have := IsIsogeny.flat M.q
  have := IsIsogeny.flat M.v
  have := LocallyOfFiniteType.isLocallyNoetherian M.carrier.hom
  have := LocallyOfFiniteType.isLocallyNoetherian (J ⊗ E).hom
  exact ⟨Etale.of_formallyUnramified_of_flat _, Etale.of_formallyUnramified_of_flat _⟩

private def finiteGraphEquivTorsion (u : T (Gp (K := K) J) →ₗ[ℤ_[2]] T (Gp (K := K) E))
    (n : ℕ) : finiteGraph u n ≃ AddSubgroup.torsionBy (Gp (K := K) J) ((2 : ℤ)^n) := by
  let fstTorsion (x : finiteGraph u n) : AddSubgroup.torsionBy (Gp (K := K) J) ((2 : ℤ)^n) :=
    ⟨x.val.1, congrArg Prod.fst (finiteGraph_killed u n x.val x.property)⟩
  apply Equiv.ofBijective fstTorsion
  constructor
  · intro x y he
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    change (a.1 n, (u a).1 n) = x.val at ha
    change (b.1 n, (u b).1 n) = y.val at hb
    have hfst : x.val.1 = y.val.1 := congrArg Subtype.val he
    have hab : a.1 n = b.1 n := (congrArg Prod.fst ha).trans
      (hfst.trans (congrArg Prod.fst hb).symm)
    exact Subtype.ext (ha.symm.trans ((Prod.ext hab (map_coordinate_congr u hab)).trans hb))
  · intro x
    obtain ⟨a, ha⟩ := tateModule.surjective_toTorsionBy (divides_geometric_two J) n x
    exact ⟨⟨(a.1 n, (u a).1 n), ⟨a, rfl⟩⟩, Subtype.ext (congrArg Subtype.val ha)⟩

private theorem geometricTwoPowerTorsion_card (A : Over (Spec (.of k)))
    [GrpObj A] [IsAbelianVariety A] (n : ℕ) :
    Nat.card (AddSubgroup.torsionBy (Gp (K := K) A) ((2 : ℤ)^n)) =
      (2^n)^(2 * IsAbelianVariety.dim A) := by
  have et := torsion_two_power_etale A n
  calc
    _ = Nat.card (GPoint (k := k) (K := K) ⟶ torsionSubgroupScheme A (2^n)) := by
      have h := Nat.card_congr (torsionByPointsEquiv A (2^n) (GPoint (k := k) (K := K)))
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using h
    _ = _ := (geometric_points_card (K := K) _).trans
      (finrankΓ_torsionSubgroupScheme (A := A) (2^n) (by positivity))

/-- The forward graph isogeny has degree `(2^n)^(2 dim J)` at every level. -/
theorem GraphModel.isogenyDegree_forward (M : GraphModel u n) :
    isogenyDegree M.q = (2^n)^(2 * IsAbelianVariety.dim J) := by
  have := M.etale_isogenies.1
  have h (x : Gp (K := K) J × Gp (K := K) E) :
      productGeometricPoints x ∈ (onGeometricPoints (K := K) M.q).ker ↔ x ∈ finiteGraph u n := by
    change onGeometricPoints (K := K) M.q (productGeometricPoints x) = 0 ↔ _
    rw [← M.forward_eq, AddEquiv.map_eq_zero_iff]
    exact QuotientAddGroup.eq_zero_iff x
  let equiv : finiteGraph u n ≃ (onGeometricPoints (K := K) M.q).ker :=
    Equiv.subtypeEquiv productGeometricPoints.toEquiv fun x => (h x).symm
  exact (isogenyDegree_eq_card_kernel (K := K) M.q).trans
    ((Nat.card_congr equiv).symm.trans ((Nat.card_congr (finiteGraphEquivTorsion u n)).trans
      (geometricTwoPowerTorsion_card (K := K) J n)))

private def reverseKernelEquivTorsion (u : T (Gp (K := K) J) →ₗ[ℤ_[2]] T (Gp (K := K) E))
    (n : ℕ) : AddSubgroup.torsionBy (Gp (K := K) E) ((2 : ℤ)^n) ≃ (reverse u n).ker := by
  let includeTorsion (x : AddSubgroup.torsionBy (Gp (K := K) E) ((2 : ℤ)^n)) :
      (reverse u n).ker :=
    ⟨forward u n (0, x.val), Prod.ext (zsmul_zero _) x.property⟩
  apply Equiv.ofBijective includeTorsion
  constructor
  · intro x y he
    have he' : forward u n (0, x.val) = forward u n (0, y.val) := congrArg Subtype.val he
    have eq : ((0, x.val - y.val) : Gp (K := K) J × Gp (K := K) E) =
        (0, x.val) - (0, y.val) :=
      Prod.ext (by change (0 : Gp (K := K) J) = 0 - 0; simp) rfl
    have hgraph : (0, x.val - y.val) ∈ finiteGraph u n := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change forward u n (0, x.val - y.val) = 0
      rw [eq, map_sub, he', sub_self]
    obtain ⟨t, ht⟩ := hgraph
    change (t.1 n, (u t).1 n) = (0, x.val - y.val) at ht
    have ht0 : t.1 n = (0 : T (Gp (K := K) J)).1 n := congrArg Prod.fst ht
    have hzero := map_coordinate_congr u ht0
    rw [map_zero] at hzero
    exact Subtype.ext (sub_eq_zero.mp ((congrArg Prod.snd ht).symm.trans hzero))
  · intro z
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective (finiteGraph u n) z.val
    have hxz : forward u n x = z.val := hx
    have hx0 : (2 : ℤ)^n • x = 0 := by
      change reverse u n (forward u n x) = 0
      rw [hxz]
      exact z.property
    let a : AddSubgroup.torsionBy (Gp (K := K) J) ((2 : ℤ)^n) :=
      ⟨x.1, congrArg Prod.fst hx0⟩
    obtain ⟨t, ht⟩ := tateModule.surjective_toTorsionBy (divides_geometric_two J) n a
    have ht₁ : t.1 n = x.1 := congrArg Subtype.val ht
    have hx₂ : (2 : ℤ)^n • x.2 = 0 := congrArg Prod.snd hx0
    have ht₂ : (2 : ℤ)^n • (u t).1 n = 0 := tateModule.pow_zsmul_coe (u t) n
    let y : AddSubgroup.torsionBy (Gp (K := K) E) ((2 : ℤ)^n) :=
      ⟨x.2 - (u t).1 n, by
        change (2 : ℤ)^n • (x.2 - (u t).1 n) = 0
        rw [zsmul_sub, hx₂, ht₂, sub_self]⟩
    have hsum : (0, y.val) + (t.1 n, (u t).1 n) = x :=
      Prod.ext ((zero_add _).trans ht₁) (sub_add_cancel _ _)
    have hgraph : forward u n (t.1 n, (u t).1 n) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr ⟨t, rfl⟩
    refine ⟨y, Subtype.ext ?_⟩
    change forward u n (0, y.val) = z.val
    rw [← hxz, ← hsum, map_add, hgraph, add_zero]

/-- The reverse isogeny has degree `(2^n)^(2 dim E)`. Its geometric kernel
is obtained by including the `2^n`-torsion of the second factor. -/
theorem GraphModel.isogenyDegree_reverse (M : GraphModel u n) :
    isogenyDegree M.v = (2^n)^(2 * IsAbelianVariety.dim E) := by
  have := M.etale_isogenies.2
  have h (z : Q u n) : M.points z ∈ (onGeometricPoints (K := K) M.v).ker ↔
      z ∈ (reverse u n).ker := by
    change onGeometricPoints (K := K) M.v (M.points z) = 0 ↔ reverse u n z = 0
    rw [M.reverse_eq, AddEquiv.map_eq_zero_iff]
  let equiv : (reverse u n).ker ≃ (onGeometricPoints (K := K) M.v).ker :=
    Equiv.subtypeEquiv M.points.toEquiv fun z => (h z).symm
  exact (isogenyDegree_eq_card_kernel (K := K) M.v).trans
    ((Nat.card_congr equiv).symm.trans ((Nat.card_congr (reverseKernelEquivTorsion u n)).symm.trans
      (geometricTwoPowerTorsion_card (K := K) E n)))

/-- For a line bundle on the quotient the pullback degree is scaled by the
exact order of the finite graph. -/
theorem GraphModel.degree_pullback (M : GraphModel u n) (L : M.carrier.left.Modules)
    (ample : IsAmple M.carrier.hom L) :
    (J ⊗ E).hom.degree ((Scheme.Modules.pullback M.q.left).obj L) =
      ((2^n)^(2 * IsAbelianVariety.dim J) : ℕ) * M.carrier.hom.degree L := by
  have := IsIsogeny.isFinite M.q
  have : IsReduced (J ⊗ E).left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (J ⊗ E).hom
  have : IsReduced M.carrier.left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian M.carrier.hom
  have : IsIntegral (J ⊗ E).left := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsIntegral M.carrier.left := isIntegral_of_irreducibleSpace_of_isReduced _
  rw [Scheme.Hom.degree_pullback _ _ M.q.left M.q.w L ample, IsIsogeny.finrank_eq,
    M.isogenyDegree_forward]

/-- Pulling an ample line bundle back from the graph quotient costs at least
the order of the finite graph, even if the quotient line bundle degree is small. -/
theorem GraphModel.le_degree_pullback (M : GraphModel u n) (L : M.carrier.left.Modules)
    (ample : IsAmple M.carrier.hom L) :
    ((2^n)^(2 * IsAbelianVariety.dim J) : ℕ) ≤
      (J ⊗ E).hom.degree ((Scheme.Modules.pullback M.q.left).obj L) := by
  rw [M.degree_pullback L ample]
  exact le_mul_of_one_le_right (by positivity)
    (Int.add_one_le_iff.mpr (M.carrier.hom.degree_pos_of_isAmple_of_nonempty L ample))

/-- In positive source dimension, a line bundle of fixed degree on the
product can be the pullback of an ample line bundle only at bounded levels. -/
theorem GraphModel.level_lt_degree_pullback (M : GraphModel u n)
    (positive : 0 < IsAbelianVariety.dim J) (L : M.carrier.left.Modules)
    (ample : IsAmple M.carrier.hom L) :
    (n : ℤ) < (J ⊗ E).hom.degree ((Scheme.Modules.pullback M.q.left).obj L) := by
  have hpow : (2 : ℕ)^n ≤ (2^n)^(2 * IsAbelianVariety.dim J) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < (2 : ℕ)^n by positivity)
      (show 1 ≤ 2 * IsAbelianVariety.dim J by omega)
  have hlt : n < (2^n)^(2 * IsAbelianVariety.dim J) :=
    (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).trans_le hpow
  exact (show (n : ℤ) < ((2^n)^(2 * IsAbelianVariety.dim J) : ℕ) by exact_mod_cast hlt).trans_le
    (M.le_degree_pullback L ample)

end
end Fpt.MilneConstant.TateGraph
