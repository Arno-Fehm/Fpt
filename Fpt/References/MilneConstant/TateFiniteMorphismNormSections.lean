import Fpt.References.MilneConstant.TateFunctionFieldChart
import Fpt.References.MilneConstant.TateProjectiveNormGluing
import WeilConjectures.AlgebraicGeometry.Modules.FreeGenerator

/-! Line-bundle norms along finite dominant morphisms, in specified frames. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TopologicalSpace Scheme.Modules

universe u v

noncomputable section

private abbrev resM {X : Scheme.{u}} (L : X.Modules) {U V : X.Opens} (h : U ≤ V) :=
  L.presheaf.map (homOfLE h).op

private abbrev resO {X : Scheme.{u}} {U V : X.Opens} (h : U ≤ V) :=
  (X.presheaf.map (homOfLE h).op).hom

private theorem germ_res {X : Scheme.{u}} [IsIntegral X] {U V : X.Opens}
    [Nonempty U] [Nonempty V] (h : U ≤ V) (x : Γ(X, V)) :
    X.germToFunctionField U (resO h x) = X.germToFunctionField V x :=
  congr($(germToFunctionField_restrict U V (homOfLE h)) x)

private theorem norm_chart_mem_ring {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (q : X ⟶ Y) [IsFinite q] (hq : DenseRange q)
    {U : Y.Opens} [Nonempty U] [Nonempty (q ⁻¹ᵁ U)]
    (hU : IsAffineOpen U) [IsIntegrallyClosed Γ(Y, U)] (a : Γ(X, q ⁻¹ᵁ U)) :
    letI : Algebra Y.functionField X.functionField :=
      (Scheme.Hom.functionFieldMap q hq).toAlgebra
    ∃ b : Γ(Y, U), Y.germToFunctionField U b =
      Algebra.norm Y.functionField (X.germToFunctionField (q ⁻¹ᵁ U) a) := by
  let : Algebra Y.functionField X.functionField :=
    (Scheme.Hom.functionFieldMap q hq).toAlgebra
  let : Algebra Γ(Y, U) X.functionField :=
    ((Scheme.Hom.functionFieldMap q hq).comp (Y.germToFunctionField U).hom).toAlgebra
  have : IsDomain Γ(Y, U) := IsIntegral.component_integral U
  have : IsFractionRing Γ(Y, U) Y.functionField :=
    functionField_isFractionRing_of_isAffineOpen Y U hU
  have : FiniteDimensional Y.functionField X.functionField :=
    finite_functionFieldMap_of_locallyQuasiFinite q hq
  have : IsScalarTower Γ(Y, U) Y.functionField X.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact exists_algebraMap_eq_norm_of_isIntegral (K := Y.functionField)
    (isIntegral_germ_of_finite_app q hq U hU a)

/-- In regular chart frames, the norms of the coefficients of a global section glue
to a global section in the line bundle with transition functions raised to the
finite function-field degree. -/
theorem exists_global_norm_section {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (q : X ⟶ Y) [IsFinite q] (hq : DenseRange q)
    {I : Type v} (V : I → Y.Opens) (hV : ⨆ i, V i = ⊤)
    (haff : ∀ i, IsAffineOpen (V i))
    (hclosed : ∀ i, IsIntegrallyClosed Γ(Y, V i)) (hne : ∀ i, Nonempty ((V i : Y.Opens) : Type u))
    (hne' : ∀ i, Nonempty (q ⁻¹ᵁ V i : X.Opens))
    (hov : ∀ i j, Nonempty ((V i ⊓ V j : Y.Opens) : Type u))
    (hov' : ∀ i j, Nonempty (q ⁻¹ᵁ (V i ⊓ V j) : X.Opens))
    (L : X.Modules) (M : Y.Modules)
    (s : ∀ i, Γ(L, q ⁻¹ᵁ V i)) (t : ∀ i, Γ(M, V i))
    (hs : ∀ i, IsFreeGenerator (s i)) (ht : ∀ i, IsFreeGenerator (t i))
    (r : ∀ i j, Γ(Y, V i ⊓ V j))
    (hsrc : ∀ i j,
      resM L (show q ⁻¹ᵁ (V i ⊓ V j) ≤ q ⁻¹ᵁ V j from q.preimage_mono inf_le_right) (s j) =
        q.app (V i ⊓ V j) (r i j) •
        resM L (show q ⁻¹ᵁ (V i ⊓ V j) ≤ q ⁻¹ᵁ V i from q.preimage_mono inf_le_left) (s i))
    (htgt : letI : Algebra Y.functionField X.functionField :=
        (Scheme.Hom.functionFieldMap q hq).toAlgebra
      ∀ i j, resM M inf_le_right (t j) =
        r i j ^ Module.finrank Y.functionField X.functionField • resM M inf_le_left (t i))
    (x : Γ(L, ⊤)) :
    letI : Algebra Y.functionField X.functionField :=
      (Scheme.Hom.functionFieldMap q hq).toAlgebra
    ∃ y : Γ(M, ⊤), ∀ i, @Scheme.germToFunctionField Y _ (V i) (hne i)
        ((ht i).coeff (resM M le_top y)) =
      Algebra.norm Y.functionField
        (@Scheme.germToFunctionField X _ (q ⁻¹ᵁ V i) (hne' i) ((hs i).coeff (resM L le_top x))) := by
  let : Algebra Y.functionField X.functionField :=
    (Scheme.Hom.functionFieldMap q hq).toAlgebra
  have : FiniteDimensional Y.functionField X.functionField :=
    finite_functionFieldMap_of_locallyQuasiFinite q hq
  let a (i : I) := (hs i).coeff (resM L le_top x)
  have ha (i : I) : a i • s i = resM L le_top x := (hs i).coeff_smul _
  have hb' (i : I) :=
    @norm_chart_mem_ring X Y _ _ q _ hq (V i) (hne i) (hne' i) (haff i) (hclosed i) (a i)
  choose b hb using hb'
  have hnorm (i j : I) :
      resO (inf_le_left : V i ⊓ V j ≤ V i) (b i) =
        r i j ^ Module.finrank Y.functionField X.functionField *
          resO (inf_le_right : V i ⊓ V j ≤ V j) (b j) := by
    let W := V i ⊓ V j
    letI : Nonempty (V i : Y.Opens) := hne i
    letI : Nonempty (V j : Y.Opens) := hne j
    letI : Nonempty (q ⁻¹ᵁ V i : X.Opens) := hne' i
    letI : Nonempty (q ⁻¹ᵁ V j : X.Opens) := hne' j
    letI : Nonempty W := hov i j
    letI : Nonempty (q ⁻¹ᵁ W : X.Opens) := hov' i j
    let hi : q ⁻¹ᵁ W ≤ q ⁻¹ᵁ V i := q.preimage_mono inf_le_left
    let hj : q ⁻¹ᵁ W ≤ q ⁻¹ᵁ V j := q.preimage_mono inf_le_right
    have hcoeff : resO hi (a i) = q.app W (r i j) * resO hj (a j) := by
      apply ((hs i).map hi).smul_left_injective
      change resO hi (a i) • resM L hi (s i) = _ • resM L hi (s i)
      rw [mul_comm (q.app W (r i j)), mul_smul, ← hsrc i j]
      rw [← Scheme.Modules.map_smul, ha i, ← Scheme.Modules.map_smul, ha j]
      rw [presheaf_map_homOfLE_map_homOfLE, presheaf_map_homOfLE_map_homOfLE]
    have ha' : X.germToFunctionField (q ⁻¹ᵁ V i) (a i) =
        algebraMap Y.functionField X.functionField (Y.germToFunctionField W (r i j)) *
          X.germToFunctionField (q ⁻¹ᵁ V j) (a j) := by
      rw [← germ_res hi, hcoeff, map_mul, germ_res hj]
      congr 1
      exact (congr($(functionFieldMap_comp_germToFunctionField q hq W) (r i j))).symm
    apply Y.germToFunctionField_injective W
    rw [germ_res, map_mul, map_pow, germ_res, hb i, hb j, ha', map_mul, Algebra.norm_algebraMap]
  let F : TopCat.Sheaf Ab Y := ⟨M.presheaf, M.isSheaf⟩
  let w (i : I) : Γ(M, V i) := b i • t i
  have hcompat : TopCat.Presheaf.IsCompatible F.1 V w := by
    intro i j
    change resM M inf_le_left (b i • t i) = resM M inf_le_right (b j • t j)
    rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, htgt i j]
    change resO inf_le_left (b i) • resM M inf_le_left (t i) =
      resO inf_le_right (b j) • (_ • resM M inf_le_left (t i))
    rw [hnorm i j, ← mul_smul, mul_comm]
  obtain ⟨y, hy, -⟩ := F.existsUnique_gluing' V ⊤ (fun _ => homOfLE le_top) hV.ge w hcompat
  refine ⟨y, fun i => ?_⟩
  letI : Nonempty (V i : Y.Opens) := hne i
  letI : Nonempty (q ⁻¹ᵁ V i : X.Opens) := hne' i
  change Y.germToFunctionField (V i) ((ht i).coeff (resM M le_top y)) =
    Algebra.norm Y.functionField (X.germToFunctionField (q ⁻¹ᵁ V i) (a i))
  rw [show resM M le_top y = w i from hy i, ← hb i]
  exact congrArg (Y.germToFunctionField (V i)) ((ht i).coeff_smul_self (b i))

end

end Fpt.MilneConstant
