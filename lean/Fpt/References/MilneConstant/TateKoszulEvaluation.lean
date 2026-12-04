import Fpt.References.MilneConstant.TateKoszulTerms
import WeilConjectures.AlgebraicGeometry.Cohomology.PushforwardZero

/-! The last Koszul differential generates exactly the subgroup spanned by its section maps. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj Scheme Scheme.Modules
open HomologicalComplex CochainComplex

universe u

noncomputable section

variable {X : Scheme.{u}} (T : X.Modules ⥤ X.Modules) [T.Additive]

private def coneActionProjection (a : T ⟶ 𝟭 _) (K : CochainComplex X.Modules ℤ) :
    (coneActionComplex T a K).X 0 ⟶ K.X 0 :=
  (mappingCone.snd (coneAction T a K)).v 0 0 (add_zero 0)

private def koszulConesProjection (ss : List (T ⟶ 𝟭 _))
    (K : CochainComplex X.Modules ℤ) : (koszulCones T ss K).X 0 ⟶ K.X 0 :=
  match ss with
  | [] => 𝟙 _
  | a :: ss => koszulConesProjection ss (coneActionComplex T a K) ≫ coneActionProjection T a K

private theorem surjective_H_zero_coneActionProjection (a : T ⟶ 𝟭 _)
    (K : CochainComplex X.Modules ℤ) :
    Function.Surjective (H.map (coneActionProjection T a K) 0) := by
  intro x
  refine ⟨H.map ((mappingCone.inr (coneAction T a K)).f 0) 0 x, ?_⟩
  change H.map ((mappingCone.snd (coneAction T a K)).v 0 0 (add_zero 0)) 0
    (H.map ((mappingCone.inr (coneAction T a K)).f 0) 0 x) = x
  rw [← H.map_comp_apply, mappingCone.inr_f_snd_v, H.map_id_apply]

private theorem surjective_H_zero_koszulConesProjection (ss : List (T ⟶ 𝟭 _))
    (K : CochainComplex X.Modules ℤ) :
    Function.Surjective (H.map (koszulConesProjection T ss K) 0) := by
  induction ss generalizing K with
  | nil =>
      change Function.Surjective (H.map (𝟙 (K.X 0)) 0)
      exact fun x => ⟨x, by rw [H.map_id_apply]⟩
  | cons a ss ih =>
      intro x
      obtain ⟨y, hy⟩ := surjective_H_zero_coneActionProjection T a K x
      obtain ⟨z, hz⟩ := ih (coneActionComplex T a K) y
      refine ⟨z, ?_⟩
      change H.map (koszulConesProjection T ss (coneActionComplex T a K) ≫
        coneActionProjection T a K) 0 z = x
      rw [H.map_comp_apply, hz, hy]

private theorem H_zero_koszul_d_mem (ss : List (T ⟶ 𝟭 _))
    (K : CochainComplex X.Modules ℤ) {M : X.Modules} (b : K.X 0 ⟶ M)
    (Q : AddSubgroup (M.H 0))
    (hK : ∀ x, H.map (K.d (-1) 0 ≫ b) 0 x ∈ Q)
    (hS : ∀ a ∈ ss, ∀ x, H.map (a.app M) 0 x ∈ Q) :
    ∀ x, H.map ((koszulCones T ss K).d (-1) 0 ≫ koszulConesProjection T ss K ≫ b) 0 x ∈ Q := by
  induction ss generalizing K with
  | nil =>
      change ∀ x, H.map (K.d (-1) 0 ≫ 𝟙 (K.X 0) ≫ b) 0 x ∈ Q
      simpa only [Category.id_comp] using hK
  | cons a ss ih =>
      have hnext (x) : H.map ((coneActionComplex T a K).d (-1) 0 ≫
          coneActionProjection T a K ≫ b) 0 x ∈ Q := by
        let φ := coneAction T a K
        change ((mappingCone φ).X (-1)).H 0 at x
        change H.map ((mappingCone φ).d (-1) 0 ≫ (mappingCone.snd φ).v 0 0 (add_zero 0) ≫ b)
          0 x ∈ Q
        let l : (mappingCone φ).X (-1) ⟶ T.obj (K.X 0) :=
          (mappingCone.fst φ).1.v (-1) 0 (by decide)
        let r := (mappingCone.snd φ).v (-1) (-1) (add_zero (-1))
        let b₀ : T.obj (K.X 0) ⟶ K.X 0 := a.app (K.X 0)
        have h : (mappingCone φ).d (-1) 0 ≫ (mappingCone.snd φ).v 0 0 (add_zero 0) =
            l ≫ b₀ + r ≫ K.d (-1) 0 :=
          mappingCone.d_snd_v φ (-1) 0 (by decide)
        have hn : T.map b ≫ a.app M = b₀ ≫ b := a.naturality b
        rw [← Category.assoc, h, Preadditive.add_comp, H.map_add_apply, Category.assoc,
          Category.assoc, ← hn]
        exact Q.add_mem (by
          rw [← Category.assoc, H.map_comp_apply]
          exact hS a (List.mem_cons_self ..) _) (by
          rw [H.map_comp_apply]
          exact hK _)
      intro x
      change H.map ((koszulCones T ss (coneActionComplex T a K)).d (-1) 0 ≫
        (koszulConesProjection T ss (coneActionComplex T a K) ≫ coneActionProjection T a K) ≫ b)
        0 x ∈ Q
      rw [Category.assoc]
      exact ih (coneActionComplex T a K) (coneActionProjection T a K ≫ b) hnext
        (fun r hr => hS r (List.mem_cons_of_mem _ hr)) x

/-- If the last differential surjects on global sections, the individual action maps span
the sections in degree zero. -/
theorem eq_top_of_koszul_d_surjective (ss : List (T ⟶ 𝟭 _)) (M : X.Modules)
    (Q : AddSubgroup (M.H 0))
    (hS : ∀ a ∈ ss, ∀ x, H.map (a.app M) 0 x ∈ Q)
    (hsurj : let K := koszulCones T ss ((single X.Modules (.up ℤ) 0).obj M)
      Function.Surjective (H.map (K.d (-1) 0) 0)) : Q = ⊤ := by
  let K := (single X.Modules (.up ℤ) 0).obj M
  let b := singleObjXSelf (.up ℤ) 0 M
  apply top_unique
  intro x _
  obtain ⟨y, hy⟩ : ∃ y, H.map b.hom 0 y = x := ⟨H.map b.inv 0 x, by
    rw [← H.map_comp_apply, b.inv_hom_id, H.map_id_apply]⟩
  obtain ⟨z, hz⟩ := surjective_H_zero_koszulConesProjection T ss K y
  change Function.Surjective (H.map ((koszulCones T ss K).d (-1) 0) 0) at hsurj
  obtain ⟨w, hw⟩ := hsurj z
  have hwQ := H_zero_koszul_d_mem T ss K b.hom Q (by
    intro w
    rw [single_obj_d, zero_comp, H.map_zero_apply]
    exact Q.zero_mem) hS w
  simpa only [H.map_comp_apply, hw, hz, hy] using hwQ

/-- In the bounded range, the section contractions from a finite projective presentation
generate global sections of the indicated tensor power. -/
theorem eq_top_of_sectionContractions_char_three {k : Type u} [Field k] [CharP k 3]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L V : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L)) (e : L ⊗ V ≅ 𝟙_ A.left.Modules)
    {N : ℕ} (P : L.ProjPresentation A.hom N) [IsFinite P.toProj]
    (d m : ℕ) (hd : topologicalKrullDim A.left ≤ d) (hm : d < m)
    (Q : AddSubgroup Γ(L.tensorPow (m + 1), ⊤))
    (hQ : ∀ i, ∀ x : Γ(L.tensorPow (m + 1) ⊗ V, ⊤),
      ((sectionContraction e (homOfGlobalSection L (P.σ i))).app
        (L.tensorPow (m + 1))).app ⊤ x ∈ Q) : Q = ⊤ := by
  let M := L.tensorPow (m + 1)
  let S := List.ofFn fun i => sectionContraction e (homOfGlobalSection L (P.σ i))
  have ha := eq_top_of_koszul_d_surjective (tensorRight V) S M
    (Q.comap (H.zeroLinearEquiv M).toAddMonoidHom) (by
      intro a ha x
      change H.zeroLinearEquiv M (H.map (a.app M) 0 x) ∈ Q
      rw [H.zeroLinearEquiv_map]
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
      exact hQ i _) (surjective_H_zero_koszul_d_of_finite_projPresentation_char_three
        A L V hL hsymm e P d m hd hm)
  apply top_unique
  intro x _
  have hx : (H.zeroLinearEquiv M).symm x ∈ Q.comap (H.zeroLinearEquiv M).toAddMonoidHom := by
    rw [ha]
    trivial
  change H.zeroLinearEquiv M ((H.zeroLinearEquiv M).symm x) ∈ Q at hx
  simpa only [LinearEquiv.apply_symm_apply] using hx

end

end Fpt.MilneConstant

