import Fpt.References.MilneConstant.TateKoszulCones
import Fpt.References.MilneConstant.TateKoszulCohomology
import Fpt.References.MilneConstant.TateSectionKoszulAcyclic

/-! Cohomology of the tensor powers occurring in the iterated Koszul cones. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory MonObj Scheme Scheme.Modules
open HomologicalComplex

universe u

noncomputable section

variable {X : Scheme.{u}}

private def iterateModuleFunctor (T : X.Modules ⥤ X.Modules) : ℕ → (X.Modules ⥤ X.Modules)
  | 0 => 𝟭 _
  | p + 1 => T ⋙ iterateModuleFunctor T p

private instance iterateModuleFunctor_additive (T : X.Modules ⥤ X.Modules) [T.Additive] (p : ℕ) :
    (iterateModuleFunctor T p).Additive := by
  induction p with
  | zero => change (𝟭 X.Modules).Additive; infer_instance
  | succ p ih => change (T ⋙ iterateModuleFunctor T p).Additive; infer_instance

private theorem subsingleton_H_biprod (M N : X.Modules) (q : ℕ)
    [Subsingleton (M.H q)] [Subsingleton (N.H q)] : Subsingleton ((M ⊞ N).H q) := by
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ z : (M ⊞ N).H q, z = 0 by rw [h x, h y]
  intro z
  have h := H.map_add_apply
    (biprod.fst ≫ biprod.inl : M ⊞ N ⟶ M ⊞ N)
    (biprod.snd ≫ biprod.inr : M ⊞ N ⟶ M ⊞ N) q z
  rw [biprod.total, H.map_id_apply, H.map_comp_apply, H.map_comp_apply,
    Subsingleton.elim (H.map biprod.fst q z) 0,
    Subsingleton.elim (H.map biprod.snd q z) 0, map_zero, map_zero, add_zero] at h
  exact h

private theorem subsingleton_H_iterate_koszulCones (T : X.Modules ⥤ X.Modules) [T.Additive]
    (ss : List (T ⟶ 𝟭 X.Modules)) (M : X.Modules) (q d : ℕ)
    (hM : ∀ p : ℕ, p < d → Subsingleton (((iterateModuleFunctor T p).obj M).H q)) :
    ∀ j p : ℕ, j + p < d → Subsingleton
      (((iterateModuleFunctor T p).obj ((koszulCones T ss ((single X.Modules (.up ℤ) 0).obj M)).X
        (-(j : ℤ)))).H q) := by
  let base := (single X.Modules (.up ℤ) 0).obj M
  have hbase : ∀ i > 0, IsZero (base.X i) := fun i hi =>
    isZero_single_obj_X (.up ℤ) 0 M i (by omega)
  induction ss using List.reverseRecOn with
  | nil =>
      intro j p hp
      change Subsingleton (((iterateModuleFunctor T p).obj (base.X (-(j : ℤ)))).H q)
      rcases j with _ | j
      · simpa [base] using hM p (by omega)
      · have hz : IsZero (base.X (-(↑(j + 1) : ℤ))) :=
          isZero_single_obj_X (.up ℤ) 0 M _ (by omega)
        exact subsingleton_H_of_isZero ((iterateModuleFunctor T p).map_isZero hz) q
  | append_singleton ss a ih =>
      intro j p hjp
      let K := koszulCones T ss base
      let F := iterateModuleFunctor T p
      have : F.Additive := iterateModuleFunctor_additive T p
      have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
      have hfold : koszulCones T (ss ++ [a]) base = coneActionComplex T a K := by
        simp [koszulCones, K, List.foldl_append]
      change Subsingleton ((F.obj ((koszulCones T (ss ++ [a]) base).X (-(j : ℤ)))).H q)
      rw [hfold]
      let n : ℤ := -(j : ℤ)
      let e : (coneActionComplex T a K).X n ≅ T.obj (K.X (n + 1)) ⊞ K.X n :=
        homotopyCofiber.XIsoBiprod (coneAction T a K) n (n + 1) rfl
      have h₁ : Subsingleton ((F.obj (T.obj (K.X (n + 1)))).H q) := by
        cases j with
        | zero =>
            have hz : IsZero (K.X (n + 1)) := isZero_pos_koszulCones T ss base hbase _ (by simp [n])
            exact subsingleton_H_of_isZero (F.map_isZero (T.map_isZero hz)) q
        | succ j =>
            have heq : n + 1 = -(j : ℤ) := by dsimp [n]; omega
            rw [heq]
            exact ih j (p + 1) (by omega)
      have h₂ : Subsingleton ((F.obj (K.X n)).H q) := ih j p hjp
      have := subsingleton_H_biprod (F.obj (T.obj (K.X (n + 1)))) (F.obj (K.X n)) q
      exact subsingleton_H_of_iso ((F.mapIso e ≪≫ F.mapBiprod _ _).symm) q

private def tensorPow_cancel_inverse {L V : X.Modules} (e : L ⊗ V ≅ 𝟙_ X.Modules) (n : ℕ) :
    L.tensorPow (n + 1) ⊗ V ≅ L.tensorPow n :=
  (L.tensorPowAddIso n 1 ⊗ᵢ Iso.refl V) ≪≫ α_ _ _ _ ≪≫
    (Iso.refl _ ⊗ᵢ (((ρ_ L) ⊗ᵢ Iso.refl V) ≪≫ e)) ≪≫ ρ_ _

private theorem nonempty_iterate_tensorInverse_tensorPow {L V : X.Modules}
    (e : L ⊗ V ≅ 𝟙_ X.Modules) (n p : ℕ) (hp : p ≤ n) :
    Nonempty (((iterateModuleFunctor (tensorRight V) p).obj (L.tensorPow n)) ≅ L.tensorPow (n - p)) := by
  induction p generalizing n with
  | zero => exact ⟨eqToIso (by simp [iterateModuleFunctor])⟩
  | succ p ih =>
      cases n with
      | zero => omega
      | succ n =>
          obtain ⟨a⟩ := ih n (by omega)
          exact ⟨(iterateModuleFunctor (tensorRight V) p).mapIso (tensorPow_cancel_inverse e n) ≪≫
            a ≪≫ eqToIso (by simp)⟩

/-- In the bounded range of the Koszul argument, every cone term in a negative degree has the
required higher coherent vanishing for the symmetric ample line bundle. -/
theorem subsingleton_H_koszulCones_symmetric_ample_terms {k : Type u} [Field k] [CharP k 3]
    (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L V : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L)) (e : L ⊗ V ≅ 𝟙_ A.left.Modules)
    (ss : List (tensorRight V ⟶ 𝟭 A.left.Modules)) (m j q : ℕ) (hj : j < m) (hq : 0 < q) :
    Subsingleton (((koszulCones (tensorRight V) ss
      ((single A.left.Modules (.up ℤ) 0).obj (L.tensorPow m))).X (-(j : ℤ))).H q) := by
  have hM (p : ℕ) (hp : p < m) :
      Subsingleton (((iterateModuleFunctor (tensorRight V) p).obj (L.tensorPow m)).H q) := by
    obtain ⟨a⟩ := nonempty_iterate_tensorInverse_tensorPow e m p hp.le
    have : Subsingleton ((L.tensorPow (m - p)).H q) :=
      subsingleton_H_symmetric_ample_tensorPow_char_three A L hL hsymm (m - p) (by omega) q hq
    exact subsingleton_H_of_iso a.symm q
  exact subsingleton_H_iterate_koszulCones (tensorRight V) ss (L.tensorPow m) q m hM j 0
    (by simpa using hj)

/-- For a finite projective presentation of a symmetric ample line bundle, the last
Koszul differential twisted to degree `m+1` is surjective on global sections once `m`
exceeds the dimension. -/
theorem surjective_H_zero_koszul_d_of_finite_projPresentation_char_three {k : Type u}
    [Field k] [CharP k 3] (A : Over (Spec (.of k))) [GrpObj A] [IsAbelianVariety A]
    (L V : A.left.Modules) (hL : IsAmple A.hom L)
    (hsymm : Nonempty (overPullback ι[A] L ≅ L)) (e : L ⊗ V ≅ 𝟙_ A.left.Modules)
    {N : ℕ} (P : L.ProjPresentation A.hom N) [IsFinite P.toProj]
    (d m : ℕ) (hd : topologicalKrullDim A.left ≤ d) (hm : d < m) :
    let K := koszulCones (tensorRight V)
      (List.ofFn fun i => sectionContraction e (homOfGlobalSection L (P.σ i)))
      ((single A.left.Modules (.up ℤ) 0).obj (L.tensorPow (m + 1)))
    Function.Surjective (H.map (K.d (-1) 0) 0) := by
  let S := List.ofFn fun i => sectionContraction e (homOfGlobalSection L (P.σ i))
  let M := (single A.left.Modules (.up ℤ) 0).obj (L.tensorPow (m + 1))
  let K := koszulCones (tensorRight V) S M
  change Function.Surjective (H.map (K.d (-1) 0) 0)
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := inferInstanceAs (IsProper A.hom)
  have : IsNoetherian A.left := isNoetherian_of_isProper k
  have : L.IsInvertible := hL.isInvertible
  have hK : K.Acyclic := acyclic_koszulCones_of_finite_projPresentation P e M
  have hpos : IsZero (K.X 1) := isZero_pos_koszulCones (tensorRight V) S M
    (fun i hi => isZero_single_obj_X (.up ℤ) 0 _ i (by omega)) 1 (by decide)
  apply surjective_H_zero_d_of_acyclic d hd K hK hpos
  intro i hi hid
  have h := subsingleton_H_koszulCones_symmetric_ample_terms A L V hL hsymm e S
    (m + 1) (i + 1) i (by omega) hi
  rw [show -(i : ℤ) - 1 = -((i + 1 : ℕ) : ℤ) by omega]
  exact h

end
end Fpt.MilneConstant
