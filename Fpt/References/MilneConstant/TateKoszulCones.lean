import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic

/-! Iterated cones for Koszul resolutions and the local acyclicity criterion. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits HomologicalComplex

universe u v u' v'

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Apply a transformation into the identity functor degreewise. -/
def coneAction (T : C ⥤ C) [T.Additive] (a : T ⟶ 𝟭 C) (K : CochainComplex C ℤ) :
    (T.mapHomologicalComplex (.up ℤ)).obj K ⟶ K where
  f i := a.app (K.X i)
  comm' i j _ := (a.naturality (K.d i j)).symm

/-- Adjoin a Koszul factor using the cone of its multiplication map. -/
def coneActionComplex (T : C ⥤ C) [T.Additive] (a : T ⟶ 𝟭 C) (K : CochainComplex C ℤ) :
    CochainComplex C ℤ :=
  CochainComplex.mappingCone (coneAction T a K)

/-- Iterate the cone construction using the specified multiplication maps. -/
def koszulCones (T : C ⥤ C) [T.Additive] (ss : List (T ⟶ 𝟭 C)) (K : CochainComplex C ℤ) :
    CochainComplex C ℤ := ss.foldl (fun V a => coneActionComplex T a V) K

/-- A Koszul construction starting in nonpositive degrees stays in nonpositive degrees. -/
theorem isZero_pos_koszulCones (T : C ⥤ C) [T.Additive] (ss : List (T ⟶ 𝟭 C))
    (K : CochainComplex C ℤ) (hK : ∀ i > 0, IsZero (K.X i)) :
    ∀ i > 0, IsZero ((koszulCones T ss K).X i) := by
  induction ss generalizing K with
  | nil => exact hK
  | cons a ss ih =>
      apply ih
      intro i hi
      exact (CochainComplex.mappingCone.isZero_X_iff (coneAction T a K) i).2
        ⟨T.map_isZero (hK (i + 1) (by omega)), hK i hi⟩

variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive] (T : C ⥤ C) [T.Additive]

private theorem acyclic_of_iso {K L : CochainComplex D ℤ} (h : K.Acyclic) (e : K ≅ L) :
    L.Acyclic := fun i => (exactAt_iff_of_quasiIsoAt e.hom i).1 (h i)

private theorem isIso_map_coneAction (a : T ⟶ 𝟭 C) (ha : ∀ M, IsIso (F.map (a.app M)))
    (K : CochainComplex C ℤ) :
    IsIso ((F.mapHomologicalComplex (.up ℤ)).map (coneAction T a K)) := by
  let ψ := (F.mapHomologicalComplex (.up ℤ)).map (coneAction T a K)
  have : ∀ i, IsIso (ψ.f i) := fun i => ha (K.X i)
  exact HomologicalComplex.Hom.isIso_of_components ψ

private theorem acyclic_map_coneAction_of_iso (a : T ⟶ 𝟭 C)
    (ha : ∀ M, IsIso (F.map (a.app M))) (K : CochainComplex C ℤ) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (coneActionComplex T a K)).Acyclic := by
  let ψ := (F.mapHomologicalComplex (.up ℤ)).map (coneAction T a K)
  have : IsIso ψ := isIso_map_coneAction F T a ha K
  exact acyclic_of_iso ((CochainComplex.mappingCone.quasiIso_iff_acyclic ψ).1 inferInstance)
    (CochainComplex.mappingCone.mapHomologicalComplexIso (coneAction T a K) F).symm

private theorem acyclic_map_coneAction_of_acyclic (a r : T ⟶ 𝟭 C)
    (hr : ∀ M, IsIso (F.map (r.app M))) (K : CochainComplex C ℤ)
    (hK : ((F.mapHomologicalComplex (.up ℤ)).obj K).Acyclic) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (coneActionComplex T a K)).Acyclic := by
  let G := F.mapHomologicalComplex (.up ℤ)
  let ψ := G.map (coneAction T a K)
  have hIso : IsIso (G.map (coneAction T r K)) := isIso_map_coneAction F T r hr K
  have hA : (G.obj ((T.mapHomologicalComplex (.up ℤ)).obj K)).Acyclic :=
    acyclic_of_iso hK (asIso (G.map (coneAction T r K))).symm
  have hψ : QuasiIso ψ := (quasiIso_iff ψ).2 fun i =>
    (quasiIsoAt_iff_exactAt ψ i (hA i)).2 (hK i)
  exact acyclic_of_iso ((CochainComplex.mappingCone.quasiIso_iff_acyclic ψ).1 hψ)
    (CochainComplex.mappingCone.mapHomologicalComplexIso (coneAction T a K) F).symm

private theorem acyclic_map_koszulCones_of_acyclic (r : T ⟶ 𝟭 C)
    (hr : ∀ M, IsIso (F.map (r.app M))) (ss : List (T ⟶ 𝟭 C)) (K : CochainComplex C ℤ)
    (hK : ((F.mapHomologicalComplex (.up ℤ)).obj K).Acyclic) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (koszulCones T ss K)).Acyclic := by
  induction ss generalizing K with
  | nil => exact hK
  | cons a ss ih =>
      exact ih _ (acyclic_map_coneAction_of_acyclic F T a r hr K hK)

/-- If one multiplication map becomes an isomorphism after `F`, the entire iterated cone is
acyclic after `F`. This applies in particular to a stalk where one of the sections is a frame. -/
theorem acyclic_map_koszulCones_of_mem_iso (ss : List (T ⟶ 𝟭 C)) (K : CochainComplex C ℤ)
    (r : T ⟶ 𝟭 C) (hmem : r ∈ ss) (hr : ∀ M, IsIso (F.map (r.app M))) :
    ((F.mapHomologicalComplex (.up ℤ)).obj (koszulCones T ss K)).Acyclic := by
  induction ss generalizing K with
  | nil => cases hmem
  | cons a ss ih =>
      rcases List.mem_cons.mp hmem with he | hmem
      · subst a
        exact acyclic_map_koszulCones_of_acyclic F T r hr ss _
          (acyclic_map_coneAction_of_iso F T r hr K)
      · exact ih _ hmem

end
end Fpt.MilneConstant
