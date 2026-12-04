import Nyll.SchemeTheory.Modules.Descent.ToDescentDataMapBijective

/-! Isomorphisms of line bundles on the translation graphs glue uniquely
because the graphs form a disjoint open cover of the kernel pair. -/
namespace Fpt.MilneConstant
open CategoryTheory AlgebraicGeometry
noncomputable section
set_option quotPrecheck false
universe u
local notation "𝓜" => Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

private theorem hom_eq_on_empty {X : Scheme.{u}} [IsEmpty X] {L M : X.Modules}
    (f g : L ⟶ M) : f = g := by
  let charts (_ : Empty) := 𝟙 X
  have : ∀ i, IsOpenImmersion (charts i) := fun _ => inferInstanceAs (IsOpenImmersion (𝟙 X))
  apply (Scheme.Modules.toDescentData_map_bijective_of_openCover charts
    (fun x => isEmptyElim x) L M).1
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  exact i.elim

variable {X : Scheme.{u}} (U : X.OpenCover) {L M : X.Modules}

theorem modules_hom_ext_on_cover {f g : L ⟶ M}
    (agree : ∀ i, (Scheme.Modules.pullback (U.f i)).map f =
      (Scheme.Modules.pullback (U.f i)).map g) : f = g := by
  apply (Scheme.Modules.toDescentData_map_bijective_of_openCover U.f
    (fun x => ⟨U.idx x,U.covers x⟩) L M).1
  exact Pseudofunctor.DescentData.hom_ext agree

variable (disjoint : Pairwise fun i j => Disjoint (Set.range (U.f i)) (Set.range (U.f j)))
include disjoint

set_option maxHeartbeats 600000 in
theorem exists_module_hom_of_disjoint_cover
    (maps : ∀ i, (Scheme.Modules.pullback (U.f i)).obj L ⟶
      (Scheme.Modules.pullback (U.f i)).obj M) :
    ∃ f : L ⟶ M, ∀ i, (Scheme.Modules.pullback (U.f i)).map f = maps i := by
  let D := (𝓜).toDescentData U.f
  let w : D.obj L ⟶ D.obj M := {
    hom := maps
    comm := by
      intro T q i j a b ha hb
      by_cases h : i = j
      · subst j
        have same : a = b := (cancel_mono (U.f i)).mp (ha.trans hb.symm)
        subst b
        rw [(D.obj M).hom_self q a ha, (D.obj L).hom_self q a ha, Category.comp_id, Category.id_comp]
      · have : IsEmpty T := ⟨fun x => Set.disjoint_left.mp (disjoint h)
          (show q x ∈ Set.range (U.f i) from ⟨a x, congrArg (fun z : T ⟶ X => z x) ha⟩)
          (show q x ∈ Set.range (U.f j) from ⟨b x, congrArg (fun z : T ⟶ X => z x) hb⟩)⟩
        exact hom_eq_on_empty _ _ }
  obtain ⟨f, hf⟩ := (Scheme.Modules.toDescentData_map_bijective_of_openCover U.f
    (fun x => ⟨U.idx x,U.covers x⟩) L M).2 w
  exact ⟨f, fun i => congrArg (fun t : D.obj L ⟶ D.obj M => t.hom i) hf⟩

/-- The glued isomorphism restricts to the prescribed isomorphism on every chart. -/
theorem exists_module_iso_of_disjoint_cover
    (isos : ∀ i, (Scheme.Modules.pullback (U.f i)).obj L ≅
      (Scheme.Modules.pullback (U.f i)).obj M) :
    ∃ e : L ≅ M, ∀ i, (Scheme.Modules.pullback (U.f i)).mapIso e = isos i := by
  obtain ⟨f,hf⟩ := exists_module_hom_of_disjoint_cover U disjoint (fun i => (isos i).hom)
  obtain ⟨g,hg⟩ := exists_module_hom_of_disjoint_cover U disjoint (fun i => (isos i).inv)
  have fg : f ≫ g = 𝟙 _ := modules_hom_ext_on_cover U fun i => by
    rw [Functor.map_comp, hf, hg, Iso.hom_inv_id, (Scheme.Modules.pullback (U.f i)).map_id]
  have gf : g ≫ f = 𝟙 _ := modules_hom_ext_on_cover U fun i => by
    rw [Functor.map_comp, hg, hf, Iso.inv_hom_id, (Scheme.Modules.pullback (U.f i)).map_id]
  exact ⟨⟨f,g,fg,gf⟩, fun i => Iso.ext (hf i)⟩

end
end Fpt.MilneConstant
