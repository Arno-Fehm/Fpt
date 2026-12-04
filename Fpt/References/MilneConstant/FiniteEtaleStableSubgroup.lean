import Fpt.References.MilneConstant.FiniteEtaleGroupMaps
import Mathlib.CategoryTheory.Galois.Equivalence
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-! Stable subgroups of geometric points give finite étale subgroup schemes. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory CategoryTheory.Limits CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CartesianMonoidalCategory MonoidalCategory MonObj
open scoped FintypeCatDiscrete
universe u
noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [IsSepClosure k K] [IsSepClosed K]

set_option maxHeartbeats 600000 in
/-- A stable subset of a finite geometric fiber is the fiber of an open
and closed subscheme over the ground field. -/
theorem finiteEtale_realizes_stable_subset (X : FiniteEtale (Spec (.of k)))
    (S : Set (GPoint (k := k) (K := K) ⟶ X.toComma))
    (stable : ∀ (σ : K ≃ₐ[k] K) x, x ∈ S → geometricBaseAut σ ≫ x ∈ S) :
    ∃ (H : FiniteEtale (Spec (.of k))) (i : H ⟶ X),
      IsOpenImmersion i.left ∧ IsClosedImmersion i.left ∧
      ∃ e : (GPoint (k := k) (K := K) ⟶ H.toComma) ≃ S,
        ∀ x, (e x).val = x ≫ i.hom := by
  classical
  let F := fib k K
  let ex := fiberObjEquivHom (ξ k K) X
  let D : SubMulAction (Aut F) (F.obj X) := {
    carrier := {x | ex x ∈ S}
    smul_mem' := fun g x hx => by
      obtain ⟨σ, rfl⟩ := (absoluteGaloisToFiberAutMulEquiv k K inferInstance).surjective g
      change ex (σ • x) ∈ S
      rw [algEquiv_smul_fiber_def, ex.apply_symm_apply]
      exact stable σ (ex x) hx }
  let Y := Action.FintypeCat.ofMulAction (Aut F) (FintypeCat.of D)
  let G := functorToContAction F
  have hY : Y.IsContinuous := by
    rw [Action.isContinuous_def]
    let : TopologicalSpace D := ⊥
    let : DiscreteTopology D := ⟨rfl⟩
    have hcont : Continuous fun p : Aut F × F.obj X => p.1 • p.2 :=
      (G.obj X).property.1
    have hinc : Continuous (Subtype.val : D → F.obj X) := continuous_of_discreteTopology
    have hemb : Topology.IsEmbedding (Subtype.val : D → F.obj X) :=
      (hinc.isClosedEmbedding Subtype.val_injective).isEmbedding
    change Continuous fun p : Aut F × D => p.1 • p.2
    apply hemb.continuous_iff.mpr
    exact hcont.comp (continuous_fst.prodMk (hinc.comp continuous_snd))
  let Y' : ContAction FintypeCat (Aut F) := ⟨Y, hY⟩
  let inc : Y' ⟶ G.obj X := ⟨{
    hom := FintypeCat.homMk Subtype.val
    comm := fun g => by ext x; rfl }⟩
  let H := G.objPreimage Y'
  let iso := G.objObjPreimageIso Y'
  let i := G.preimage (iso.hom ≫ inc)
  let forgetAction := forget₂ (ContAction FintypeCat (Aut F)) FintypeCat
  let e := FintypeCat.equivEquivIso.symm (forgetAction.mapIso iso)
  have hmap (x : F.obj H) : F.map i x = (e x).val := by
    have eq := G.map_preimage (iso.hom ≫ inc)
    exact congrArg (fun f : G.obj H ⟶ G.obj X => forgetAction.map f x) eq
  have hi : Function.Injective (F.map i) := by
    intro x y heq
    apply e.injective
    apply Subtype.ext
    rw [← hmap x, ← hmap y, heq]
  have : Mono i := F.mono_of_mono_map (ConcreteCategory.mono_of_injective _ hi)
  obtain ⟨hiOpen, hiClosed⟩ := (FiniteEtale.mono_iff _ _ _ i).mp inferInstance
  let exD : D ≃ S :=
    Equiv.subtypeEquiv ex fun _ => Iff.rfl
  let eh := fiberObjEquivHom (ξ k K) H
  refine ⟨H, i, hiOpen, hiClosed, eh.symm.trans (e.trans exD), ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := eh.surjective x
  change ex (e (eh.symm (eh y))).val = eh y ≫ i.hom
  rw [eh.symm_apply_apply, ← hmap, ← fiberObjEquivHom_naturality]

private theorem lift_through_geometric_image {T H X : Over (Spec (.of k))}
    [IsFiniteEtale T.hom] [IsFiniteEtale H.hom] [IsFiniteEtale X.hom]
    (i : H ⟶ X) [Mono i] {S : Set (GPoint (k := k) (K := K) ⟶ X)}
    (e : (GPoint (k := k) (K := K) ⟶ H) ≃ S) (he : ∀ x, (e x).val = x ≫ i)
    (f : T ⟶ X) (inImage : ∀ x : GPoint (k := k) (K := K) ⟶ T, x ≫ f ∈ S) :
    ∃ g : T ⟶ H, g ≫ i = f := by
  let onPoint (x : GPoint (k := k) (K := K) ⟶ T) := e.symm ⟨x ≫ f, inImage x⟩
  have hp (x : GPoint (k := k) (K := K) ⟶ T) : onPoint x ≫ i = x ≫ f :=
    (he (onPoint x)).symm.trans (congrArg Subtype.val (e.apply_symm_apply ⟨x ≫ f, inImage x⟩))
  have eqv (σ : K ≃ₐ[k] K) (x : GPoint (k := k) (K := K) ⟶ T) :
      onPoint (geometricBaseAut σ ≫ x) = geometricBaseAut σ ≫ onPoint x := by
    apply (cancel_mono i).mp
    simp only [Category.assoc, hp]
  obtain ⟨g, hg⟩ := realizes_geometric_map (X := FiniteEtale.mk T.hom)
    (Y := FiniteEtale.mk H.hom) onPoint (fun σ x => eqv σ x)
  let g' : T ⟶ H := g.hom
  have hg' (x : GPoint (k := k) (K := K) ⟶ T) : x ≫ g' = onPoint x := hg x
  refine ⟨g', finiteEtale_ext_points (K := K) ?_⟩
  intro x
  rw [← Category.assoc, hg' x, hp]

set_option maxHeartbeats 600000 in
private theorem subgroupObj_of_lifts {H X : Over (Spec (.of k))} [GrpObj X]
    (i : H ⟶ X) [Mono i]
    (unit : 𝟙_ (Over (Spec (.of k))) ⟶ H) (hunit : unit ≫ i = η[X])
    (mult : H ⊗ H ⟶ H) (hmult : mult ≫ i = (i ⊗ₘ i) ≫ μ[X])
    (inv : H ⟶ H) (hinv : inv ≫ i = i ≫ ι[X]) :
    ∃ _ : GrpObj H, IsMonHom i := by
  let factors (T : Over (Spec (.of k))) : Subgroup (T ⟶ X) := {
    carrier := Set.range (fun f : T ⟶ H => f ≫ i)
    one_mem' := ⟨toUnit T ≫ unit, by
      change (toUnit T ≫ unit) ≫ i = _
      rw [Category.assoc, hunit, Hom.one_def]⟩
    mul_mem' := by
      rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      refine ⟨lift f g ≫ mult, ?_⟩
      change (lift f g ≫ mult) ≫ i = (f ≫ i) * (g ≫ i)
      rw [Category.assoc, hmult, ← Category.assoc, lift_map, Hom.mul_def]
    inv_mem' := by
      rintro _ ⟨f, rfl⟩
      exact ⟨f ≫ inv, by
        change (f ≫ inv) ≫ i = (f ≫ i)⁻¹
        rw [Category.assoc, hinv, Hom.inv_def, Category.assoc]⟩ }
  let F : (Over (Spec (.of k)))ᵒᵖ ⥤ GrpCat.{u} := {
    obj := fun T => GrpCat.of (factors T.unop)
    map := fun f => GrpCat.ofHom {
      toFun := fun x => ⟨f.unop ≫ x.val, by
        obtain ⟨g, hg⟩ := x.property
        exact ⟨f.unop ≫ g, (Category.assoc _ _ _).trans (congrArg (f.unop ≫ ·) hg)⟩⟩
      map_one' := Subtype.ext (MonObj.comp_one _)
      map_mul' x y := Subtype.ext (MonObj.comp_mul _ x.val y.val) }
    map_id := fun T => by
      ext x
      exact Category.id_comp _
    map_comp := fun f g => by
      ext x
      exact Category.assoc _ _ _ }
  let r : (F ⋙ forget _).RepresentableBy H := {
    homEquiv := fun {T} => Equiv.ofBijective
      (fun f : T ⟶ H => ⟨f ≫ i, ⟨f, rfl⟩⟩ : (T ⟶ H) → factors T)
      ⟨fun _ _ h => (cancel_mono i).mp (congrArg Subtype.val h),
        fun x => by obtain ⟨f, hf⟩ := x.property; exact ⟨f, Subtype.ext hf⟩⟩
    homEquiv_comp := fun f g => Subtype.ext (Category.assoc _ _ _) }
  let : GrpObj H := GrpObj.ofRepresentableBy H F r
  refine ⟨inferInstance, ?_⟩
  constructor
  · have eq := congrArg Subtype.val (r.homEquiv.apply_symm_apply
      (1 : factors (𝟙_ (Over (Spec (.of k))))))
    change η[H] ≫ i = (1 : 𝟙_ (Over (Spec (.of k))) ⟶ X) at eq
    simpa [Hom.one_def] using eq
  · let z : factors (H ⊗ H) := r.homEquiv (fst H H) * r.homEquiv (snd H H)
    have eq := congrArg Subtype.val (r.homEquiv.apply_symm_apply z)
    change μ[H] ≫ i = (fst H H ≫ i) * (snd H H ≫ i) at eq
    rw [Hom.mul_def, ← lift_map, lift_fst_snd, Category.id_comp] at eq
    exact eq

set_option maxHeartbeats 600000 in
/-- A Galois-stable subgroup of the geometric points of a finite étale
group scheme is represented by a finite étale subgroup scheme. -/
theorem finiteEtale_realizes_stable_subgroup (X : Over (Spec (.of k))) [GrpObj X]
    [IsFiniteEtale X.hom]
    (S : Subgroup (GPoint (k := k) (K := K) ⟶ X))
    (stable : ∀ (σ : K ≃ₐ[k] K) x, x ∈ S → geometricBaseAut σ ≫ x ∈ S) :
    ∃ (H : Over (Spec (.of k))) (_ : GrpObj H) (i : H ⟶ X),
      IsFiniteEtale H.hom ∧ IsMonHom i ∧ Mono i ∧ IsClosedImmersion i.left ∧
      ∃ e : (GPoint (k := k) (K := K) ⟶ H) ≃ S, ∀ x, (e x).val = x ≫ i := by
  let X' := FiniteEtale.mk X.hom
  let S' : Set (GPoint (k := k) (K := K) ⟶ X'.toComma) :=
    fun x => (show GPoint (k := k) (K := K) ⟶ X from x) ∈ S
  obtain ⟨H, inc, hopen, hclosed, ex, hex⟩ := finiteEtale_realizes_stable_subset
    (K := K) X' S' (fun σ x hx => stable σ x hx)
  let Y : Over (Spec (.of k)) := H.toComma
  let i : Y ⟶ X := inc.hom
  let adapt : S' ≃ S :=
    ⟨fun x => ⟨x.val, x.property⟩, fun x => ⟨x.val, x.property⟩, fun _ => rfl, fun _ => rfl⟩
  let e : (GPoint (k := k) (K := K) ⟶ Y) ≃ S := ex.trans adapt
  have he (x : GPoint (k := k) (K := K) ⟶ Y) : (e x).val = x ≫ i := hex x
  have hfinite : IsFiniteEtale Y.hom := H.2
  have : Mono i := (Over.forget _).mono_of_mono_map (show Mono inc.left from inferInstance)
  have : IsFiniteEtale (𝟙_ (Over (Spec (.of k)))).hom :=
    @IsFiniteEtale.mk _ _ (𝟙 (Spec (.of k))) inferInstance inferInstance
  have : IsFiniteEtale (Y ⊗ Y).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  obtain ⟨unit, hunit⟩ := lift_through_geometric_image i e he η[X] (by
    intro p
    rw [show p ≫ η[X] = 1 by rw [Hom.one_def, toUnit_unique p]]
    exact S.one_mem)
  obtain ⟨mult, hmult⟩ := lift_through_geometric_image i e he ((i ⊗ₘ i) ≫ μ[X]) (by
    intro p
    have hp : p ≫ (i ⊗ₘ i) ≫ μ[X] =
        ((p ≫ fst Y Y) ≫ i) * ((p ≫ snd Y Y) ≫ i) := by
      rw [Hom.mul_def, ← Category.assoc]
      apply congrArg (· ≫ μ[X])
      apply hom_ext <;> simp
    rw [hp, ← he, ← he]
    exact S.mul_mem (e _).property (e _).property)
  obtain ⟨inv, hinv⟩ := lift_through_geometric_image i e he (i ≫ ι[X]) (by
    intro p
    rw [← Category.assoc, ← Hom.inv_def, ← he]
    exact S.inv_mem (e p).property)
  obtain ⟨group, hom⟩ := subgroupObj_of_lifts i unit hunit mult hmult inv hinv
  exact ⟨Y, group, i, hfinite, hom, inferInstance, hclosed, e, he⟩

end
end Fpt.MilneConstant.TateGraph
