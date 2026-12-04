import Fpt.References.MilneConstant.GroundPolarizedQuotient

/-! Transporting a kernel linearization along an isomorphism of ground-field bundles. -/
namespace Fpt.MilneConstant.TateGraph

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.Pseudofunctor CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open CategoryTheory.Pseudofunctor.DescentData'

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1300000
universe u v u₁ v₁

private theorem pullHom_conjugate {C : Type u} [Category.{v} C]
    {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₁,u₁}}
    {X Y Z : C} {a b : Y ⟶ X} {M N : F.obj (.mk (Opposite.op X))}
    (e : M ≅ N) (φ : (F.map a.op.toLoc).toFunctor.obj M ⟶ (F.map b.op.toLoc).toFunctor.obj M)
    (v : Z ⟶ Y) (j l : Z ⟶ X) (hj : v ≫ a = j) (hl : v ≫ b = l) :
    pullHom ((F.map a.op.toLoc).toFunctor.map e.inv ≫ φ ≫ (F.map b.op.toLoc).toFunctor.map e.hom)
      v j l hj hl =
      (F.map j.op.toLoc).toFunctor.map e.inv ≫ pullHom φ v j l hj hl ≫
        (F.map l.op.toLoc).toFunctor.map e.hom := by
  let c := (F.mapComp' a.op.toLoc v.op.toLoc j.op.toLoc (by aesop)).hom.toNatTrans
  let d := (F.mapComp' b.op.toLoc v.op.toLoc l.op.toLoc (by aesop)).inv.toNatTrans
  have h₁ : (F.map j.op.toLoc).toFunctor.map e.inv ≫ c.app M =
      c.app N ≫ (F.map v.op.toLoc).toFunctor.map ((F.map a.op.toLoc).toFunctor.map e.inv) :=
    c.naturality e.inv
  have h₂ : (F.map v.op.toLoc).toFunctor.map ((F.map b.op.toLoc).toFunctor.map e.hom) ≫ d.app N =
      d.app M ≫ (F.map l.op.toLoc).toFunctor.map e.hom := d.naturality e.hom
  dsimp only [c,d] at h₁ h₂
  dsimp only [pullHom]
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₁, h₂]

variable {X Y : Scheme.{u}} {f : X ⟶ Y}
    {s : ChosenPullback f f} {t : ChosenPullback₃ s s s} {L M : X.Modules}
local notation "𝒞" => Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

local notation "mapAt[" j "]" => (Scheme.Modules.pullback j)

private def conjugatedOverlap (lin : OverlapLinearization f s t L) (e : L ≅ M) :
    mapAt[s.p₁].obj M ≅ mapAt[s.p₂].obj M :=
  mapAt[s.p₁].mapIso e.symm ≪≫ lin.iso ≪≫ mapAt[s.p₂].mapIso e

set_option backward.isDefEq.respectTransparency false in
private theorem conjugatedComparison (lin : OverlapLinearization f s t L) (e : L ≅ M)
    {Z : Scheme.{u}} (w : Z ⟶ Y) (j l : Z ⟶ X)
    (hj : j ≫ f = w := by cat_disch) (hl : l ≫ f = w := by cat_disch) :
    pullHom' (F := 𝒞) (f := fun _ : Unit => f) (sq := fun _ _ => s)
      (obj := fun _ => M) (obj' := fun _ => M) (fun _ _ => (conjugatedOverlap lin e).hom)
      w (i₁ := ()) (i₂ := ()) j l hj hl =
      mapAt[j].map e.inv ≫
      pullHom' (F := 𝒞) (f := fun _ : Unit => f) (sq := fun _ _ => s)
        (obj := fun _ => L) (obj' := fun _ => L) (fun _ _ => lin.iso.hom)
        w (i₁ := ()) (i₂ := ()) j l hj hl ≫ mapAt[l].map e.hom := by
  let v := s.isPullback.lift j l (hj.trans hl.symm)
  exact pullHom_conjugate (F := 𝒞) (a := s.p₁) (b := s.p₂) e lin.iso.hom v j l
    (s.isPullback.lift_fst _ _ _) (s.isPullback.lift_snd _ _ _)

private theorem conjugated_comp {C : Type u} [Category.{v} C] {X Y Z X' Y' Z' : C}
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (hc : f ≫ g = h) :
    (a.inv ≫ f ≫ b.hom) ≫ (b.inv ≫ g ≫ c.hom) = a.inv ≫ h ≫ c.hom := by
  simp [Category.assoc, ← hc]

private theorem conjugated_id {C : Type u} [Category.{v} C] {X X' : C}
    (a : X ≅ X') {f : X ⟶ X} (hf : f = 𝟙 X) : a.inv ≫ f ≫ a.hom = 𝟙 X' := by
  simp [hf]

set_option backward.isDefEq.respectTransparency false in
/-- Conjugating every comparison by the restrictions of the same bundle
isomorphism preserves the identity and cocycle laws. -/
def OverlapLinearization.ofIso (lin : OverlapLinearization f s t L) (e : L ≅ M) :
    OverlapLinearization f s t M where
  iso := conjugatedOverlap lin e
  identity := (conjugatedComparison lin e f (𝟙 X) (𝟙 X)).trans
    (conjugated_id (mapAt[𝟙 X].mapIso e) lin.identity)
  compose := (congrArg₂ (fun x y => x ≫ y)
    (conjugatedComparison lin e t.p t.p₁ t.p₂)
    (conjugatedComparison lin e t.p t.p₂ t.p₃)).trans
    ((conjugated_comp (mapAt[t.p₁].mapIso e) (mapAt[t.p₂].mapIso e)
      (mapAt[t.p₃].mapIso e) lin.compose).trans (conjugatedComparison lin e t.p t.p₁ t.p₃).symm)

/-- Kernel linearizability is invariant under isomorphism of the arithmetic bundle. -/
theorem HasGroundKernelLinearization.ofIso {k : Type u} [Field k]
    {A B : Over (Spec (.of k))} [GrpObj A] {q : A ⟶ B} {L M : A.left.Modules}
    (lin : HasGroundKernelLinearization q L) (e : L ≅ M) : HasGroundKernelLinearization q M := by
  obtain ⟨H, hg, i, ker, ⟨ell⟩⟩ := lin
  let : GrpObj H := hg
  exact ⟨H, hg, i, ker, ⟨ell.ofIso e⟩⟩

end
end Fpt.MilneConstant.TateGraph
