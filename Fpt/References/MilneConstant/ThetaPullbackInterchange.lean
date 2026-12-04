import Fpt.References.MilneConstant.TateThetaPullback

/-! Iterated Cartesian pullback of a module morphism around two equal paths. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Pseudofunctor CategoryTheory.Functor AlgebraicGeometry
open CategoryTheory.Functor.IsStronglyCartesian Scheme.Modules

universe u
noncomputable section
set_option maxHeartbeats 1500000

variable {W X Y Z : Scheme.{u}}

private abbrev moduleProjection := CoGrothendieck.forget modulePullbackPseudofunctor

private theorem cartesianModuleLift {f : X ⟶ Y} {L : Y.Modules} :
    Functor.IsStronglyCartesian moduleProjection f (modulePullbackLift f L) :=
  CoGrothendieck.isStronglyCartesian_homCartesianLift (F := modulePullbackPseudofunctor) L f

private theorem moduleHomLiftOfBase {a b : CoGrothendieck modulePullbackPseudofunctor}
    {g : a.base ⟶ b.base} (t : a ⟶ b) (ht : t.base = g) : IsHomLift moduleProjection g t :=
  ht ▸ IsHomLift.map moduleProjection t

private theorem moduleAt_comp_cartesianLift (f : X ⟶ Y) {M : X.Modules} {L : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pullback f).obj L) :
    (moduleAt X).map a ≫ modulePullbackLift f L =
      (⟨f, a⟩ : moduleOverScheme M ⟶ moduleOverScheme L) := by
  apply CoGrothendieck.Hom.ext _ _ (Category.id_comp f)
  have h := CoGrothendieck.Hom.congr (Category.id_comp (modulePullbackLift f L))
  have hp := congrArg (fun q : X ⟶ Y => (Scheme.Modules.pullback q).obj L)
    (Category.id_comp f).symm
  change (a ≫ (pullbackId X).inv.app ((Scheme.Modules.pullback f).obj L)) ≫
      (Scheme.Modules.pullback (𝟙 X)).map (𝟙 _) ≫ (pullbackComp (𝟙 X) f).hom.app L =
    a ≫ eqToHom hp
  change (pullbackId X).inv.app ((Scheme.Modules.pullback f).obj L) ≫
      (Scheme.Modules.pullback (𝟙 X)).map (𝟙 _) ≫ (pullbackComp (𝟙 X) f).hom.app L =
    𝟙 _ ≫ eqToHom hp at h
  have h' := h.trans (Category.id_comp (eqToHom hp))
  simpa only [Category.assoc] using congrArg (a ≫ ·) h'

/-- The pullback-composition comparison identifies a composite of two
Cartesian lifts with the canonical lift of the composite. -/
theorem modulePullbackLift_comp (f : W ⟶ X) (g : X ⟶ Z) (L : Z.Modules) :
    (moduleAt W).map ((pullbackComp f g).hom.app L) ≫ modulePullbackLift (f ≫ g) L =
      modulePullbackLift f ((Scheme.Modules.pullback g).obj L) ≫ modulePullbackLift g L := by
  rw [moduleAt_comp_cartesianLift]
  apply CoGrothendieck.Hom.ext _ _ (show f ≫ g = f ≫ g from rfl)
  change (pullbackComp f g).hom.app L =
    (𝟙 _ ≫ (Scheme.Modules.pullback f).map (𝟙 ((Scheme.Modules.pullback g).obj L)) ≫
      (pullbackComp f g).hom.app L) ≫ eqToHom rfl
  rw [(Scheme.Modules.pullback f).map_id, eqToHom_refl]
  simp only [Category.id_comp, Category.comp_id]

private theorem modulePullbackLift_congr {f g : W ⟶ Z} (w : f = g) (L : Z.Modules) :
    (moduleAt W).map ((pullbackCongr w).hom.app L) ≫ modulePullbackLift g L =
      modulePullbackLift f L := by
  subst g
  rw [moduleAt_comp_cartesianLift]
  rfl

/-- The comparison of pullbacks along the two paths around a commuting diamond. -/
def pullbackDiamondComparison (p : W ⟶ X) (q : X ⟶ Z) (r : W ⟶ Y) (s : Y ⟶ Z)
    (w : p ≫ q = r ≫ s) :
    Scheme.Modules.pullback q ⋙ Scheme.Modules.pullback p ≅
      Scheme.Modules.pullback s ⋙ Scheme.Modules.pullback r :=
  pullbackComp p q ≪≫ pullbackCongr w ≪≫ (pullbackComp r s).symm

/-- The comparison intertwines the composite Cartesian lifts. -/
theorem modulePullbackLift_diamond (p : W ⟶ X) (q : X ⟶ Z) (r : W ⟶ Y) (s : Y ⟶ Z)
    (w : p ≫ q = r ≫ s) (L : Z.Modules) :
    (moduleAt W).map ((pullbackDiamondComparison p q r s w).hom.app L) ≫
      modulePullbackLift r ((Scheme.Modules.pullback s).obj L) ≫ modulePullbackLift s L =
    modulePullbackLift p ((Scheme.Modules.pullback q).obj L) ≫ modulePullbackLift q L := by
  have aux : (moduleAt W).map ((pullbackComp r s).inv.app L) ≫
      modulePullbackLift r ((Scheme.Modules.pullback s).obj L) ≫ modulePullbackLift s L =
      modulePullbackLift (r ≫ s) L := by
    rw [← modulePullbackLift_comp, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
      (moduleAt W).map_id ((Scheme.Modules.pullback (r ≫ s)).obj L), Category.id_comp]
  change (moduleAt W).map ((pullbackComp p q).hom.app L ≫ (pullbackCongr w).hom.app L ≫
    (pullbackComp r s).inv.app L) ≫ _ = _
  rw [(moduleAt W).map_comp, (moduleAt W).map_comp]
  simp only [Category.assoc]
  rw [aux, modulePullbackLift_congr, modulePullbackLift_comp]

/-- Pull back a module endomorphism around either path of a commuting
diamond. The comparison of the two iterated pullbacks intertwines the results. -/
theorem modulePullbackMap_diamond
    (p : W ⟶ X) (q : X ⟶ Z) (r : W ⟶ Y) (s : Y ⟶ Z) (w : p ≫ q = r ≫ s)
    (L : Z.Modules) (t : moduleOverScheme L ⟶ moduleOverScheme L)
    (a : W ⟶ W) (b : X ⟶ X) (c : Y ⟶ Y)
    (hq : q ≫ t.base = b ≫ q) (hs : s ≫ t.base = c ≫ s)
    (hp : p ≫ b = a ≫ p) (hr : r ≫ c = a ≫ r) :
    let tq := modulePullbackMap q L t b hq
    let ts := modulePullbackMap s L t c hs
    let tp := modulePullbackMap p ((Scheme.Modules.pullback q).obj L) tq a
      ((congrArg (p ≫ ·) (modulePullbackMap_base q L t b hq)).trans hp)
    let tr := modulePullbackMap r ((Scheme.Modules.pullback s).obj L) ts a
      ((congrArg (r ≫ ·) (modulePullbackMap_base s L t c hs)).trans hr)
    let E := (moduleAt W).map ((pullbackDiamondComparison p q r s w).hom.app L)
    tp ≫ E = E ≫ tr := by
  intro tq ts tp tr E
  let l := modulePullbackLift p ((Scheme.Modules.pullback q).obj L) ≫ modulePullbackLift q L
  let m := modulePullbackLift r ((Scheme.Modules.pullback s).obj L) ≫ modulePullbackLift s L
  have compat : E ≫ m = l := modulePullbackLift_diamond p q r s w L
  have tp_fac : tp ≫ l = l ≫ t := by
    simp only [l, tp, tq, Category.assoc, modulePullbackMap_fac, modulePullbackMap_fac_assoc]
  have tr_fac : tr ≫ m = m ≫ t := by
    simp only [m, tr, ts, Category.assoc, modulePullbackMap_fac, modulePullbackMap_fac_assoc]
  have tp_base : tp.base = a := modulePullbackMap_base _ _ _ _ _
  have tr_base : tr.base = a := modulePullbackMap_base _ _ _ _ _
  let : Functor.IsStronglyCartesian moduleProjection r
      (modulePullbackLift r ((Scheme.Modules.pullback s).obj L)) := cartesianModuleLift
  let : Functor.IsStronglyCartesian moduleProjection s (modulePullbackLift s L) := cartesianModuleLift
  let : Functor.IsStronglyCartesian moduleProjection (r ≫ s) m := by
    dsimp only [m]
    infer_instance
  let : IsHomLift moduleProjection a (tp ≫ E) := moduleHomLiftOfBase _ (by
    change tp.base ≫ 𝟙 W = a
    rw [tp_base, Category.comp_id])
  let : IsHomLift moduleProjection a (E ≫ tr) := moduleHomLiftOfBase _ (by
    change 𝟙 W ≫ tr.base = a
    rw [tr_base, Category.id_comp])
  apply Functor.IsStronglyCartesian.ext moduleProjection (r ≫ s) m a
  calc
    (tp ≫ E) ≫ m = tp ≫ l :=
      (Category.assoc _ _ _).trans (congrArg (tp ≫ ·) compat)
    _ = l ≫ t := tp_fac
    _ = E ≫ m ≫ t := (congrArg (· ≫ t) compat).symm.trans (Category.assoc _ _ _)
    _ = E ≫ tr ≫ m := congrArg (E ≫ ·) tr_fac.symm
    _ = (E ≫ tr) ≫ m := (Category.assoc _ _ _).symm

/-- The canonical Cartesian lifts are natural in the module being pulled back. -/
theorem modulePullbackLift_naturality (f : X ⟶ Y) {M N : Y.Modules} (u : M ⟶ N) :
    (moduleAt X).map ((Scheme.Modules.pullback f).map u) ≫ modulePullbackLift f N =
      modulePullbackLift f M ≫ (moduleAt Y).map u := by
  rw [moduleAt_comp_cartesianLift]
  symm
  apply CoGrothendieck.Hom.ext _ _ (Category.comp_id f)
  let F := Scheme.Modules.pullback f
  let hp := congrArg (fun q : X ⟶ Y => (Scheme.Modules.pullback q).obj N)
    (Category.comp_id f).symm
  have h := CoGrothendieck.Hom.congr (Category.comp_id (modulePullbackLift f N))
  change 𝟙 _ ≫ F.map ((pullbackId Y).inv.app N) ≫ (pullbackComp f (𝟙 Y)).hom.app N =
    𝟙 _ ≫ eqToHom hp at h
  have unit : F.map ((pullbackId Y).inv.app N) ≫ (pullbackComp f (𝟙 Y)).hom.app N =
    eqToHom hp :=
    (Category.id_comp _).symm.trans (h.trans (Category.id_comp _))
  change 𝟙 _ ≫ F.map (u ≫ (pullbackId Y).inv.app N) ≫ (pullbackComp f (𝟙 Y)).hom.app N =
    F.map u ≫ eqToHom hp
  rw [F.map_comp]
  simp only [Category.assoc, unit, Category.id_comp]

/-- Pulling back two intertwined module maps also pulls back the intertwiner. -/
theorem modulePullbackMap_intertwines (f : X ⟶ Y) {M N : Y.Modules} (u : M ⟶ N)
    (v : moduleOverScheme M ⟶ moduleOverScheme M)
    (z : moduleOverScheme N ⟶ moduleOverScheme N)
    (g : X ⟶ X) (hv : f ≫ v.base = g ≫ f) (hz : f ≫ z.base = g ≫ f)
    (intertwines : (moduleAt Y).map u ≫ z = v ≫ (moduleAt Y).map u) :
    (moduleAt X).map ((Scheme.Modules.pullback f).map u) ≫ modulePullbackMap f N z g hz =
      modulePullbackMap f M v g hv ≫ (moduleAt X).map ((Scheme.Modules.pullback f).map u) := by
  let U := (moduleAt X).map ((Scheme.Modules.pullback f).map u)
  let V := (moduleAt Y).map u
  let v' := modulePullbackMap f M v g hv
  let z' := modulePullbackMap f N z g hz
  let p := modulePullbackLift f M
  let q := modulePullbackLift f N
  have square : U ≫ q = p ≫ V := modulePullbackLift_naturality f u
  have vz : v' ≫ p = p ≫ v := modulePullbackMap_fac f M v g hv
  have zz : z' ≫ q = q ≫ z := modulePullbackMap_fac f N z g hz
  change U ≫ z' = v' ≫ U
  let : Functor.IsStronglyCartesian moduleProjection f q := cartesianModuleLift
  let : IsHomLift moduleProjection g (U ≫ z') := moduleHomLiftOfBase _ (by
    change 𝟙 X ≫ z'.base = g
    rw [Category.id_comp, modulePullbackMap_base f N z g hz])
  let : IsHomLift moduleProjection g (v' ≫ U) := moduleHomLiftOfBase _ (by
    change v'.base ≫ 𝟙 X = g
    rw [Category.comp_id, modulePullbackMap_base f M v g hv])
  apply Functor.IsStronglyCartesian.ext moduleProjection f q g
  calc
    (U ≫ z') ≫ q = U ≫ q ≫ z := (Category.assoc _ _ _).trans (congrArg (U ≫ ·) zz)
    _ = p ≫ V ≫ z := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ z) square).trans (Category.assoc _ _ _))
    _ = p ≫ v ≫ V := congrArg (p ≫ ·) intertwines
    _ = v' ≫ p ≫ V := (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ V) vz.symm).trans (Category.assoc _ _ _))
    _ = (v' ≫ U) ≫ q := (congrArg (v' ≫ ·) square.symm).trans (Category.assoc _ _ _).symm

end
end Fpt.MilneConstant
