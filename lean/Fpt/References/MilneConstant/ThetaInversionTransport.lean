import Fpt.References.MilneConstant.ThetaPullbackInterchange
import Fpt.References.MilneConstant.TateThetaPullbackAut
import Fpt.References.MilneConstant.TateThetaIso

/-! Cartesian interchange for the module automorphisms in a theta lift. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Pseudofunctor AlgebraicGeometry
open Scheme.Modules

universe u
noncomputable section
set_option maxHeartbeats 1500000

variable {W X Y Z : Scheme.{u}}

/-- In the convention for theta lifts, the inverse maps are the maps
above the stated translations. -/
theorem moduleIsoAut_inverse_intertwines {M N : X.Modules} (e : M ≅ N)
    (a : Aut (moduleOverScheme M)) :
    a.asIso.inv ≫ (moduleAt X).map e.hom =
      (moduleAt X).map e.hom ≫ (moduleIsoAut e a).asIso.inv := by
  let d := (moduleAt X).mapIso e
  change a.asIso.inv ≫ d.hom = d.hom ≫ (d.inv ≫ a.asIso.inv) ≫ d.hom
  rw [Category.assoc, d.hom_inv_id_assoc]

theorem moduleIsoAut_eq_of_inverse_intertwines {M N : X.Modules} (e : M ≅ N)
    (a : Aut (moduleOverScheme M)) (b : Aut (moduleOverScheme N))
    (commutes : a.asIso.inv ≫ (moduleAt X).map e.hom =
      (moduleAt X).map e.hom ≫ b.asIso.inv) :
    moduleIsoAut e a = b := by
  let d := (moduleAt X).mapIso e
  have iso : (moduleIsoAut e a).asIso.symm = b.asIso.symm := by
    apply Iso.ext
    change (d.inv ≫ a.asIso.inv) ≫ d.hom = b.asIso.inv
    exact (Category.assoc _ _ _).trans
      ((congrArg (d.inv ≫ ·) commutes).trans (d.inv_hom_id_assoc _))
  exact Aut.ext (congrArg Iso.symm iso)

/-- Composing vertical linearizations composes their action on automorphisms. -/
theorem moduleIsoAut_trans {L M N : X.Modules} (e : L ≅ M) (d : M ≅ N)
    (a : Aut (moduleOverScheme L)) :
    moduleIsoAut (e ≪≫ d) a = moduleIsoAut d (moduleIsoAut e a) := by
  apply moduleIsoAut_eq_of_inverse_intertwines
  let e' := (moduleAt X).map e.hom
  let d' := (moduleAt X).map d.hom
  change a.asIso.inv ≫ (moduleAt X).map (e.hom ≫ d.hom) =
    (moduleAt X).map (e.hom ≫ d.hom) ≫ (moduleIsoAut d (moduleIsoAut e a)).asIso.inv
  rw [(moduleAt X).map_comp]
  calc
    a.asIso.inv ≫ e' ≫ d' = (e' ≫ (moduleIsoAut e a).asIso.inv) ≫ d' :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ d') (moduleIsoAut_inverse_intertwines e a))
    _ = e' ≫ d' ≫ (moduleIsoAut d (moduleIsoAut e a)).asIso.inv :=
      (Category.assoc _ _ _).trans
        (congrArg (e' ≫ ·) (moduleIsoAut_inverse_intertwines d (moduleIsoAut e a)))
    _ = (e' ≫ d') ≫ (moduleIsoAut d (moduleIsoAut e a)).asIso.inv :=
      (Category.assoc _ _ _).symm

/-- Cartesian pullback of a module automorphism around a commuting diamond
is independent of the path, up to the canonical comparison. -/
theorem modulePullbackAut_diamond
    (p : W ⟶ X) (q : X ⟶ Z) (r : W ⟶ Y) (s : Y ⟶ Z) (w : p ≫ q = r ≫ s)
    (L : Z.Modules) (v : Aut (moduleOverScheme L)) (a : Aut W) (b : Aut X) (c : Aut Y)
    (hq : q ≫ v.asIso.inv.base = b.asIso.inv ≫ q)
    (hs : s ≫ v.asIso.inv.base = c.asIso.inv ≫ s)
    (hp : p ≫ b.asIso.inv = a.asIso.inv ≫ p)
    (hr : r ≫ c.asIso.inv = a.asIso.inv ≫ r) :
    let bq : equivariantModuleAut q L := ⟨(b, v), hq⟩
    let cs : equivariantModuleAut s L := ⟨(c, v), hs⟩
    let ap : equivariantModuleAut p ((Scheme.Modules.pullback q).obj L) :=
      ⟨(a, modulePullbackAut q L bq),
        (congrArg (p ≫ ·) (modulePullbackAut_inv_base q L bq)).trans hp⟩
    let ar : equivariantModuleAut r ((Scheme.Modules.pullback s).obj L) :=
      ⟨(a, modulePullbackAut s L cs),
        (congrArg (r ≫ ·) (modulePullbackAut_inv_base s L cs)).trans hr⟩
    moduleIsoAut ((pullbackDiamondComparison p q r s w).app L) (modulePullbackAut p _ ap) =
      modulePullbackAut r _ ar := by
  intro bq cs ap ar
  apply moduleIsoAut_eq_of_inverse_intertwines
  exact modulePullbackMap_diamond p q r s w L v.asIso.inv a.asIso.inv b.asIso.inv c.asIso.inv
    hq hs hp hr

/-- Vertical linearization of a compatible pair commutes with pulling back
the module automorphism. -/
theorem modulePullbackAut_linearization (f : X ⟶ Y) {M N : Y.Modules} (e : M ≅ N)
    (a : equivariantModuleAut f M) :
    let a' : equivariantModuleAut f N := ⟨(a.val.1, moduleIsoAut e a.val.2),
      (congrArg (f ≫ ·) (moduleIsoAut_inv_base e a.val.2)).trans a.property⟩
    moduleIsoAut ((Scheme.Modules.pullback f).mapIso e) (modulePullbackAut f M a) =
      modulePullbackAut f N a' := by
  intro a'
  apply moduleIsoAut_eq_of_inverse_intertwines
  exact (modulePullbackMap_intertwines f e.hom a.val.2.asIso.inv a'.val.2.asIso.inv
    a.val.1.asIso.inv a.property a'.property (moduleIsoAut_inverse_intertwines e a.val.2).symm).symm

/-- The linearization of the inverse pullback induced by the original
linearization and the commutation with inversion. -/
def inversePullbackLinearization (f i : X ⟶ X) (w : f ≫ i = i ≫ f)
    {L : X.Modules} (e : (Scheme.Modules.pullback f).obj L ≅ L) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback i).obj L) ≅
      (Scheme.Modules.pullback i).obj L :=
  (pullbackDiamondComparison f i i f w).app L ≪≫ (Scheme.Modules.pullback i).mapIso e

/-- First pull back along inversion and then transport by a linearized
map commuting with inversion. This is the inverse pullback of the
transported original lift. -/
theorem modulePullbackAut_inverse_linearization
    (f i : X ⟶ X) (w : f ≫ i = i ≫ f) (L : X.Modules)
    (e : (Scheme.Modules.pullback f).obj L ≅ L)
    (v : Aut (moduleOverScheme L)) (a b c : Aut X)
    (hi : i ≫ v.asIso.inv.base = b.asIso.inv ≫ i)
    (hf : f ≫ v.asIso.inv.base = c.asIso.inv ≫ f)
    (hfb : f ≫ b.asIso.inv = a.asIso.inv ≫ f)
    (hic : i ≫ c.asIso.inv = a.asIso.inv ≫ i) :
    let bi : equivariantModuleAut i L := ⟨(b, v), hi⟩
    let cf : equivariantModuleAut f L := ⟨(c, v), hf⟩
    let af : equivariantModuleAut f ((Scheme.Modules.pullback i).obj L) :=
      ⟨(a, modulePullbackAut i L bi),
        (congrArg (f ≫ ·) (modulePullbackAut_inv_base i L bi)).trans hfb⟩
    let ai : equivariantModuleAut i L :=
      ⟨(a, moduleIsoAut e (modulePullbackAut f L cf)),
        (congrArg (i ≫ ·) ((moduleIsoAut_inv_base e _).trans
          (modulePullbackAut_inv_base f L cf))).trans hic⟩
    moduleIsoAut (inversePullbackLinearization f i w e) (modulePullbackAut f _ af) =
      modulePullbackAut i L ai := by
  intro bi cf af ai
  let pre : equivariantModuleAut i ((Scheme.Modules.pullback f).obj L) :=
    ⟨(a, modulePullbackAut f L cf),
      (congrArg (i ≫ ·) (modulePullbackAut_inv_base f L cf)).trans hic⟩
  have diamond : moduleIsoAut ((pullbackDiamondComparison f i i f w).app L)
      (modulePullbackAut f _ af) = modulePullbackAut i _ pre :=
    modulePullbackAut_diamond f i i f w L v a b c hi hf hfb hic
  have vertical : moduleIsoAut ((Scheme.Modules.pullback i).mapIso e)
      (modulePullbackAut i _ pre) = modulePullbackAut i L ai :=
    modulePullbackAut_linearization i e pre
  exact (moduleIsoAut_trans _ _ _).trans
    ((congrArg (moduleIsoAut ((Scheme.Modules.pullback i).mapIso e)) diamond).trans vertical)

end
end Fpt.MilneConstant
