import Fpt.References.MilneConstant.TateThetaTensor
import Fpt.References.MilneConstant.TateThetaPullback

/-! Tensor compatibility for the pullback comparison around a commuting square. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pseudofunctor AlgebraicGeometry
open MonoidalCategory Scheme.Modules

universe u
noncomputable section
set_option maxHeartbeats 1000000

variable {X Y : Scheme.{u}}

/-- Compare the two iterated pullbacks around an equivariant square. -/
def pullbackSquareComparison (f : X ⟶ Y) (g : X ⟶ X) (h : Y ⟶ Y)
    (commutes : f ≫ h = g ≫ f) :
    Scheme.Modules.pullback h ⋙ Scheme.Modules.pullback f ≅
      Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback g :=
  pullbackComp f h ≪≫ pullbackCongr commutes ≪≫ (pullbackComp g f).symm

private theorem pullbackCongr_tensor {f g : X ⟶ Y} (e : f = g) (M N : Y.Modules) :
    (Functor.Monoidal.μIso (Scheme.Modules.pullback f) M N).hom ≫
      (pullbackCongr e).hom.app (M ⊗ N) =
    ((pullbackCongr e).hom.app M ⊗ₘ (pullbackCongr e).hom.app N) ≫
      (Functor.Monoidal.μIso (Scheme.Modules.pullback g) M N).hom := by
  subst g
  simp [pullbackCongr]

set_option backward.isDefEq.respectTransparency false in
/-- The two iterated pullbacks carry compatible tensorators under the
canonical comparison of a commuting square. -/
theorem pullbackSquareComparison_tensor (f : X ⟶ Y) (g : X ⟶ X) (h : Y ⟶ Y)
    (commutes : f ≫ h = g ≫ f) (M N : Y.Modules) :
    let F := Scheme.Modules.pullback f
    let G := Scheme.Modules.pullback g
    let H := Scheme.Modules.pullback h
    let e := pullbackSquareComparison f g h commutes
    (Functor.Monoidal.μIso F (H.obj M) (H.obj N)).hom ≫
      F.map (Functor.Monoidal.μIso H M N).hom ≫ e.hom.app (M ⊗ N) =
    (e.hom.app M ⊗ₘ e.hom.app N) ≫
      (Functor.Monoidal.μIso G (F.obj M) (F.obj N)).hom ≫
      G.map (Functor.Monoidal.μIso F M N).hom := by
  dsimp only
  apply (cancel_mono ((pullbackComp g f).hom.app (M ⊗ N))).mp
  simp only [pullbackSquareComparison, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_app, Category.comp_id, pullbackComp_tensor_assoc,
    reassoc_of% pullbackCongr_tensor, tensorHom_comp_tensorHom_assoc]
  rw [pullbackComp_tensor g f M N, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Transporting a tensor of module maps around a commuting square agrees
with tensoring the transported maps, via the pullback tensorator. -/
theorem pullbackSquareComparison_moduleTensorFiber
    (f : X ⟶ Y) (g : X ⟶ X) (h : Y ⟶ Y) (commutes : f ≫ h = g ≫ f)
    {M N : Y.Modules} (a : M ⟶ (Scheme.Modules.pullback h).obj M)
    (b : N ⟶ (Scheme.Modules.pullback h).obj N) :
    let F := Scheme.Modules.pullback f
    let G := Scheme.Modules.pullback g
    let e := pullbackSquareComparison f g h commutes
    let μ := (Functor.Monoidal.μIso F M N).hom
    μ ≫ F.map (moduleTensorFiber h a b) ≫ e.hom.app (M ⊗ N) =
      moduleTensorFiber g (F.map a ≫ e.hom.app M) (F.map b ≫ e.hom.app N) ≫ G.map μ := by
  dsimp only [moduleTensorFiber]
  simp only [Functor.map_comp, Category.assoc, Functor.Monoidal.μIso_hom]
  rw [← Functor.LaxMonoidal.μ_natural_assoc]
  have ht := pullbackSquareComparison_tensor f g h commutes M N
  dsimp only [Functor.Monoidal.μIso_hom] at ht
  rw [ht, tensorHom_comp_tensorHom_assoc]

private theorem pullbackCongr_hom_eqToHom {f g : X ⟶ Y} (e : f = g) (M : Y.Modules) :
    (pullbackCongr e).hom.app M =
      eqToHom (congrArg (fun q : X ⟶ Y => (Scheme.Modules.pullback q).obj M) e) := by
  subst g
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The fibre of the actual Cartesian pullback of a module morphism
over a square is pullback of the fibre followed by the square comparison. -/
theorem modulePullbackMap_eq_squareComparison (f : X ⟶ Y) (g : X ⟶ X) (h : Y ⟶ Y)
    (commutes : f ≫ h = g ≫ f) (M : Y.Modules) (a : M ⟶ (Scheme.Modules.pullback h).obj M) :
    modulePullbackMap f M (moduleMorOver h a) g commutes =
      moduleMorOver g ((Scheme.Modules.pullback f).map a ≫
        (pullbackSquareComparison f g h commutes).hom.app M) := by
  symm
  apply modulePullbackMap_uniq
  · rfl
  · apply CoGrothendieck.Hom.ext _ _ commutes.symm
    change ((Scheme.Modules.pullback f).map a ≫
        (pullbackSquareComparison f g h commutes).hom.app M) ≫
      (Scheme.Modules.pullback g).map (𝟙 _) ≫ (pullbackComp g f).hom.app M =
      (𝟙 _ ≫ (Scheme.Modules.pullback f).map a ≫ (pullbackComp f h).hom.app M) ≫
        eqToHom (congrArg (fun q : X ⟶ Y => (Scheme.Modules.pullback q).obj M) commutes)
    rw [← pullbackCongr_hom_eqToHom commutes M]
    simp only [pullbackSquareComparison, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
      Category.assoc, Category.id_comp]
    rw [(Scheme.Modules.pullback g).map_id ((Scheme.Modules.pullback f).obj M)]
    let c := (pullbackComp g f).app M
    let w := (Scheme.Modules.pullback f).map a ≫ (pullbackComp f h).hom.app M ≫
      (pullbackCongr commutes).hom.app M
    have unit : c.inv ≫ 𝟙 _ ≫ c.hom = 𝟙 _ :=
      (congrArg (c.inv ≫ ·) (Category.id_comp c.hom)).trans c.inv_hom_id
    change (Scheme.Modules.pullback f).map a ≫ (pullbackComp f h).hom.app M ≫
      (pullbackCongr commutes).hom.app M ≫ c.inv ≫ 𝟙 _ ≫ c.hom =
      (Scheme.Modules.pullback f).map a ≫ (pullbackComp f h).hom.app M ≫
        (pullbackCongr commutes).hom.app M
    simpa only [w, Category.assoc, Category.comp_id] using congrArg (w ≫ ·) unit

private theorem moduleAt_intertwines_moduleMorOver_iff (g : X ⟶ X) {M N : X.Modules}
    (u : M ⟶ N) (a : M ⟶ (Scheme.Modules.pullback g).obj M)
    (b : N ⟶ (Scheme.Modules.pullback g).obj N) :
    (moduleAt X).map u ≫ moduleMorOver g b = moduleMorOver g a ≫ (moduleAt X).map u ↔
      u ≫ b = a ≫ (Scheme.Modules.pullback g).map u := by
  have hl : (moduleAt X).map u ≫ moduleMorOver g b =
      (⟨g, u ≫ b⟩ : moduleOverScheme M ⟶ moduleOverScheme N) := by
    apply CoGrothendieck.Hom.ext _ _ (Category.id_comp g)
    have h := CoGrothendieck.Hom.congr (Category.id_comp (moduleMorOver g b))
    have hp := congrArg (fun q : X ⟶ X => (Scheme.Modules.pullback q).obj N)
      (Category.id_comp g).symm
    change (u ≫ (Scheme.Modules.pullbackId X).inv.app N) ≫
        (Scheme.Modules.pullback (𝟙 X)).map b ≫ (pullbackComp (𝟙 X) g).hom.app N =
      (u ≫ b) ≫ eqToHom hp
    change (Scheme.Modules.pullbackId X).inv.app N ≫
        (Scheme.Modules.pullback (𝟙 X)).map b ≫ (pullbackComp (𝟙 X) g).hom.app N =
      b ≫ eqToHom hp at h
    simpa only [Category.assoc] using congrArg (u ≫ ·) h
  have hr : moduleMorOver g a ≫ (moduleAt X).map u =
      (⟨g, a ≫ (Scheme.Modules.pullback g).map u⟩ :
        moduleOverScheme M ⟶ moduleOverScheme N) := by
    apply CoGrothendieck.Hom.ext _ _ (Category.comp_id g)
    have hp := congrArg (fun q : X ⟶ X => (Scheme.Modules.pullback q).obj N)
      (Category.comp_id g).symm
    have unit : (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId X).inv.app N) ≫
        (pullbackComp g (𝟙 X)).hom.app N = eqToHom hp := by
      have hid := CoGrothendieck.Hom.congr
        (Category.comp_id (⟨g, 𝟙 _⟩ :
          moduleOverScheme ((Scheme.Modules.pullback g).obj N) ⟶ moduleOverScheme N))
      change 𝟙 _ ≫ (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackId X).inv.app N) ≫
          (pullbackComp g (𝟙 X)).hom.app N = 𝟙 _ ≫ eqToHom hp at hid
      simpa only [Category.id_comp] using hid
    change a ≫ (Scheme.Modules.pullback g).map (u ≫ (Scheme.Modules.pullbackId X).inv.app N) ≫
        (pullbackComp g (𝟙 X)).hom.app N =
      (a ≫ (Scheme.Modules.pullback g).map u) ≫ eqToHom hp
    rw [(Scheme.Modules.pullback g).map_comp u ((Scheme.Modules.pullbackId X).inv.app N)]
    simp only [Category.assoc, unit]
  constructor
  · intro h
    have h' := CoGrothendieck.Hom.congr (hl.symm.trans (h.trans hr))
    change u ≫ b = (a ≫ (Scheme.Modules.pullback g).map u) ≫ eqToHom rfl at h'
    exact h'.trans (Category.comp_id _)
  · intro commutes
    exact hl.trans ((congrArg (fun t : M ⟶ (Scheme.Modules.pullback g).obj N =>
      (⟨g, t⟩ : moduleOverScheme M ⟶ moduleOverScheme N)) commutes).trans hr.symm)

/-- The pullback tensorator intertwines the actual Cartesian pullback of a
tensor of lifts with the tensor of their transported fibres. -/
theorem modulePullbackMap_moduleTensorFiber (f : X ⟶ Y) (g : X ⟶ X) (h : Y ⟶ Y)
    (commutes : f ≫ h = g ≫ f) {M N : Y.Modules}
    (a : M ⟶ (Scheme.Modules.pullback h).obj M) (b : N ⟶ (Scheme.Modules.pullback h).obj N) :
    let F := Scheme.Modules.pullback f
    let e := pullbackSquareComparison f g h commutes
    let μ := (Functor.Monoidal.μIso F M N).hom
    (moduleAt X).map μ ≫ modulePullbackMap f (M ⊗ N)
      (moduleMorOver h (moduleTensorFiber h a b)) g commutes =
      moduleMorOver g (moduleTensorFiber g (F.map a ≫ e.hom.app M) (F.map b ≫ e.hom.app N)) ≫
        (moduleAt X).map μ := by
  dsimp only
  rw [modulePullbackMap_eq_squareComparison f g h commutes]
  exact (moduleAt_intertwines_moduleMorOver_iff g _ _ _).mpr
    (pullbackSquareComparison_moduleTensorFiber f g h commutes a b)

private theorem moduleTensorMor_moduleMorOver (g : X ⟶ X) {M N : X.Modules}
    (a : M ⟶ (Scheme.Modules.pullback g).obj M) (b : N ⟶ (Scheme.Modules.pullback g).obj N) :
    moduleTensorMor (moduleMorOver g a) (moduleMorOver g b) rfl =
      moduleMorOver g (moduleTensorFiber g a b) := by
  change moduleMorOver g (moduleTensorFiber g a (b ≫ eqToHom rfl)) = _
  exact congrArg (fun c => moduleMorOver g (moduleTensorFiber g a c)) (Category.comp_id b)

set_option backward.isDefEq.respectTransparency false in
/-- Intertwining two module maps over the same base intertwines their tensor. -/
theorem moduleTensorMor_intertwines {M N M' N' : X.Modules}
    (u : M ⟶ M') (v : N ⟶ N')
    (a : moduleOverScheme M ⟶ moduleOverScheme M)
    (b : moduleOverScheme N ⟶ moduleOverScheme N)
    (a' : moduleOverScheme M' ⟶ moduleOverScheme M')
    (b' : moduleOverScheme N' ⟶ moduleOverScheme N')
    (hab : a.base = b.base) (hab' : a'.base = b'.base) (hbase : a.base = a'.base)
    (hu : a ≫ (moduleAt X).map u = (moduleAt X).map u ≫ a')
    (hv : b ≫ (moduleAt X).map v = (moduleAt X).map v ≫ b') :
    moduleTensorMor a b hab ≫ (moduleAt X).map (u ⊗ₘ v) =
      (moduleAt X).map (u ⊗ₘ v) ≫ moduleTensorMor a' b' hab' := by
  obtain ⟨g, a⟩ := a
  obtain ⟨g₁, b⟩ := b
  obtain ⟨g₂, a'⟩ := a'
  obtain ⟨g₃, b'⟩ := b'
  change g = g₁ at hab
  change g₂ = g₃ at hab'
  change g = g₂ at hbase
  subst g₁ g₃ g₂
  change X ⟶ X at g
  change M ⟶ (Scheme.Modules.pullback g).obj M at a
  change N ⟶ (Scheme.Modules.pullback g).obj N at b
  change M' ⟶ (Scheme.Modules.pullback g).obj M' at a'
  change N' ⟶ (Scheme.Modules.pullback g).obj N' at b'
  have hu' := (moduleAt_intertwines_moduleMorOver_iff g u a a').mp hu.symm
  have hv' := (moduleAt_intertwines_moduleMorOver_iff g v b b').mp hv.symm
  symm
  change (moduleAt X).map (u ⊗ₘ v) ≫
      moduleTensorMor (moduleMorOver g a') (moduleMorOver g b') rfl =
    moduleTensorMor (moduleMorOver g a) (moduleMorOver g b) rfl ≫ (moduleAt X).map (u ⊗ₘ v)
  rw [moduleTensorMor_moduleMorOver g a b, moduleTensorMor_moduleMorOver g a' b']
  apply (moduleAt_intertwines_moduleMorOver_iff g _ _ _).mpr
  simp only [moduleTensorFiber, Category.assoc]
  rw [tensorHom_comp_tensorHom_assoc u v a' b', hu', hv',
    ← tensorHom_comp_tensorHom_assoc a b]
  simp only [Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.μ_natural]

/-- The pullback tensorator intertwines the pullback of a tensor of
module maps with the tensor of their Cartesian pullbacks. -/
theorem modulePullbackMap_moduleTensorMor (f : X ⟶ Y) (g : X ⟶ X) {M N : Y.Modules}
    (a : moduleOverScheme M ⟶ moduleOverScheme M) (b : moduleOverScheme N ⟶ moduleOverScheme N)
    (hab : a.base = b.base) (ha : f ≫ a.base = g ≫ f) (hb : f ≫ b.base = g ≫ f) :
    let F := Scheme.Modules.pullback f
    let μ := (Functor.Monoidal.μIso F M N).hom
    let a' := modulePullbackMap f M a g ha
    let b' := modulePullbackMap f N b g hb
    (moduleAt X).map μ ≫ modulePullbackMap f (M ⊗ N) (moduleTensorMor a b hab) g ha =
      moduleTensorMor a' b' ((modulePullbackMap_base f M a g ha).trans
        (modulePullbackMap_base f N b g hb).symm) ≫ (moduleAt X).map μ := by
  obtain ⟨h, a⟩ := a
  obtain ⟨h', b⟩ := b
  change h = h' at hab
  subst h'
  let F := Scheme.Modules.pullback f
  let e := pullbackSquareComparison f g h ha
  let A := F.map a ≫ e.hom.app M
  let B := F.map b ≫ e.hom.app N
  have eqA := modulePullbackMap_eq_squareComparison f g h ha M a
  have eqB := modulePullbackMap_eq_squareComparison f g h ha N b
  have pair (a' : moduleOverScheme (F.obj M) ⟶ moduleOverScheme (F.obj M))
      (b' : moduleOverScheme (F.obj N) ⟶ moduleOverScheme (F.obj N))
      (ha' : a' = moduleMorOver g A) (hb' : b' = moduleMorOver g B)
      (hpair : a'.base = b'.base) :
      moduleTensorMor a' b' hpair = moduleMorOver g (moduleTensorFiber g A B) := by
    subst a' b'
    exact moduleTensorMor_moduleMorOver g A B
  change _ ≫ modulePullbackMap f (M ⊗ N)
      (moduleTensorMor (moduleMorOver h a) (moduleMorOver h b) rfl) g ha =
    moduleTensorMor (modulePullbackMap f M (moduleMorOver h a) g ha)
      (modulePullbackMap f N (moduleMorOver h b) g hb) _ ≫ _
  rw [pair _ _ eqA eqB]
  have compare (m : moduleOverScheme (M ⊗ N) ⟶ moduleOverScheme (M ⊗ N))
      (hm : m = moduleMorOver h (moduleTensorFiber h a b))
      (hc : f ≫ m.base = g ≫ f) :
      modulePullbackMap f (M ⊗ N) m g hc =
        modulePullbackMap f (M ⊗ N) (moduleMorOver h (moduleTensorFiber h a b)) g ha := by
    subst m
    rfl
  have compare' := compare _ (moduleTensorMor_moduleMorOver h a b) ha
  exact (congrArg ((moduleAt X).map (Functor.Monoidal.μIso F M N).hom ≫ ·) compare').trans
    (modulePullbackMap_moduleTensorFiber f g h ha a b)

end
end Fpt.MilneConstant
