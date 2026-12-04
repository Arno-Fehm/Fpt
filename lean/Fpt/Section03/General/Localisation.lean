import Fpt.Section03.General.ContinuousKummer
import Fpt.Section03.General.SelmerExact
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.IsSepClosed

/-! Localisation in continuous H¹. An embedding of fields, and a compatible
embedding of their separable closures, induces a continuous group restriction
and a map on crossed homomorphisms with equivariant coefficients. -/
namespace Fpt.Kummer
noncomputable section

section
variable {A Z B U : Type*} [AddCommGroup A] [AddCommGroup Z] [AddCommGroup B] [AddCommGroup U]
  {d : A →+ Z} {d' : B →+ U}

/-- An isomorphism of point groups induces an isomorphism modulo doubling. -/
def modTwoEquiv (e : A ≃+ B) : modTwo A ≃+ modTwo B :=
  QuotientAddGroup.congr _ _ e (by
    ext y
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨e a,by change 2 • e a = e (2 • a); rw [map_nsmul]⟩
    · rintro ⟨b,rfl⟩
      refine ⟨2 • e.symm b,⟨e.symm b,rfl⟩,?_⟩
      change e (2 • e.symm b)=2 • b
      rw [map_nsmul,e.apply_symm_apply])

/-- The maps on points and cocycles induced by an embedding of fields. -/
structure CochainMap (d : A →+ Z) (d' : B →+ U) where
  points : A →+ B
  cocycles : Z →+ U
  commutes : ∀ a, cocycles (d a) = d' (points a)

namespace CochainMap
variable (f : CochainMap d d')

def hOne : HOne d →+ HOne d' := QuotientAddGroup.map _ _ f.cocycles (by
  rintro x ⟨a,rfl⟩
  exact ⟨f.points a,(f.commutes a).symm⟩)

private def twoMap {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) : torsionTwo G →+ torsionTwo H :=
  (f.comp (torsionTwo G).subtype).codRestrict _ (fun x => by
    change 2 • f x.val=0
    rw [← map_nsmul,show 2 • x.val=0 from x.property,map_zero])

def hOneTwo : HOneTwo d →+ HOneTwo d' := QuotientAddGroup.map _ _ (twoMap f.cocycles) (by
  rintro z ⟨a,rfl⟩
  exact ⟨twoMap f.points a,Subtype.ext (f.commutes a.val).symm⟩)

theorem forget_commutes (x : HOneTwo d) :
    forget d' (f.hOneTwo x) = f.hOne (forget d x) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective _ x
  rfl
end CochainMap
end

/-- Descent with a specified group of rational points identified with
the fixed geometric points, and restrictions given by maps on cocycles. -/
theorem descent_on_rational_points {R A Z I : Type*}
    [AddCommGroup R] [AddCommGroup A] [AddCommGroup Z] (d : A →+ Z)
    {A' Z' : I → Type*} [∀ v, AddCommGroup (A' v)] [∀ v, AddCommGroup (Z' v)]
    (d' : ∀ v, A' v →+ Z' v) (r : ∀ v, CochainMap d (d' v))
    (e : R ≃+ d.ker) (hd : Function.Surjective (nsmulAddMonoidHom (α:=A) 2))
    (hl : ∀ v, Function.Surjective (nsmulAddMonoidHom (α:=A' v) 2)) :
    ∃ δ : modTwo R →+ selmer d d' (fun v => (r v).hOneTwo) hl,
      ∃ obs : selmer d d' (fun v => (r v).hOneTwo) hl →+ ShaTwo d d' (fun v => (r v).hOne),
      Function.Injective δ ∧ δ.range=obs.ker ∧ Function.Surjective obs := by
  let l := selmerDelta d d' (fun v => (r v).hOne) (fun v => (r v).hOneTwo) hd hl (fun v => (r v).forget_commutes)
  let o := obstruction d d' (fun v => (r v).hOne) (fun v => (r v).hOneTwo) hd hl (fun v => (r v).forget_commutes)
  obtain ⟨hi,he,hs⟩ := descent_exact d d' (fun v => (r v).hOne) (fun v => (r v).hOneTwo) hd hl
    (fun v => (r v).forget_commutes)
  refine ⟨l.comp (modTwoEquiv e).toAddMonoidHom,o,hi.comp (modTwoEquiv e).injective,?_,hs⟩
  have er : (modTwoEquiv e).toAddMonoidHom.range=⊤ :=
    AddMonoidHom.range_eq_top.mpr (modTwoEquiv e).surjective
  exact (by rw [AddMonoidHom.range_comp,er,AddSubgroup.map_top] :
    (l.comp (modTwoEquiv e).toAddMonoidHom).range=l.range).trans he

section
variable {G H A B : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [DistribMulAction G A] [DistribMulAction H B] [ContinuousSMul G A] [ContinuousSMul H B]

/-- Pull back along the homomorphism of Galois groups and extend the point coordinates. -/
def localisation (σ : H →ₜ* G) (j : A →+ B) (hj : Continuous j)
    (action : ∀ h a, j (σ h • a) = h • j a) :
    CochainMap (coboundary G A) (coboundary H B) where
  points := j
  cocycles := {
    toFun := fun c => ⟨fun h => j (c.val (σ h)), hj.comp (c.property.1.comp σ.continuous),by
      intro h t
      change j (c.val (σ (h*t))) = j (c.val (σ h)) + h • j (c.val (σ t))
      rw [map_mul,c.property.2,map_add,action]⟩
    map_zero' := Subtype.ext (funext fun _ => j.map_zero)
    map_add' := fun c z => Subtype.ext (funext fun h => j.map_add (c.val (σ h)) (z.val (σ h))) }
  commutes := fun a => Subtype.ext (funext fun h => by
    change j (σ h • a-a) = h • j a-j a
    rw [map_sub,action])
end

open IntermediateField
variable (K L S T : Type*) [Field K] [Field L] [Field S] [Field T]
  [Algebra K L] [Algebra K S] [Algebra K T] [Algebra L T] [Algebra S T]
  [IsScalarTower K S T] [IsScalarTower K L T] [Normal K S] [Algebra.IsAlgebraic L T]

/-- The Krull-continuous restriction Gal(T/L) → Gal(S/K). Here S can be
separably closed and imperfect. The finite-neighbourhood argument is the one
in Mathlib's Field.absoluteGaloisGroup.mapOfAlgebra. -/
def restrictGalois : Gal(T/L) →ₜ* Gal(S/K) :=
  let F : Gal(T/L) →* Gal(S/K) := (AlgEquiv.restrictNormalHom S).comp (AlgEquiv.restrictScalarsHom K)
  { __ := F
    continuous_toFun := by
      classical
      let f := IsScalarTower.toAlgHom K S T
      apply continuous_of_continuousAt_one F
      rw [ContinuousAt,map_one]
      refine ((galGroupBasis L T).nhds_one_hasBasis.tendsto_iff
        (galGroupBasis K S).nhds_one_hasBasis).mpr ?_
      rintro _ ⟨_,⟨E,hE : FiniteDimensional _ _,rfl⟩,rfl⟩
      refine ⟨_,⟨_,⟨adjoin L (E.map f),?_,rfl⟩,rfl⟩,fun σ hσ x => ?_⟩
      · suffices Algebra.EssFiniteType L (adjoin L (E.map f : Set T)) by
          apply Algebra.finite_of_essFiniteType_of_isAlgebraic
        replace hE : Algebra.EssFiniteType K E := inferInstance
        rw [essFiniteType_iff] at hE ⊢
        obtain ⟨s,rfl⟩ := hE
        exact ⟨s.image f,by rw [adjoin_map,adjoin_adjoin_right,Finset.coe_image]⟩
      · exact f.injective <| ((σ.restrictScalarsHom K).restrictNormal_commutes S x).trans <|
          hσ ⟨f x,subset_adjoin _ _ ⟨_,x.2,rfl⟩⟩ }

theorem restrictGalois_apply (σ : Gal(T/L)) (x : S) :
    algebraMap S T (restrictGalois K L S T σ x) = σ (algebraMap S T x) :=
  (σ.restrictScalarsHom K).restrictNormal_commutes S x

end
end Fpt.Kummer
