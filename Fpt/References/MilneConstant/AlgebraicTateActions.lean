import Fpt.References.MilneConstant.IntegralGraphRecovery

/-! The algebra of ground-field endomorphisms acting on the Tate lattice
of a product and the induced span of morphisms from its first factor to
its second. -/
namespace Fpt.MilneConstant.TateGraph
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj AddCommGroup
universe u
noncomputable section
local notation "R" => ℤ_[2]
variable {k K : Type u} [Field k] [CharP k 3] [Field K] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]
variable {J E : Over (Spec (.of k))} [GrpObj J] [IsAbelianVariety J] [GrpObj E] [IsAbelianVariety E]
local notation "X" => Gp (K:=K) J
local notation "Y" => Gp (K:=K) E
local notation "H" => algebraicProductEndomorphisms (K:=K) (J:=J) (E:=E)

/-- The point endomorphisms of a product induced by morphisms over its
ground field are closed under composition. -/
def geometricProductMonoid : Submonoid (AddMonoid.End (X×Y)) where
  carrier := H
  one_mem' := ⟨𝟙 _,inferInstance,fun x => by
    apply Additive.toMul.injective
    change _ = _ ≫ 𝟙 _
    rw [Category.comp_id];rfl⟩
  mul_mem' := by
    rintro g h ⟨f,hf,af⟩ ⟨z,hz,az⟩
    refine ⟨z ≫ f,inferInstance,fun x => ?_⟩
    change productGeometricPoints (g (h x))=_
    rw [af,az]
    apply Additive.toMul.injective
    exact Category.assoc (productGeometricPoints x).toMul z f

def geometricTateMonoid : Submonoid (Module.End R (T (X×Y))) where
  carrier := tateModule.map (ℓ:=2) '' H
  one_mem' := ⟨AddMonoidHom.id _,(geometricProductMonoid (K:=K) (J:=J) (E:=E)).one_mem,rfl⟩
  mul_mem' := by
    rintro f g ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x.comp y,(geometricProductMonoid (K:=K) (J:=J) (E:=E)).mul_mem hx hy,rfl⟩

def geometricTateAlgebra : Subalgebra R (Module.End R (T (X×Y))) :=
  Algebra.adjoin R (geometricTateMonoid (K:=K) (J:=J) (E:=E) : Set _)

theorem geometricTateAlgebra_span : (geometricTateAlgebra (K:=K) (J:=J) (E:=E)).toSubmodule=
    Submodule.span R (tateModule.map (ℓ:=2) '' H) := by
  rw [geometricTateAlgebra,Algebra.adjoin_eq_span,Submonoid.closure_eq]
  rfl

def geometricMixedSpan : Submodule R (T X →ₗ[R] T Y) :=
  Submodule.span R {w | ∃ (f : J ⟶ E) (_hf : IsMonHom f), w=tateModule.map (onGeometricPoints f)}

theorem tateFirstProjector_algebraic : tateFirstProjector ∈ geometricTateAlgebra (K:=K) (J:=J) (E:=E) := by
  apply Algebra.subset_adjoin
  let g := (AddMonoidHom.inl X Y).comp (AddMonoidHom.fst X Y)
  refine ⟨g,⟨fst J E ≫ lift (𝟙 J) (1 : J ⟶ E),inferInstance,fun x => ?_⟩,rfl⟩
  apply Additive.toMul.injective
  change lift x.1.toMul (1 : _ ⟶ E)=lift x.1.toMul x.2.toMul ≫ fst J E ≫ lift (𝟙 J) (1 : J ⟶ E)
  simp

theorem mixed_entry_of_geometric_action {g : AddMonoid.End (X×Y)} (hg : g∈H) :
    tateMixedEntry (tateModule.map g) ∈ geometricMixedSpan (K:=K) (J:=J) (E:=E) := by
  obtain ⟨f,hf,act⟩ := hg
  let z := lift (𝟙 J) (1 : J ⟶ E) ≫ f ≫ snd J E
  apply Submodule.subset_span
  refine ⟨z,inferInstance,?_⟩
  apply LinearMap.ext
  intro t
  apply Subtype.ext; funext n
  let x := t.1 n
  have h := congrArg (fun y : Gp (K:=K) (J⊗E) => y.toMul ≫ snd J E) (act (x,0))
  apply Additive.toMul.injective
  change (g (x,0)).2.toMul=x.toMul ≫ lift (𝟙 J) (1 : J ⟶ E) ≫ f ≫ snd J E
  change lift _ _ ≫ snd J E=(lift x.toMul (1 : _ ⟶ E) ≫ f) ≫ snd J E at h
  simpa [comp_lift_assoc] using h

theorem mixed_entry_mem {w : Module.End R (T (X×Y))} (hw : w∈geometricTateAlgebra (K:=K) (J:=J) (E:=E)) :
    tateMixedEntry w∈geometricMixedSpan := by
  change w ∈ (geometricTateAlgebra (K:=K) (J:=J) (E:=E)).toSubmodule at hw
  rw [geometricTateAlgebra_span] at hw
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨g,hg,rfl⟩ := hw; exact mixed_entry_of_geometric_action hg
  | zero => exact Submodule.zero_mem _
  | add v w hv hw ihv ihw =>
    have eq : tateMixedEntry (v+w)=tateMixedEntry v+tateMixedEntry w := by ext x; simp [tateMixedEntry]
    rw [eq]; exact Submodule.add_mem _ ihv ihw
  | smul a v hv ih =>
    have eq : tateMixedEntry (a • v)=a • tateMixedEntry v := by ext x; simp [tateMixedEntry]
    rw [eq]; exact Submodule.smul_mem _ _ ih

end
end Fpt.MilneConstant.TateGraph
