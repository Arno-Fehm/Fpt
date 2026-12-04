import Fpt.References.MilneConstant.TatePolarizedQuotientDegree
import Fpt.References.MilneConstant.TateDescendedDegree
import Fpt.References.MilneConstant.ThetaTranslationGluing
import Fpt.References.MilneConstant.ThetaCechDescent

/-! Effective descent and the degree of the polarization on a ground-field quotient. -/

namespace Fpt.MilneConstant.TateGraph

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MonObj
open CategoryTheory.Pseudofunctor.DescentData'
open TatePolarizedLattice Scheme.Modules
open scoped TensorProduct

universe u

noncomputable section

variable {k : Type u} [Field k]
variable {A H B : Over (Spec (.of k))} [GrpObj A] [GrpObj H]
variable {q : A ⟶ B} (i : H ⟶ A)
variable (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left)

/-- The kernel action, viewed as the actual double overlap of the quotient. -/
abbrev kernelTranslationOverlap : ChosenPullback q.left q.left where
  pullback := (H ⊗ A).left
  p₁ := (snd H A).left
  p₂ := (translateBy i).left
  condition := ker.w
  isLimit := ker.isLimit

set_option quotPrecheck false
local notation "𝒞" => Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁

local notation "comparison[" f "," s "," L "," e "]" =>
  pullHom' (F := 𝒞) (f := fun _ : Unit => f)
    (sq := fun _ _ => s) (obj := fun _ => L) (obj' := fun _ => L) (fun _ _ => e)

/-- The unit and composition equations for the isomorphism on a chosen overlap. -/
structure OverlapLinearization {X Y : Scheme.{u}} (f : X ⟶ Y)
    (s : ChosenPullback f f) (t : ChosenPullback₃ s s s) (L : X.Modules) where
  iso : (Scheme.Modules.pullback s.p₁).obj L ≅ (Scheme.Modules.pullback s.p₂).obj L
  identity : comparison[f, s, L, iso.hom] f
    (i₁ := ()) (i₂ := ()) (𝟙 X) (𝟙 X) = 𝟙 _
  compose : comparison[f, s, L, iso.hom] t.p (i₁ := ()) (i₂ := ()) t.p₁ t.p₂ ≫
    comparison[f, s, L, iso.hom] t.p (i₁ := ()) (i₂ := ()) t.p₂ t.p₃ =
    comparison[f, s, L, iso.hom] t.p (i₁ := ()) (i₂ := ()) t.p₁ t.p₃

private theorem OverlapLinearization.descends {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffineHom f] [Flat f] [Surjective f]
    (s : ChosenPullback f f) (t : ChosenPullback₃ s s s) (L : X.Modules)
    [L.IsInvertible] (lin : OverlapLinearization f s t L) :
    ∃ M : Y.Modules, M.IsInvertible ∧ Nonempty ((Scheme.Modules.pullback f).obj M ≅ L) :=
  exists_lineBundle_of_cech f s t L lin.iso.hom lin.identity lin.compose

/-- An arithmetic linearization is an isomorphism between the two restrictions
on the action scheme over the ground field. Its unit and composition laws are
on the quotient's actual overlaps. -/
abbrev GroundKernelLinearization (L : A.left.Modules) :=
  OverlapLinearization q.left (kernelTranslationOverlap i ker)
    (schemeTripleOverlap (kernelTranslationOverlap i ker)) L

/-- The arithmetic kernel linearization descends the line bundle over the
ground field by effective faithfully flat descent. -/
theorem exists_ground_lineBundle_of_kernelLinearization
    [IsAffineHom q.left] [Flat q.left] [Surjective q.left]
    (L : A.left.Modules) [L.IsInvertible] (lin : GroundKernelLinearization i ker L) :
    ∃ M : B.left.Modules, M.IsInvertible ∧ Nonempty (overPullback q M ≅ L) := by
  change ∃ M : B.left.Modules, M.IsInvertible ∧
    Nonempty ((Scheme.Modules.pullback q.left).obj M ≅ L)
  exact OverlapLinearization.descends q.left (kernelTranslationOverlap i ker)
    (schemeTripleOverlap (kernelTranslationOverlap i ker)) L lin

/-- Existence of a linearization for the kernel action of the specified map. -/
def HasGroundKernelLinearization (q : A ⟶ B) (L : A.left.Modules) : Prop :=
  ∃ (H : Over (Spec (.of k))) (_ : GrpObj H) (i : H ⟶ A)
    (ker : IsPullback (snd H A).left (translateBy i).left q.left q.left),
      Nonempty (GroundKernelLinearization i ker L)

section Polarization

variable [GrpObj B] [IsAbelianVariety A] [IsAbelianVariety B]

/-- The descended line bundle and its symmetric ample replacement both live
over the ground field. The symmetric replacement has the fixed top degree. -/
theorem exists_ground_polarization_of_kernelLinearization
    (q : A ⟶ B) (v : B ⟶ A) [IsIsogeny q] [IsIsogeny v]
    (r : ℕ) (hr : 0 < r) (hvq : v ≫ q = (𝟙 B)^r)
    (L : A.left.Modules) (amp : IsAmple A.hom L)
    (deg : isogenyDegree q = r ^ IsAbelianVariety.dim A)
    (lin : HasGroundKernelLinearization q (L.tensorPow r)) :
    ∃ M : B.left.Modules, M.IsInvertible ∧
      Nonempty (overPullback q M ≅ L.tensorPow r) ∧
      IsAmple B.hom M.symmetrisation ∧
      Nonempty (overPullback ι[B] M.symmetrisation ≅ M.symmetrisation) ∧
      Nonempty (overPullback q M.symmetrisation ≅ L.symmetrisation.tensorPow r) ∧
      B.hom.degree M.symmetrisation = A.hom.degree L.symmetrisation := by
  have : IsFinite q.left := IsIsogeny.isFinite q
  have : Flat q.left := IsIsogeny.flat q
  have : Surjective q.left := inferInstance
  have : L.IsInvertible := amp.isInvertible
  obtain ⟨H, hg, i, ker, ⟨ell⟩⟩ := lin
  let : GrpObj H := hg
  obtain ⟨M, hM, ⟨e⟩⟩ := exists_ground_lineBundle_of_kernelLinearization i ker _ ell
  obtain ⟨ampM, degM⟩ := polarization_degree_eq_of_descended_power q v r hr hvq L amp M r hr e deg
  exact ⟨M, hM, ⟨e⟩, ampM, IsAbelianVariety.nonempty_iso_overPullback_inv_symmetrisation B M,
    ⟨pullbackSymmetrisationPower q L M r e⟩, degM⟩

variable {K : Type u} [CharP k 3] [Field K] [Algebra k K] [IsAlgClosed K] [IsSepClosure k K]

local notation "R" => ℤ_[2]
local notation "Q" => ℚ_[2]
local notation "V" => Q ⊗[R] T (Gp (K := K) A)

omit [CharP k 3] [IsAlgClosed K] [IsSepClosure k K] in
/-- The presented kernel of an arithmetic quotient has exactly the specified
geometric points. -/
theorem geometric_kernel_eq_of_presentsLevelImage (q : A ⟶ B) [IsMonHom q]
    (W : Submodule Q V) (n : ℕ) (h : PresentsLevelImage A q W n) :
    (onGeometricPoints (K := K) q).ker = levelImage W n := by
  obtain ⟨H, hg, i, _, hi, _, _, ker, points⟩ := h
  let : GrpObj H := hg
  have : IsMonHom i := hi
  ext x
  rw [AddMonoidHom.mem_ker, ← Additive.toMul.injective.eq_iff]
  change x.toMul ≫ q = 1 ↔ _
  rw [← MonObj.one_comp (X := GPoint (k := k) (K := K)) q, eq_comm,
    same_quotient_point_iff i q ker, points x]
  simp only [_root_.one_mul]

/-- The quotient for a half-dimensional Tate subspace carries a symmetric ample
ground-field bundle of fixed degree once its arithmetic kernel action has been
linearized on the actual tensor power. -/
theorem exists_ground_polarization_of_presentsLevelImage
    (q : A ⟶ B) (v : B ⟶ A) [IsIsogeny q] [IsIsogeny v]
    (W : Submodule Q V) (n : ℕ) (h : PresentsLevelImage A q W n)
    (rankW : Module.finrank Q W = IsAbelianVariety.dim A)
    (hqv : q ≫ v = (𝟙 A)^(2^n)) (hvq : v ≫ q = (𝟙 B)^(2^n))
    (L : A.left.Modules) (amp : IsAmple A.hom L)
    (lin : HasGroundKernelLinearization q (L.tensorPow (2^n))) :
    ∃ M : B.left.Modules, M.IsInvertible ∧
      Nonempty (overPullback q M ≅ L.tensorPow (2^n)) ∧
      IsAmple B.hom M.symmetrisation ∧
      Nonempty (overPullback ι[B] M.symmetrisation ≅ M.symmetrisation) ∧
      Nonempty (overPullback q M.symmetrisation ≅ L.symmetrisation.tensorPow (2^n)) ∧
      B.hom.degree M.symmetrisation = A.hom.degree L.symmetrisation := by
  obtain ⟨e⟩ := geometric_tate_basis (K := K) A
  have : Module.Free R (T (Gp (K := K) A)) := Module.Free.of_equiv e.symm
  have : Module.Finite R (T (Gp (K := K) A)) := Module.Finite.equiv e.symm
  have hker := geometric_kernel_eq_of_presentsLevelImage q W n h
  have deg : isogenyDegree q = (2^n) ^ IsAbelianVariety.dim A := by
    rw [levelImage_isogeny_degree A W n q v hqv hker, card_levelImage, rankW, pow_mul]
  exact exists_ground_polarization_of_kernelLinearization q v (2^n) (by positivity)
    hvq L amp deg lin

/-- In the maximal-isotropic construction, the rank used in the degree
calculation follows from nondegeneracy and the rank of the geometric Tate module. -/
theorem exists_ground_polarization_of_maximal_isotropic
    (q : A ⟶ B) (v : B ⟶ A) [IsIsogeny q] [IsIsogeny v]
    (form : LinearMap.BilinForm Q V) (alt : form.IsAlt) (perfect : form.Nondegenerate)
    (W : Submodule Q V) (isotropic : ∀ x ∈ W, ∀ y ∈ W, form x y = 0)
    (maximal : ∀ W' : Submodule Q V, W ≤ W' →
      (∀ x ∈ W', ∀ y ∈ W', form x y = 0) → W' ≤ W)
    (n : ℕ) (h : PresentsLevelImage A q W n)
    (hqv : q ≫ v = (𝟙 A)^(2^n)) (hvq : v ≫ q = (𝟙 B)^(2^n))
    (L : A.left.Modules) (amp : IsAmple A.hom L)
    (lin : HasGroundKernelLinearization q (L.tensorPow (2^n))) :
    ∃ M : B.left.Modules, M.IsInvertible ∧
      Nonempty (overPullback q M ≅ L.tensorPow (2^n)) ∧
      IsAmple B.hom M.symmetrisation ∧
      Nonempty (overPullback ι[B] M.symmetrisation ≅ M.symmetrisation) ∧
      Nonempty (overPullback q M.symmetrisation ≅ L.symmetrisation.tensorPow (2^n)) ∧
      B.hom.degree M.symmetrisation = A.hom.degree L.symmetrisation := by
  obtain ⟨e⟩ := geometric_tate_basis (K := K) A
  have : Module.Free R (T (Gp (K := K) A)) := Module.Free.of_equiv e.symm
  have : Module.Finite R (T (Gp (K := K) A)) := Module.Finite.equiv e.symm
  have rankT : Module.finrank R (T (Gp (K := K) A)) = 2 * IsAbelianVariety.dim A := by
    simpa using e.finrank_eq
  have rankV : Module.finrank Q V = 2 * IsAbelianVariety.dim A :=
    Module.finrank_baseChange.trans rankT
  have rankW := finrank_of_maximal_isotropic form alt perfect W isotropic maximal
    (IsAbelianVariety.dim A) rankV
  exact exists_ground_polarization_of_presentsLevelImage q v W n h rankW hqv hvq L amp lin

end Polarization

end
end Fpt.MilneConstant.TateGraph
