import Fpt.References.MilneConstant.TateTorsionTranslation
import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.IsFrameOnTensorPowThree
import Nyll.SchemeTheory.Modules.Frames.ProjectivePresentationFromFrames

/-! Projective sections in a fixed tensor power of an effective abelian line bundle. -/

namespace Fpt.MilneConstant

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme Scheme.Modules

universe u

noncomputable section

variable {k : Type u} [Field k]
variable {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]

/-- Compare the two orders of iteration of the tensor product used for tensor powers. -/
def nyllTensorPowIsoTensorPow {X : Scheme.{u}} (L : X.Modules) :
    (n : ℕ) → L.nyllTensorPow n ≅ L.tensorPow n
  | 0 => Iso.refl _
  | n + 1 => (nyllTensorPowIsoTensorPow L n ⊗ᵢ Iso.refl L) ≪≫ β_ (L.tensorPow n) L

private theorem pic_map_module {X Y : Scheme.{u}} (f : X ⟶ Y) (L : Y.Modules)
    [L.IsInvertible] : Pic.map f (Pic.ofIsInvertible L) =
      Pic.ofIsInvertible ((Scheme.Modules.pullback f).obj L) :=
  (Pic.eq_ofIsInvertible_iff _ _).2 ⟨fromSkeletonToSkeletonIso _ ≪≫
    (Scheme.Modules.pullback f).mapIso (Pic.ofIsInvertibleIso L)⟩

/-- The theorem of the square for the actual translated invertible modules. -/
theorem nonempty_iso_translateSection_tensor_square (L : A.left.Modules) [L.IsInvertible]
    (x y : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    Nonempty (overPullback (translateSection x) L ⊗ overPullback (translateSection y) L ≅
      overPullback (translateSection (x * y)) L ⊗ L) := by
  apply Pic.nonempty_iso_of_ofIsInvertible_eq
  simp only [Pic.ofIsInvertible_tensorObj, overPullback, ← pic_map_module]
  exact (translation_pic_square (Pic.ofIsInvertible L) x y).symm

/-- A nonzero section of an invertible module on a geometric abelian variety gives a
projective presentation of its third tensor power. -/
theorem exists_projPresentation_abelian_cube [IsAlgClosed k] {X : Scheme.{u}}
    (t : X ⟶ Spec (.of k)) [GrpObj (Over.mk t)] [IsAbelianVariety (Over.mk t)]
    (L : X.Modules) [L.IsInvertible] (s : 𝟙_ X.Modules ⟶ L) (hs : s ≠ 0) :
    ∃ N : ℕ, Nonempty ((L.nyllTensorPow 3).ProjPresentation t N) := by
  have : IsProper t := inferInstanceAs (IsProper (Over.mk t).hom)
  have : GeometricallyIntegral t := inferInstanceAs (GeometricallyIntegral (Over.mk t).hom)
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton t
  obtain ⟨N, σ, U, hU, hfr⟩ :=
    Scheme.Modules.exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso k t L
      ⟨IsInvertible.exists_isoUnit⟩ (nonempty_iso_translateSection_tensor_square (A := Over.mk t) L)
      s hs
  obtain ⟨P, -, -⟩ := Scheme.Modules.exists_projPresentation_of_iSup_eq_top t
    (L.nyllTensorPow 3) N σ U hU (fun i V hV => hfr i le_top hV)
  exact ⟨N, ⟨P⟩⟩

open _root_.AlgebraicCurves.Geometry.Sheaves.Proofs.Scheme_Modules_exists_isFrameOn_tensorPow_three_of_forall_nonempty_pullback_tensor_iso.L3Sol

set_option maxHeartbeats 800000 in
set_option quotPrecheck false in
/-- Three translates with product one give the product of their ideal sheaves as the
zero scheme of a section of the cube. This identity retains multiplicities. -/
theorem exists_abelian_cube_section_zeroSchemeIdeal {X : Scheme.{u}}
    (t : X ⟶ Spec (.of k)) [GrpObj (Over.mk t)] [IsAbelianVariety (Over.mk t)]
    (L : X.Modules) [L.IsInvertible] (s : 𝟙_ X.Modules ⟶ L)
    (a b : Over.mk (𝟙 (Spec (.of k))) ⟶ Over.mk t) :
    ∃ r : 𝟙_ X.Modules ⟶ L.nyllTensorPow 3,
      zeroSchemeIdeal r =
        ((zeroSchemeIdeal s).comap (T t (a * b)⁻¹)) *
          (((zeroSchemeIdeal s).comap (T t a)) * ((zeroSchemeIdeal s).comap (T t b))) := by
  let c := (a * b)⁻¹
  let L' (x : Pt t) : X.Modules := (Scheme.Modules.pullback (T t x)).obj L
  have invL : L.NyllIsInvertible := ⟨IsInvertible.exists_isoUnit⟩
  have invL' (x : Pt t) : (L' x).NyllIsInvertible := invL.pullback (T t x)
  let s' (x : Pt t) : 𝟙_ X.Modules ⟶ L' x := nyllPullbackSection (T t x) s
  let sab : 𝟙_ X.Modules ⟶ L' a ⊗ L' b := (λ_ (𝟙_ X.Modules)).inv ≫ (s' a ⊗ₘ s' b)
  let r : 𝟙_ X.Modules ⟶ L' c ⊗ (L' a ⊗ L' b) :=
    (λ_ (𝟙_ X.Modules)).inv ≫ (s' c ⊗ₘ sab)
  obtain ⟨eab⟩ := nonempty_iso_translateSection_tensor_square (A := Over.mk t) L a b
  obtain ⟨ec⟩ := nonempty_iso_translateSection_tensor_square (A := Over.mk t) L c (a * b)
  have hT : T t (c * (a * b)) = 𝟙 X := by
    rw [show c * (a * b) = 1 from inv_mul_cancel _]
    simp [T, MonObj.comp_one]
  let e1 : L' (c * (a * b)) ≅ L := (pullbackCongr hT).app L ≪≫ (pullbackId X).app L
  let e : L' c ⊗ (L' a ⊗ L' b) ≅ L.nyllTensorPow 3 :=
    whiskerLeftIso (L' c) eab ≪≫ (α_ (L' c) (L' (a * b)) L).symm ≪≫
      whiskerRightIso ec L ≪≫ whiskerRightIso (whiskerRightIso (e1 ≪≫ (λ_ L).symm) L) L
  refine ⟨r ≫ e.hom, (zeroSchemeIdeal_comp_eq_of_isIso r e.hom).trans ?_⟩
  have hr : zeroSchemeIdeal r = zeroSchemeIdeal (s' c) * zeroSchemeIdeal sab :=
    NyllIsInvertible.zeroSchemeIdeal_tensorHom (invL' c) ((invL' a).tensor (invL' b)) (s' c) sab
  have hab : zeroSchemeIdeal sab = zeroSchemeIdeal (s' a) * zeroSchemeIdeal (s' b) :=
    NyllIsInvertible.zeroSchemeIdeal_tensorHom (invL' a) (invL' b) (s' a) (s' b)
  have comap (w : Pt t) : zeroSchemeIdeal (s' w) = (zeroSchemeIdeal s).comap (T t w) :=
    (invL.comap_zeroSchemeIdeal (T t w) s).symm
  calc
    zeroSchemeIdeal r = zeroSchemeIdeal (s' c) *
        (zeroSchemeIdeal (s' a) * zeroSchemeIdeal (s' b)) :=
      hr.trans (congrArg (fun J => zeroSchemeIdeal (s' c) * J) hab)
    _ = _ := congrArg₂ (· * ·) (comap c) (congrArg₂ (· * ·) (comap a) (comap b))

private theorem exists_balancing_translate [IsAlgClosed k] {X : Scheme.{u}}
    (t : X ⟶ Spec (.of k)) [GrpObj (Over.mk t)] [IsAbelianVariety (Over.mk t)]
    (D : Set X) (hDc : IsClosed D) (hD : D ≠ Set.univ) (v a : Pt t) :
    ∃ b : Pt t, (v * b).left.base (IsLocalRing.closedPoint k) ∉ D ∧
      (v * (a * b)⁻¹).left.base (IsLocalRing.closedPoint k) ∉ D := by
  classical
  have : IsProper t := inferInstanceAs (IsProper (Over.mk t).hom)
  have : GeometricallyIntegral t := inferInstanceAs (GeometricallyIntegral (Over.mk t).hom)
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton t
  have : JacobsonSpace X := jacobsonSpace_of_locallyOfFiniteType t
  let g : X ⟶ X := invT t ≫ T' t v ≫ T t a⁻¹
  have hg : Function.Surjective g.base := by
    change Function.Surjective ((invT t ≫ T' t v ≫ T t a⁻¹).base)
    simp only [Scheme.Hom.comp_base, TopCat.hom_comp, ContinuousMap.coe_comp]
    exact ((surjective_T t a⁻¹).comp (surjective_T' t v)).comp (surjective_invT t)
  have h₁ := (hDc.preimage (T' t v).base.hom.continuous).isOpen_compl
  have h₂ := (hDc.preimage g.base.hom.continuous).isOpen_compl
  have hO : (((T' t v).base ⁻¹' D)ᶜ ∩ (g.base ⁻¹' D)ᶜ).Nonempty := by
    have h := (IrreducibleSpace.isIrreducible_univ X).isPreirreducible _ _ h₁ h₂
      (by simpa using Set.nonempty_compl.2 (preimage_ne_univ (surjective_T' t v) hD))
      (by simpa using Set.nonempty_compl.2 (preimage_ne_univ hg hD))
    simpa using h
  obtain ⟨p, ⟨hp₁, hp₂⟩, hpc⟩ :=
    exists_isClosed_singleton_mem_of_isOpen (h₁.inter h₂) hO
  obtain ⟨b, hb⟩ := exists_over_hom_base_closedPoint_eq_of_isClosed_singleton k t p hpc
  refine ⟨b, ?_, ?_⟩
  · rw [pt_mul', hb]
    exact hp₁
  · rw [mul_inv_rev, ← _root_.mul_assoc, pt_mul, pt_mul', pt_inv, hb]
    change g.base p ∉ D
    exact hp₂

/-- A translate of a divisor that separates two rational points can be completed to a
product of three translates giving a section of the fixed third power. -/
theorem exists_abelian_cube_section_separating_translate [IsAlgClosed k] {X : Scheme.{u}}
    (t : X ⟶ Spec (.of k)) [GrpObj (Over.mk t)] [IsAbelianVariety (Over.mk t)]
    (L : X.Modules) [L.IsInvertible] (s : 𝟙_ X.Modules ⟶ L)
    (u v a : Pt t)
    (hu : (u * a).left.base (IsLocalRing.closedPoint k) ∈ (zeroSchemeIdeal s).support)
    (hv : (v * a).left.base (IsLocalRing.closedPoint k) ∉ (zeroSchemeIdeal s).support) :
    ∃ r : 𝟙_ X.Modules ⟶ L.nyllTensorPow 3,
      u.left.base (IsLocalRing.closedPoint k) ∈ (zeroSchemeIdeal r).support ∧
      v.left.base (IsLocalRing.closedPoint k) ∉ (zeroSchemeIdeal r).support := by
  let D : Set X := (zeroSchemeIdeal s).support
  have hD : D ≠ Set.univ := fun h => hv (by change _ ∈ D; rw [h]; trivial)
  obtain ⟨b, hb₁, hb₂⟩ := exists_balancing_translate t D (zeroSchemeIdeal s).support.isClosed hD v a
  obtain ⟨r, hr⟩ :=
    Scheme.Modules.exists_hom_tensorPow_three_support_zeroSchemeIdeal_eq k t L
      ⟨IsInvertible.exists_isoUnit⟩ (nonempty_iso_translateSection_tensor_square (A := Over.mk t) L)
      s a b
  refine ⟨r, ?_, ?_⟩
  · change u.left.base (IsLocalRing.closedPoint k) ∈ ((zeroSchemeIdeal r).support : Set X)
    rw [hr]
    exact Or.inl (Or.inl (by rw [pt_mul] at hu; exact hu))
  · change v.left.base (IsLocalRing.closedPoint k) ∉ ((zeroSchemeIdeal r).support : Set X)
    rw [hr]
    rintro ((h | h) | h)
    · exact hv (by rw [pt_mul]; exact h)
    · exact hb₁ (by rw [pt_mul]; exact h)
    · exact hb₂ (by rw [pt_mul]; exact h)

private theorem comap_eq_top_of_closedPoint_notMem {R : Type u} [CommRing R] [IsLocalRing R]
    {X : Scheme.{u}} (I : X.IdealSheafData) (f : Spec (.of R) ⟶ X)
    (h : f.base (IsLocalRing.closedPoint R) ∉ I.support) : I.comap f = ⊤ := by
  have ho : (I.comap f).support.compl = ⊤ := by
    apply (IsLocalRing.closed_point_mem_iff (R := R)).1
    rw [Scheme.IdealSheafData.support_comap]
    exact h
  apply (Scheme.IdealSheafData.support_eq_bot_iff _).1
  ext x
  have hx : x ∈ (I.comap f).support.compl := by rw [ho]; trivial
  exact iff_of_false hx (by simp)

/-- At any local test scheme based at a rational point, the compensating two translates
can be made units. The resulting section of the cube retains the entire pulled-back
zero ideal of the specified translate, including along dual numbers. -/
theorem exists_abelian_cube_section_local_zeroSchemeIdeal [IsAlgClosed k] {X : Scheme.{u}}
    (t : X ⟶ Spec (.of k)) [GrpObj (Over.mk t)] [IsAbelianVariety (Over.mk t)]
    (L : X.Modules) [L.IsInvertible] (s : 𝟙_ X.Modules ⟶ L) (hs : s ≠ 0)
    (v a : Pt t) :
    ∃ r : 𝟙_ X.Modules ⟶ L.nyllTensorPow 3, ∀ {R : Type u} [CommRing R] [IsLocalRing R]
      (f : Spec (.of R) ⟶ X),
      f.base (IsLocalRing.closedPoint R) = v.left.base (IsLocalRing.closedPoint k) →
      (zeroSchemeIdeal r).comap f = (zeroSchemeIdeal s).comap (f ≫ T t a) := by
  have : GeometricallyIntegral t := inferInstanceAs (GeometricallyIntegral (Over.mk t).hom)
  have : IsIntegral X := GeometricallyIntegral.isIntegral_of_subsingleton t
  let D : Set X := (zeroSchemeIdeal s).support
  have hL : L.NyllIsInvertible := ⟨IsInvertible.exists_isoUnit⟩
  have hD : D ≠ Set.univ := fun h =>
    hL.genericPoint_notMem_support_zeroSchemeIdeal s hs (by change genericPoint X ∈ D; rw [h]; trivial)
  obtain ⟨b, hb, hc⟩ := exists_balancing_translate t D (zeroSchemeIdeal s).support.isClosed hD v a
  obtain ⟨r, hr⟩ := exists_abelian_cube_section_zeroSchemeIdeal t L s a b
  refine ⟨r, ?_⟩
  intro R _ _ f hf
  have htop (w : Pt t) (hw : (v * w).left.base (IsLocalRing.closedPoint k) ∉ D) :
      (zeroSchemeIdeal s).comap (f ≫ T t w) = ⊤ := by
    apply comap_eq_top_of_closedPoint_notMem
    change (T t w).base (f.base (IsLocalRing.closedPoint R)) ∉ D
    simpa only [hf, ← pt_mul] using hw
  simp only [hr, IdealSheafData.nyllComap_mul, ← IdealSheafData.comap_comp,
    htop b hb, htop (a * b)⁻¹ hc, IdealSheafData.mul_top, IdealSheafData.top_mul]

end
end Fpt.MilneConstant
