import Fpt.References.MilneConstant.TateThetaGroup
import Fpt.References.MilneConstant.ThetaExtensionSplitting
import WeilConjectures.AlgebraicGeometry.Modules.Endomorphism
import WeilConjectures.AlgebraicGeometry.GlobalSectionsBijective
import WeilConjectures.AlgebraicGeometry.Cohomology.PushforwardZero
import Mathlib.GroupTheory.Commutator.Basic

/-! Scalar automorphisms in the theta group of a line bundle. -/

namespace Fpt.MilneConstant

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj Scheme.Modules Opposite
open scoped commutatorElement

universe u
noncomputable section

variable {X : Scheme.{u}} (L : X.Modules)

/-- Every endomorphism of an invertible module is multiplication by a unique global function. -/
def scalarModuleEndEquiv [L.IsInvertible] : Γ(X, ⊤) ≃* End L := by
  let scalar : Γ(X, ⊤) →* End L :=
    { toFun s := End.of (L.smulHom s)
      map_one' := End.ext (smulHom_one L)
      map_mul' s t := End.ext (smulHom_mul L s t) }
  refine MulEquiv.ofBijective scalar ⟨?_, ?_⟩
  · intro s t h
    exact eq_of_smulHom_eq L (congrArg End.asHom h)
  · intro f
    obtain ⟨s, hs⟩ := exists_eq_smulHom L f.asHom
    exact ⟨s, End.ext hs.symm⟩

/-- The scalar identification for automorphisms of a line bundle. -/
def scalarModuleAutEquiv [L.IsInvertible] : Γ(X, ⊤)ˣ ≃* Aut L :=
  (Units.mapEquiv (scalarModuleEndEquiv L)).trans (Aut.unitsEndEquivAut L)

variable {k : Type u} [Field k]
variable {A : Over (Spec (.of k))} [GrpObj A] [IsAbelianVariety A]
variable (H : Subgroup (𝟙_ (Over (Spec (.of k))) ⟶ A))
variable (M : A.left.Modules) [M.IsInvertible]

private theorem globalSectionsBijectiveOfAbelian (A : Over (Spec (.of k)))
    [GrpObj A] [IsAbelianVariety A] :
    letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
    Scheme.GlobalSectionsBijective k A.left := by
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have : IsProper (A.left ↘ Spec (.of k)) := inferInstanceAs (IsProper A.hom)
  have : Smooth (A.left ↘ Spec (.of k)) := inferInstanceAs (Smooth A.hom)
  have : GeometricallyReduced (A.left ↘ Spec (.of k)) := Smooth.geometricallyReduced _
  have : GeometricallyConnected (A.left ↘ Spec (.of k)) :=
    IsAbelianVariety.geometricallyConnected A
  infer_instance

/-- In the theta group on an abelian variety, the automorphisms over the identity are
multiplications by nonzero field scalars. -/
def thetaScalarsEquiv : kˣ ≃* (thetaProjection H M).ker := by
  letI : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  haveI := globalSectionsBijectiveOfAbelian A
  let e : k ≃+* Γ(A.left, ⊤) :=
    RingEquiv.ofBijective (Scheme.globalSectionsRingHom k (X := A.left))
      Scheme.GlobalSectionsBijective.bijective_globalSectionsRingHom
  exact (Units.mapEquiv e.toMulEquiv).trans ((scalarModuleAutEquiv M).trans
    (thetaKernelEquiv H M))

/-- The kernel of the theta projection is central. -/
theorem thetaKernel_commutes (a : (thetaProjection H M).ker) (b : ThetaGroup H M) :
    Commute a.val b := by
  let u := (thetaKernelEquiv H M).symm a
  have hu : thetaKernelMap H M u = a := (thetaKernelEquiv H M).apply_symm_apply a
  rw [← hu]
  obtain ⟨c, hc⟩ := exists_eq_smulHom M u.asIso.inv
  let : A.left.Over (Spec (.of k)) := ⟨A.hom⟩
  have := globalSectionsBijectiveOfAbelian A
  obtain ⟨d, rfl⟩ := (Scheme.GlobalSectionsBijective.bijective_globalSectionsRingHom
    (k := k) (X := A.left)).surjective c
  let t := b.val.2.asIso.inv
  have ht : t.base = (translateSection b.val.1.val).left := b.property
  have : t.base.IsOver (Spec (.of k)) :=
    ⟨ht.symm ▸ (translateSection b.val.1.val).w⟩
  change (thetaKernelMap H M u).val * b = b * (thetaKernelMap H M u).val
  apply Subtype.ext
  apply Prod.ext
  · exact (_root_.one_mul b.val.1).trans (_root_.mul_one b.val.1).symm
  · have he : (moduleAt A.left).map u.asIso.inv ≫ t = t ≫
        (moduleAt A.left).map u.asIso.inv := by
      rw [hc]
      apply moduleAt_comm_of_fiber_comm
      rw [pullback_map_smulHom, Scheme.Hom.appTop_globalSectionsRingHom]
      exact smulHom_naturality t.fiber _
    let e := ((thetaKernelMap H M u).val * b).val.2.asIso
    let e' := (b * (thetaKernelMap H M u).val).val.2.asIso
    have he' : e.symm = e'.symm := Iso.ext (show e.inv = e'.inv from he)
    exact Aut.ext (congrArg (fun w : moduleOverScheme M ≅ moduleOverScheme M => w.symm) he')

private def thetaCommutatorInKernel (a b : ThetaGroup H M) : (thetaProjection H M).ker :=
  ⟨⁅a, b⁆, by
    change thetaProjection H M ⁅a, b⁆ = 1
    rw [map_commutatorElement]
    exact (Commute.all _ _).commutator_eq⟩

/-- The scalar by which the commutator of two lifts acts on the line bundle. -/
def thetaCommutator (a b : ThetaGroup H M) : kˣ :=
  (thetaScalarsEquiv H M).symm (thetaCommutatorInKernel H M a b)

theorem thetaCommutator_eq_one_iff (a b : ThetaGroup H M) :
    thetaCommutator H M a b = 1 ↔ Commute a b := by
  rw [← commutatorElement_eq_one_iff_commute]
  unfold thetaCommutator
  rw [map_eq_one_iff _ (thetaScalarsEquiv H M).symm.injective]
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

/-- The theta commutator depends only on the two translations. -/
theorem thetaCommutator_eq_of_projection_eq (a a' b b' : ThetaGroup H M)
    (ha : thetaProjection H M a = thetaProjection H M a')
    (hb : thetaProjection H M b = thetaProjection H M b') :
    thetaCommutator H M a b = thetaCommutator H M a' b' := by
  let c : (thetaProjection H M).ker := ⟨a⁻¹ * a', by
    change thetaProjection H M (a⁻¹ * a') = 1
    rw [map_mul, map_inv, ha, inv_mul_cancel]⟩
  let d : (thetaProjection H M).ker := ⟨b⁻¹ * b', by
    change thetaProjection H M (b⁻¹ * b') = 1
    rw [map_mul, map_inv, hb, inv_mul_cancel]⟩
  have hac : a' = a * c.val := (mul_inv_cancel_left a a').symm
  have hbd : b' = b * d.val := (mul_inv_cancel_left b b').symm
  have hc := (thetaKernel_commutes H M c (b * d.val)).commutator_eq
  have hd := (thetaKernel_commutes H M d a).symm.commutator_eq
  unfold thetaCommutator
  apply congrArg (thetaScalarsEquiv H M).symm
  apply Subtype.ext
  change ⁅a, b⁆ = ⁅a', b'⁆
  rw [hac, hbd, commutatorElement_mul_left_eq_conj_mul, hc, _root_.mul_one, mul_inv_cancel,
    _root_.one_mul, commutatorElement_mul_right_eq_mul_conj, hd, _root_.mul_one,
    _root_.mul_assoc, mul_inv_cancel, _root_.mul_one]

/-- The theta commutator pairing on a subgroup of torsion sections. -/
def thetaPairing (m : ℕ) (htorsion : ∀ x : H, x.val ^ m = 1) (x y : H) : kˣ :=
  let onto := thetaProjection_surjective H M m htorsion
  thetaCommutator H (M.tensorPow m) (Function.surjInv onto x) (Function.surjInv onto y)

theorem thetaPairing_projection (m : ℕ) (htorsion : ∀ x : H, x.val ^ m = 1)
    (a b : ThetaGroup H (M.tensorPow m)) :
    thetaPairing H M m htorsion (thetaProjection H (M.tensorPow m) a)
      (thetaProjection H (M.tensorPow m) b) = thetaCommutator H (M.tensorPow m) a b := by
  unfold thetaPairing
  exact thetaCommutator_eq_of_projection_eq H (M.tensorPow m) _ _ _ _
    (Function.rightInverse_surjInv _ _) (Function.rightInverse_surjInv _ _)

/-- A commutative theta group above a torsion subgroup over an algebraically closed
field splits, giving coherent lifts of all translations. -/
theorem thetaSection_of_commute [IsAlgClosed k] (m : ℕ)
    (htorsion : ∀ x : H, x.val ^ m = 1)
    (hcommute : ∀ a b : ThetaGroup H (M.tensorPow m), Commute a b) :
    ∃ s : H →* ThetaGroup H (M.tensorPow m),
      Function.RightInverse s (thetaProjection H (M.tensorPow m)) :=
  theta_extension_section_of_commute (thetaProjection H (M.tensorPow m))
    (thetaProjection_surjective H M m htorsion) (thetaScalarsEquiv H (M.tensorPow m)) hcommute

/-- Triviality of the scalar commutators gives a coherent translation action. -/
theorem thetaSection_of_trivial_commutator [IsAlgClosed k] (m : ℕ)
    (htorsion : ∀ x : H, x.val ^ m = 1)
    (htrivial : ∀ a b : ThetaGroup H (M.tensorPow m),
      thetaCommutator H (M.tensorPow m) a b = 1) :
    ∃ s : H →* ThetaGroup H (M.tensorPow m),
      Function.RightInverse s (thetaProjection H (M.tensorPow m)) :=
  thetaSection_of_commute H M m htorsion fun a b =>
    (thetaCommutator_eq_one_iff H (M.tensorPow m) a b).1 (htrivial a b)

/-- Isotropy for the theta pairing supplies a compatible lift of all translations. -/
theorem thetaSection_of_isotropic [IsAlgClosed k] (m : ℕ)
    (htorsion : ∀ x : H, x.val ^ m = 1)
    (hisotropic : ∀ x y : H, thetaPairing H M m htorsion x y = 1) :
    ∃ s : H →* ThetaGroup H (M.tensorPow m),
      Function.RightInverse s (thetaProjection H (M.tensorPow m)) :=
  thetaSection_of_trivial_commutator H M m htorsion fun a b =>
    (thetaPairing_projection H M m htorsion a b).symm.trans (hisotropic _ _)

end
end Fpt.MilneConstant
