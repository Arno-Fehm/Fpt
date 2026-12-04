import Fpt.References.MilneConstant.ShaArithmeticFrobenius
import Fpt.References.MilneConstant.ShaArithmeticKernel
import Fpt.References.MilneConstant.ShaGeometricCharacter
import Fpt.References.MilneConstant.ShaTateLift

/-! Geometric monodromy detects a compatible Tate system of arithmetic classes
once it is computed modulo the choice of Kummer representatives. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open AddCommGroup Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
attribute [local instance] Classical.decEq

variable (k : Type) {E : Type} [Field k] [Finite k] [Field E] [CharP k 3] [CharP E 3]
  [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E] [FunctionField k E]
  [Algebra k (SeparableClosure E)] [IsScalarTower k E (SeparableClosure E)]

omit [CharP k 3] in
/-- A single nonzero integer annihilates the arithmetic kernel at every finite
torsion level, including when the function field has an enlarged constant field. -/
theorem exists_geometric_kernel_annihilator :
    ∃ m : ℤ, m ≠ 0 ∧ ∀ (n : ℕ) (c : cocycles (Galois E) (GeometricPoints (constantModel E))),
      (2:ℤ)^n • c = 0 → (∀ h : geometricSubgroup k (E := E), c.1 h.1 = 0) →
        m • QuotientAddGroup.mk' (geometricCoboundary (constantModel E)).range c = 0 := by
  have : Algebra.EssFiniteType k E := essFiniteType k E
  have : Finite (algebraicClosure k E) := FieldTheory.finite_algebraicClosure_of_finite_base k E
  have : CharP (SeparableClosure E) 3 :=
    charP_of_injective_algebraMap (algebraMap E (SeparableClosure E)).injective 3
  have : CharP (algebraicClosure k E) 3 :=
    ((algebraMap (algebraicClosure k E) E).charP_iff_charP 3).mpr inferInstance
  obtain ⟨s,r,hr,scalar⟩ := exists_arithmetic_scalar (algebraicClosure k E)
    (E := E) (S := SeparableClosure E) (separableConstants_fullConstants k E)
  let D := absoluteConstantDegree k E (SeparableClosure E)
  refine ⟨r-1, sub_ne_zero.mpr hr, fun n c tors trivial => ?_⟩
  rw [← map_zsmul]
  apply (QuotientAddGroup.eq_zero_iff _).2
  refine ⟨_, sah_coboundary D.toMonoidHom c s r ?_ ?_⟩
  · intro g hg
    have mem := (absoluteConstantDegree_ker k E (SeparableClosure E)).le
      (show g ∈ D.toMonoidHom.ker from hg)
    exact trivial ⟨g,mem⟩
  · exact fun g => scalar n _ (congrArg (fun x : cocycles (Galois E)
      (GeometricPoints (constantModel E)) => x.1 g) tors)

/-- A tower with trivial geometric monodromy has trivial arithmetic cohomology class. -/
theorem class_zero_of_trivial_geometricCharacter
    (z : tateModule 2 (cocycles (Galois E) (GeometricPoints (constantModel E))))
    (h : ∀ g, geometricCharacter k z g = 1) :
    tateModule.map (QuotientAddGroup.mk' (geometricCoboundary (constantModel E)).range) z = 0 := by
  obtain ⟨m, hm, kill⟩ := exists_geometric_kernel_annihilator k (E:=E)
  let t := tateModule.map (QuotientAddGroup.mk' (geometricCoboundary (constantModel E)).range) z
  have killed : m • t = 0 := Subtype.ext (funext fun n =>
    kill n (z.1 n) (tateModule.pow_zsmul_coe z n) (fun g =>
      congrArg (fun x : Multiplicative (tateModule 2 (GeometricPoints (constantModel E))) =>
        x.toAdd.1 n) (h g)))
  rw [← Int.cast_smul_eq_zsmul ℤ_[2]] at killed
  exact (smul_eq_zero.mp killed).resolve_left (Int.cast_ne_zero.mpr hm)

/-- A Tate–Shafarevich Tate class is zero exactly when one of its compatible Kummer
representatives has trivial geometric monodromy. -/
theorem constantSha_zero_iff_trivial_geometric_representative
    (t : tateModule 2 (absoluteSha k (constantModel E))) :
    t = 0 ↔ ∃ z : tateModule 2 (cocycles (Galois E) (GeometricPoints (constantModel E))),
      (∀ n, QuotientAddGroup.mk' (geometricCoboundary (constantModel E)).range (z.1 n) = (t.1 n).1) ∧
      ∀ g, geometricCharacter k z g = 1 := by
  constructor
  · rintro rfl
    exact ⟨0, fun _ => rfl, fun _ => rfl⟩
  · rintro ⟨z, rep, trivial⟩
    have eq := class_zero_of_trivial_geometricCharacter k z trivial
    apply Subtype.ext
    funext n
    apply Subtype.ext
    exact (rep n).symm.trans (congrArg
      (fun x : tateModule 2 (HOne (geometricCoboundary (constantModel E))) => x.1 n) eq)

end
end Fpt.MilneConstant.ShaTate
