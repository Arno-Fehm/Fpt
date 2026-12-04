import Fpt.References.MilneConstant.ShaGeometricDetection

/-! Compare monodromy against the compatible Kummer characters of rational points. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open AddCommGroup Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer
attribute [local instance] Classical.decEq
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000

variable (k : Type) {E : Type} [Field k] [Finite k] [Field E] [CharP k 3] [CharP E 3]
  [Algebra k E] [Algebra (RatFunc k) E] [IsScalarTower k (RatFunc k) E] [FunctionField k E]
  [Algebra k (SeparableClosure E)] [IsScalarTower k E (SeparableClosure E)]

/-- The rational divisions can be chosen independently at each level.
The Frobenius annihilator for the purely arithmetic discrepancy is uniform in `n`. -/
theorem constantSha_zero_iff_levelwise_geometric_Kummer
    (t : tateModule 2 (absoluteSha k (constantModel E)))
    (z : tateModule 2 (cocycles (Galois E) (GeometricPoints (constantModel E))))
    (rep : ∀ n, QuotientAddGroup.mk' (geometricCoboundary (constantModel E)).range (z.1 n) = (t.1 n).1) :
    t = 0 ↔ ∀ n : ℕ, ∃ P : GeometricPoints (constantModel E),
      (2:ℤ)^n • P ∈ (geometricCoboundary (constantModel E)).ker ∧
      ∀ h : geometricSubgroup k (E := E), (z.1 n).1 h.1 = h.1 • P - P := by
  let d := geometricCoboundary (constantModel E)
  constructor
  · intro ht n
    have hq : QuotientAddGroup.mk' d.range (z.1 n) = 0 := (rep n).trans (by rw [ht]; rfl)
    obtain ⟨P,hP⟩ := (QuotientAddGroup.eq_zero_iff (z.1 n)).1 hq
    refine ⟨P, ?_, fun h => congrArg
      (fun c : cocycles (Galois E) (GeometricPoints (constantModel E)) => c.1 h.1) hP.symm⟩
    change d ((2:ℤ)^n • P) = 0
    rw [d.map_zsmul, hP]
    exact tateModule.pow_zsmul_coe z n
  · intro realize
    obtain ⟨m, hm, kill⟩ := exists_geometric_kernel_annihilator k (E:=E)
    have killed : m • t = 0 := by
      apply Subtype.ext
      funext n
      apply Subtype.ext
      change m • (t.1 n).1 = 0
      obtain ⟨P, rat, eq⟩ := realize n
      have tors : (2:ℤ)^n • (z.1 n - d P) = 0 := by
        have hz : (2:ℤ)^n • z.1 n = 0 := tateModule.pow_zsmul_coe z n
        have hP : (2:ℤ)^n • d P = 0 := (d.map_zsmul _ _).symm.trans rat
        rw [smul_sub, hz, hP, sub_zero]
      have van := kill n (z.1 n - d P) tors (fun h => sub_eq_zero.mpr (eq h))
      change m • QuotientAddGroup.mk' d.range (z.1 n - d P) = 0 at van
      rw [map_sub, show QuotientAddGroup.mk' d.range (d P) = 0 from
        (QuotientAddGroup.eq_zero_iff _).2 ⟨P, rfl⟩, sub_zero, rep n] at van
      exact van
    rw [← Int.cast_smul_eq_zsmul ℤ_[2]] at killed
    exact (smul_eq_zero.mp killed).resolve_left (Int.cast_ne_zero.mpr hm)

/-- Realization, up to a denominator depending on the tower, of the geometric
monodromy of locally trivial towers by levelwise divisions of rational points. -/
def LevelwiseGeometricKummer : Prop :=
    ∀ z : tateModule 2 (cocycles (Galois E) (GeometricPoints (constantModel E))),
      (∀ (w : AlgebraicCurve.Place k E) (n : ℕ), ∃ P,
        geometricCoboundary ((constantModel E).map (completionInclusion w)) P =
          (fieldLocalisation (constantModel E) (completionInclusion w)).cocycles (z.1 n)) →
      ∃ e : ℤ, e ≠ 0 ∧ ∀ n : ℕ, ∃ P : GeometricPoints (constantModel E),
        (2:ℤ)^n • P ∈ (geometricCoboundary (constantModel E)).ker ∧
        ∀ h : geometricSubgroup k (E := E), e • (z.1 n).1 h.1 = h.1 • P - P

/-- To annihilate the arithmetic Tate module, a geometric realization may clear a
denominator depending on the tower. Its levelwise rational points can then be chosen
independently. The hypothesis only concerns everywhere locally trivial towers. -/
theorem subsingleton_constantSha_tate_of_geometric_Kummer
    (realize : LevelwiseGeometricKummer k (E := E)) :
    Subsingleton (tateModule 2 (absoluteSha k (constantModel E))) := by
  apply (subsingleton_iff_forall_eq 0).mpr
  intro t
  obtain ⟨z, rep, hloc⟩ := exists_constantSha_cocycleTower t
  obtain ⟨e, he, P⟩ := realize z hloc
  have rep' (n : ℕ) :
      QuotientAddGroup.mk' (geometricCoboundary (constantModel E)).range ((e • z).1 n) = ((e • t).1 n).1 := by
    change QuotientAddGroup.mk' _ (e • z.1 n) = e • (t.1 n).1
    rw [map_zsmul, rep]
  have killed := (constantSha_zero_iff_levelwise_geometric_Kummer k (e • t) (e • z) rep').2 P
  rw [← Int.cast_smul_eq_zsmul ℤ_[2]] at killed
  exact (smul_eq_zero.mp killed).resolve_left (Int.cast_ne_zero.mpr he)

end
end Fpt.MilneConstant.ShaTate
