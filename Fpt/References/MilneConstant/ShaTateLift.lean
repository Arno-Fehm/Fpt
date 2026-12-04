import Fpt.References.MilneConstant.AbsoluteSha
import WeilConjectures.GroupTheory.TateModule

/-! Compatible Kummer cocycles representing a Tate-module class of the actual arithmetic Sha. -/
namespace Fpt.MilneConstant.ShaTate
noncomputable section
open AddCommGroup Fpt.EllipticGalois Fpt.Kummer Fpt.CharThree
attribute [local instance] Classical.decEq

section Quotient
variable {A Z : Type*} [AddCommGroup A] [AddCommGroup Z] (d : A →+ Z) (ℓ : ℕ) [Fact ℓ.Prime]

/-- In a quotient by an `ℓ`-divisible image, every compatible Tate system has strictly
compatible torsion representatives upstairs. -/
theorem surjective_tateModule_mk
    (divide : Function.Surjective fun a : A => ℓ • a) :
    Function.Surjective (tateModule.map (ℓ := ℓ) (QuotientAddGroup.mk' d.range)) := by
  intro t
  let q := QuotientAddGroup.mk' d.range
  let S (n : ℕ) := {z : Z // q z = t.1 n}
  have zero : q 0 = t.1 0 := by
    rw [map_zero]
    simpa using (tateModule.pow_zsmul_coe t 0).symm
  have lift (n : ℕ) (s : S n) : ∃ u : S (n+1), ℓ • u.1 = s.1 := by
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective d.range (t.1 (n+1))
    have ht : ℓ • t.1 (n+1) = t.1 n := by
      simpa only [natCast_zsmul] using tateModule.zsmul_coe_succ t n
    have hq : q (ℓ • z - s.1) = 0 := by rw [map_sub, map_nsmul, show q z = _ from hz, ht, s.2, sub_self]
    obtain ⟨a, ha⟩ := (QuotientAddGroup.eq_zero_iff _).1 hq
    obtain ⟨b, hb⟩ := divide a
    change ℓ • b = a at hb
    have hb' : q (d b) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩
    refine ⟨⟨z - d b, by rw [map_sub, show q z = _ from hz, hb', sub_zero]⟩, ?_⟩
    change ℓ • (z - d b) = s.1
    rw [nsmul_sub, ← map_nsmul, hb, ha, sub_sub_cancel]
  let s : ∀ n : ℕ, S n := fun n => Nat.rec ⟨0, zero⟩ (fun n y => (lift n y).choose) n
  have step (n : ℕ) : ℓ • (s (n+1)).1 = (s n).1 := (lift n (s n)).choose_spec
  have torsion (n : ℕ) : (ℓ : ℤ)^n • (s n).1 = 0 := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      rw [pow_succ, mul_smul, natCast_zsmul, step, ih]
  exact ⟨⟨fun n => (s n).1, torsion,
    fun n => by simpa only [natCast_zsmul] using step n⟩, Subtype.ext (funext fun n => (s n).2)⟩

end Quotient

variable {k E : Type} [Field k] [Field E] [CharP E 3] [Algebra k E]

/-- Every Tate system of locally trivial arithmetic classes of the constant curve lifts to
one tower of continuous cocycles. At every place, every coordinate is a genuine coboundary. -/
theorem exists_constantSha_cocycleTower (t : tateModule 2 (absoluteSha k (constantModel E))) :
    ∃ z : tateModule 2 (cocycles Gal(SeparableClosure E/E) (GeometricPoints (constantModel E))),
      (∀ n, QuotientAddGroup.mk' (geometricCoboundary (constantModel E)).range (z.1 n) = (t.1 n).1) ∧
      ∀ (w : AlgebraicCurve.Place k E) (n : ℕ), ∃ P,
        geometricCoboundary ((constantModel E).map (completionInclusion w)) P =
          (fieldLocalisation (constantModel E) (completionInclusion w)).cocycles (z.1 n) := by
  let W := constantModel E
  have doubles : Function.Surjective (fun a : GeometricPoints W => (2 : ℕ) • a) :=
    geometric_doubling 1 0 one_ne_zero
  obtain ⟨z, hz⟩ := surjective_tateModule_mk (geometricCoboundary W) 2 doubles
    (tateModule.map (absoluteSha k W).subtype t)
  have level (n : ℕ) : QuotientAddGroup.mk' (geometricCoboundary W).range (z.1 n) = (t.1 n).1 :=
    congrArg (fun u => (u : tateModule 2 (HOne (geometricCoboundary W))).1 n) hz
  refine ⟨z, level, fun w n => ?_⟩
  have loc := AddSubgroup.mem_iInf.mp (t.1 n).2 w
  rw [← level n] at loc
  exact (QuotientAddGroup.eq_zero_iff _).1 loc

end
end Fpt.MilneConstant.ShaTate
