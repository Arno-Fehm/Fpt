import WeilConjectures.GroupTheory.TateModule

/-! Assembling compatible finite pairings into an integral Tate pairing. -/

namespace Fpt.MilneConstant

open AddCommGroup

noncomputable section

variable (ℓ : ℕ) {G U : Type*} [AddCommGroup G] [AddCommGroup U]

/-- The `ℓ^n`-torsion level of an additive group. -/
abbrev torsionLevel (G : Type*) [AddCommGroup G] (n : ℕ) :=
  AddSubgroup.torsionBy G ((ℓ : ℤ) ^ n)

/-- The transition between successive torsion levels is multiplication by `ℓ`. -/
def torsionLevelTransition {n : ℕ} (x : torsionLevel ℓ G (n + 1)) :
    torsionLevel ℓ G n :=
  ⟨(ℓ : ℤ) • x.val, by
    change (ℓ : ℤ) ^ n • ((ℓ : ℤ) • x.val) = 0
    rw [← mul_smul, ← pow_succ]
    exact x.property⟩

/-- Bilinear pairings at the finite levels, with the transition acting on both inputs. -/
structure TateBilinearTower (G U : Type*) [AddCommGroup G] [AddCommGroup U] where
  level (n : ℕ) : torsionLevel ℓ G n →+ torsionLevel ℓ G n →+ torsionLevel ℓ U n
  transition (n : ℕ) (x y : torsionLevel ℓ G (n + 1)) :
    torsionLevelTransition ℓ (level (n + 1) x y) =
      level n (torsionLevelTransition ℓ x) (torsionLevelTransition ℓ y)

variable [Fact ℓ.Prime]

/-- Evaluation of a Tate point in its finite torsion level. -/
def tateLevel (t : tateModule ℓ G) (n : ℕ) : torsionLevel ℓ G n :=
  ⟨t.val n, tateModule.pow_zsmul_coe t n⟩

omit [Fact ℓ.Prime] in
@[simp] theorem tateLevel_add (x y : tateModule ℓ G) (n : ℕ) :
    tateLevel ℓ (x + y) n = tateLevel ℓ x n + tateLevel ℓ y n := rfl

@[simp] theorem tateLevel_smul (a : ℤ_[ℓ]) (x : tateModule ℓ G) (n : ℕ) :
    tateLevel ℓ (a • x) n = (a.appr n : ℤ) • tateLevel ℓ x n := rfl

omit [Fact ℓ.Prime] in
@[simp] theorem torsionLevelTransition_tateLevel (t : tateModule ℓ G) (n : ℕ) :
    torsionLevelTransition ℓ (tateLevel ℓ t (n + 1)) = tateLevel ℓ t n :=
  Subtype.ext (tateModule.zsmul_coe_succ t n)

namespace TateBilinearTower

variable {ℓ} (b : TateBilinearTower ℓ G U)

private def limitValue (x y : tateModule ℓ G) : tateModule ℓ U :=
  ⟨fun n => (b.level n (tateLevel ℓ x n) (tateLevel ℓ y n)).val, by
    refine ⟨fun n => (b.level n (tateLevel ℓ x n) (tateLevel ℓ y n)).property, fun n => ?_⟩
    have h := b.transition n (tateLevel ℓ x (n + 1)) (tateLevel ℓ y (n + 1))
    rw [torsionLevelTransition_tateLevel, torsionLevelTransition_tateLevel] at h
    exact congrArg Subtype.val h⟩

/-- The compatible finite pairings give a bilinear form with values in the Tate module
of the target group, using the ordinary adic scalar action on each coordinate. -/
def limit : tateModule ℓ G →ₗ[ℤ_[ℓ]] tateModule ℓ G →ₗ[ℤ_[ℓ]] tateModule ℓ U where
  toFun x :=
    { toFun := b.limitValue x
      map_add' y z := by
        apply Subtype.ext
        funext n
        change (b.level n (tateLevel ℓ x n) (tateLevel ℓ (y + z) n)).val = _
        rw [tateLevel_add, map_add]
        rfl
      map_smul' a y := by
        apply Subtype.ext
        funext n
        change (b.level n (tateLevel ℓ x n) (tateLevel ℓ (a • y) n)).val = _
        rw [tateLevel_smul, map_zsmul]
        rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    funext n
    change (b.level n (tateLevel ℓ (x + y) n) (tateLevel ℓ z n)).val = _
    rw [tateLevel_add, map_add]
    rfl
  map_smul' a x := by
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    funext n
    change (b.level n (tateLevel ℓ (a • x) n) (tateLevel ℓ y n)).val = _
    rw [tateLevel_smul, map_zsmul]
    rfl

@[simp] theorem tateLevel_limit (x y : tateModule ℓ G) (n : ℕ) :
    tateLevel ℓ (b.limit x y) n = b.level n (tateLevel ℓ x n) (tateLevel ℓ y n) := rfl

end TateBilinearTower
end
end Fpt.MilneConstant
