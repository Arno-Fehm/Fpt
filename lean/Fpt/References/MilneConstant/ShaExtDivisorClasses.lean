import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Power classes with divisible principal divisor, and torsion divisor classes. -/
namespace Fpt.MilneConstant.ShaExt.DivisorClasses
noncomputable section
variable {F D : Type*} [AddCommGroup F] [AddCommGroup D] (v : F →+ D) (m : ℕ)

private abbrev mult (X : Type*) [AddCommGroup X] (n : ℕ) : X →+ X := n • AddMonoidHom.id X

/-- Functions whose divisor is divisible by `m`. -/
def divisibleDivisor : AddSubgroup F := (mult D m).range.comap v

theorem mem_divisibleDivisor (f : F) :
    f ∈ divisibleDivisor v m ↔ ∃ z, m • z = v f := Iff.rfl

/-- An `m`th power has divisible divisor. -/
def power : F →+ divisibleDivisor v m :=
  (mult F m).codRestrict _ (fun f => ⟨v f, (v.map_nsmul m f).symm⟩)

variable (hinj : Function.Injective (mult D m))

/-- The unique quotient of the function's divisor by `m`. -/
def divided : divisibleDivisor v m →+ D where
  toFun f := Classical.choose ((mem_divisibleDivisor v m f.1).mp f.2)
  map_zero' := by
    apply hinj
    exact (Classical.choose_spec ((mem_divisibleDivisor v m 0).mp (zero_mem _))).trans
      ((map_zero v).trans (map_zero _).symm)
  map_add' f g := by
    apply hinj
    rw [map_add]
    exact (Classical.choose_spec ((mem_divisibleDivisor v m _).mp (f+g).2)).trans
      ((map_add v _ _).trans (congrArg₂ (· + ·)
        (Classical.choose_spec ((mem_divisibleDivisor v m _).mp f.2)).symm
        (Classical.choose_spec ((mem_divisibleDivisor v m _).mp g.2)).symm))

theorem multiple_divided (f : divisibleDivisor v m) : m • divided v m hinj f = v f :=
  Classical.choose_spec ((mem_divisibleDivisor v m _).mp f.2)

/-- Send a function to the class of its divisor divided by `m`. -/
def divisorClass : divisibleDivisor v m →+ AddSubgroup.torsionBy (D ⧸ v.range) (m : ℤ) :=
  ((QuotientAddGroup.mk' v.range).comp (divided v m hinj)).codRestrict _ fun f => by
    apply AddSubgroup.torsionBy.nsmul_iff.mpr
    change m • QuotientAddGroup.mk (divided v m hinj f) = 0
    rw [← QuotientAddGroup.mk_nsmul, multiple_divided]
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩

theorem divisorClass_surjective : Function.Surjective (divisorClass v m hinj) := by
  rintro ⟨z, hz⟩
  obtain ⟨d, rfl⟩ := QuotientAddGroup.mk'_surjective v.range z
  have hd : m • d ∈ v.range := by
    apply (QuotientAddGroup.eq_zero_iff _).1
    exact (map_nsmul (QuotientAddGroup.mk' v.range) m d).trans
      (AddSubgroup.torsionBy.nsmul_iff.mp hz)
  obtain ⟨f, hf⟩ := hd
  let g : divisibleDivisor v m := ⟨f, ⟨d, hf.symm⟩⟩
  refine ⟨g, Subtype.ext (congrArg (QuotientAddGroup.mk' v.range) (hinj ?_))⟩
  exact (multiple_divided v m hinj g).trans hf

variable (constants : ∀ f : F, v f = 0 → ∃ b : F, m • b = f)

include constants

theorem ker_divisorClass : (divisorClass v m hinj).ker = (power v m).range := by
  ext f
  constructor
  · intro hf
    have hc : QuotientAddGroup.mk (divided v m hinj f) = (0 : D ⧸ v.range) :=
      congrArg Subtype.val hf
    obtain ⟨g, hg⟩ := (QuotientAddGroup.eq_zero_iff _).1 hc
    have zeroDiv : v (f.1 - m • g) = 0 := by
      rw [map_sub, map_nsmul, hg, multiple_divided, sub_self]
    obtain ⟨b, hb⟩ := constants _ zeroDiv
    exact ⟨b + g, Subtype.ext (by change m • (b + g) = f.1; rw [nsmul_add, hb, sub_add_cancel])⟩
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    change QuotientAddGroup.mk (divided v m hinj (power v m g)) = (0 : D ⧸ v.range)
    apply (QuotientAddGroup.eq_zero_iff _).2
    refine ⟨g, hinj ?_⟩
    exact (v.map_nsmul m g).symm.trans (multiple_divided v m hinj (power v m g)).symm

/-- Unramified power classes are the `m`-torsion in the divisor class group whenever functions
with zero divisor are `m`th powers. All maps send a function to the class of its divided divisor. -/
def powerClassesEquiv :
    divisibleDivisor v m ⧸ (power v m).range ≃+ AddSubgroup.torsionBy (D ⧸ v.range) (m : ℤ) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_divisorClass v m hinj constants).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (divisorClass v m hinj)
      (divisorClass_surjective v m hinj))

end
end Fpt.MilneConstant.ShaExt.DivisorClasses
