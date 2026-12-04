import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.CategoryTheory.Abelian.Exact

/-! The finite-level extension boundary used in Milne's constant-curve result.
In an abelian category such as abelian sheaves, the multiplication exact
sequence gives `Hom(J[2^n],E) → Ext¹(J,E)[2^n]`. The boundary is onto,
its kernel consists of restrictions from `J`, and restriction from the next
level corresponds to doubling on extension classes. -/

namespace Fpt.MilneConstant.KummerExt
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
noncomputable section
universe w v u
variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable (J E : C)

def power (n : ℕ) : J ⟶ J := (2 : ℤ)^n • 𝟙 J

abbrev torsion (n : ℕ) := kernel (power J n)

abbrev sequence (n : ℕ) : ShortComplex C :=
  ShortComplex.mk (kernel.ι (power J n)) (power J n) (kernel.condition _)

omit [HasExt.{w} C] in
theorem shortExact (n : ℕ) [Epi (power J n)] : (sequence J n).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _) (inferInstanceAs (Mono (kernel.ι (power J n))))
    (inferInstanceAs (Epi (power J n)))

omit [HasExt.{w} C] in
theorem power_succ (n : ℕ) : power J (n+1) = power J n ≫ ((2 : ℤ) • 𝟙 J) := by
  simp [power, pow_succ', smul_smul]

def inclusion (n : ℕ) : torsion J n ⟶ torsion J (n+1) :=
  kernel.lift _ (kernel.ι _) (by rw [power_succ,← Category.assoc,kernel.condition,zero_comp])

/-- Morphism of the two Kummer sequences. It is the identity on the middle
copy of `J` and multiplication by two on the right copy. -/
def successor (n : ℕ) : sequence J n ⟶ sequence J (n+1) :=
  ShortComplex.homMk (inclusion J n) (𝟙 J) ((2 : ℤ) • 𝟙 J)
    (by change kernel.lift _ _ _ ≫ kernel.ι _ = _ ≫ 𝟙 J; simp)
    (by change 𝟙 J ≫ power J (n+1) = power J n ≫ _; rw [Category.id_comp,power_succ])

variable (n : ℕ) [Epi (power J n)]

/-- Pushout of the multiplication exact sequence by a homomorphism
`J[2^n] → E`, as an actual derived-category extension class. -/
def boundary : (torsion J n ⟶ E) →+ Ext.{w} J E 1 :=
  (((shortExact J n).extClass).precomp E (add_zero 1)).comp Ext.addEquiv₀.symm.toAddMonoidHom

theorem boundary_eq (f : torsion J n ⟶ E) :
    boundary J E n f = (shortExact J n).extClass.comp (Ext.mk₀ f) (add_zero 1) := rfl

theorem boundary_restriction (f : J ⟶ E) :
    boundary J E n (kernel.ι (power J n) ≫ f) = 0 := by
  rw [boundary_eq, ← Ext.mk₀_comp_mk₀]
  exact (shortExact J n).extClass_comp_assoc (Ext.mk₀ f)

theorem boundary_eq_zero_iff (f : torsion J n ⟶ E) :
    boundary J E n f = 0 ↔ ∃ h : J ⟶ E, kernel.ι (power J n) ≫ h = f := by
  constructor
  · intro hf
    obtain ⟨x,hx⟩ := Ext.contravariant_sequence_exact₁ (shortExact J n) E
      (Ext.mk₀ f) (n₁ := 1) (by decide) hf
    obtain ⟨h,rfl⟩ := Ext.addEquiv₀.symm.surjective x
    change (Ext.mk₀ (kernel.ι (power J n))).comp (Ext.mk₀ h) _ = Ext.mk₀ f at hx
    rw [Ext.mk₀_comp_mk₀] at hx
    exact ⟨h,Ext.addEquiv₀.symm.injective hx⟩
  · rintro ⟨h,rfl⟩
    exact boundary_restriction J E n h

set_option maxHeartbeats 600000 in
private theorem scalar_pullback {X Y : C} (m : ℤ) (x : Ext.{w} X Y 1) :
    (Ext.mk₀ (m • 𝟙 X)).comp x (zero_add 1) = m • x := by
  have hm : Ext.mk₀ (m • 𝟙 X) = m • Ext.mk₀ (𝟙 X) :=
    map_zsmul ((Ext.addEquiv₀ (X := X) (Y := X)).symm : (X ⟶ X) ≃+ Ext.{w} X X 0) m (𝟙 X)
  rw [hm]
  exact ((x.postcomp X (zero_add 1)).map_zsmul m (Ext.mk₀ (𝟙 X))).trans
    (congrArg (m • ·) (Ext.mk₀_id_comp x))

theorem boundary_cover (x : Ext.{w} J E 1) (hx : (2 : ℤ)^n • x = 0) :
    ∃ f : torsion J n ⟶ E, boundary J E n f = x := by
  obtain ⟨y,hy⟩ := Ext.contravariant_sequence_exact₃ (shortExact J n) E x
    (n₀ := 0) (hn₀ := rfl) (by
      change (Ext.mk₀ ((2 : ℤ)^n • 𝟙 J)).comp x (zero_add 1) = 0
      rw [scalar_pullback]; exact hx)
  obtain ⟨f,rfl⟩ := Ext.addEquiv₀.symm.surjective y
  exact ⟨f,hy⟩

theorem boundary_next [Epi (power J (n+1))] (f : torsion J (n+1) ⟶ E) :
    boundary J E n (inclusion J n ≫ f) = (2 : ℤ) • boundary J E (n+1) f := by
  have hn := ShortComplex.ShortExact.extClass_naturality
    (shortExact J n) (shortExact J (n+1)) (successor J n)
  change (shortExact J n).extClass.comp (Ext.mk₀ (inclusion J n)) (add_zero 1) =
    (Ext.mk₀ ((2 : ℤ) • 𝟙 J)).comp (shortExact J (n+1)).extClass (zero_add 1) at hn
  rw [boundary_eq, ← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_second_deg_zero, hn,
    Ext.comp_assoc_of_third_deg_zero, scalar_pullback, boundary_eq]

end
end Fpt.MilneConstant.KummerExt
