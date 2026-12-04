import Fpt.References.PoonenStoll.BrauerScalars

/-! The two Galois modules of rational functions in the homogeneous-space
definition of Cassels–Tate. The action on a trivialized torsor is semilinear
on its function field and restricts to the usual action on constants. -/

namespace Fpt.PoonenStoll.Brauer
noncomputable section
variable (K L : Type*) [Field K] [Field L] [Algebra (SeparableClosure K) L]
local notation "G" => Gal(SeparableClosure K/K)

/-- In coordinates on the geometric torsor the descent action acts on rational
functions, preserves constants, and every rational function has open stabilizer. -/
structure FunctionFieldAction where
  act : G →* (L ≃+* L)
  on_constants (σ : G) (c : SeparableClosure K) :
    act σ (algebraMap (SeparableClosure K) L c) = algebraMap (SeparableClosure K) L (σ c)
  open_stabilizer (f : L) : IsOpen {σ : G | act σ f = f}

namespace FunctionFieldAction
variable {K L} (ρ : FunctionFieldAction K L)

/-- Nonzero rational functions, in additive notation for cohomology. -/
def Functions (_ρ : FunctionFieldAction K L) := Additive Lˣ
instance : AddCommGroup ρ.Functions := inferInstanceAs (AddCommGroup (Additive Lˣ))
instance : TopologicalSpace ρ.Functions := ⊥
instance : DiscreteTopology ρ.Functions := ⟨rfl⟩

private def onFunctions (σ : G) : ρ.Functions →+ ρ.Functions :=
  (Units.map (ρ.act σ).toRingHom.toMonoidHom).toAdditive

instance : DistribMulAction G ρ.Functions where
  smul σ f := ρ.onFunctions σ f
  one_smul f := by
    change Additive.ofMul (Units.map (ρ.act 1).toRingHom.toMonoidHom f.toMul) = f
    rw [map_one]
    rfl
  mul_smul σ τ f := by
    change Additive.ofMul (Units.map (ρ.act (σ*τ)).toRingHom.toMonoidHom f.toMul) = _
    rw [map_mul]
    rfl
  smul_zero σ := (ρ.onFunctions σ).map_zero
  smul_add σ := (ρ.onFunctions σ).map_add

instance : ContinuousSMul G ρ.Functions := by
  apply continuousSMul_iff_stabilizer_isOpen.mpr
  intro f
  convert ρ.open_stabilizer f.toMul.val using 1
  ext σ
  change σ • f = f ↔ ρ.act σ f.toMul.val = f.toMul.val
  exact ⟨fun h => congrArg (fun x : ρ.Functions => x.toMul.val) h,
    fun h => congrArg Additive.ofMul (Units.ext h)⟩

/-- Constant functions on the geometric torsor. -/
def constants : Scalars K →+ ρ.Functions :=
  (Units.map (algebraMap (SeparableClosure K) L).toMonoidHom).toAdditive

theorem constants_injective : Function.Injective ρ.constants := by
  intro x y h
  apply congrArg Additive.ofMul
  apply Units.ext
  exact (algebraMap (SeparableClosure K) L).injective (congrArg (fun u : ρ.Functions => u.toMul.val) h)

theorem constants_equivariant (σ : G) (x : Scalars K) : ρ.constants (σ • x) = σ • ρ.constants x :=
  congrArg Additive.ofMul (Units.ext (ρ.on_constants σ x.toMul.val).symm)

/-- Rational functions modulo constants, with the quotient descent action. -/
def Classes (_ρ : FunctionFieldAction K L) :=
  Additive (Lˣ ⧸ (Units.map (algebraMap (SeparableClosure K) L).toMonoidHom).range)
instance : AddCommGroup ρ.Classes := inferInstanceAs
  (AddCommGroup (Additive (Lˣ ⧸ (Units.map (algebraMap (SeparableClosure K) L).toMonoidHom).range)))
instance : TopologicalSpace ρ.Classes := ⊥
instance : DiscreteTopology ρ.Classes := ⟨rfl⟩

def modConstants : ρ.Functions →+ ρ.Classes := (QuotientGroup.mk' _).toAdditive

theorem modConstants_surjective : Function.Surjective ρ.modConstants :=
  QuotientGroup.mk'_surjective (Units.map (algebraMap (SeparableClosure K) L).toMonoidHom).range

theorem constants_exact : ρ.constants.range = ρ.modConstants.ker := by
  ext x
  exact (QuotientGroup.eq_one_iff
    (N := (Units.map (algebraMap (SeparableClosure K) L).toMonoidHom).range) x.toMul).symm

private def onClasses (σ : G) : ρ.Classes →+ ρ.Classes :=
  (QuotientGroup.map _ _ (Units.map (ρ.act σ).toRingHom.toMonoidHom) (by
    rintro u ⟨c, rfl⟩
    exact ⟨Units.map σ.toRingHom.toMonoidHom c, Units.ext (ρ.on_constants σ c.val).symm⟩)).toAdditive

instance : DistribMulAction G ρ.Classes where
  smul σ f := ρ.onClasses σ f
  one_smul x := by
    obtain ⟨f, rfl⟩ := ρ.modConstants_surjective x
    exact congrArg ρ.modConstants (one_smul G f)
  mul_smul σ τ x := by
    obtain ⟨f, rfl⟩ := ρ.modConstants_surjective x
    exact congrArg ρ.modConstants (mul_smul σ τ f)
  smul_zero σ := (ρ.onClasses σ).map_zero
  smul_add σ := (ρ.onClasses σ).map_add

theorem modConstants_equivariant (σ : G) (f : ρ.Functions) :
    ρ.modConstants (σ • f) = σ • ρ.modConstants f := rfl

instance : ContinuousSMul G ρ.Classes where
  continuous_smul := by
    rw [continuous_prod_of_discrete_right]
    intro x
    obtain ⟨f, rfl⟩ := ρ.modConstants_surjective x
    change Continuous (fun σ : G => ρ.modConstants (σ • f))
    exact (continuous_of_discreteTopology : Continuous ρ.modConstants).comp
      ((continuous_id : Continuous (id : G → G)).smul (continuous_const (y := f)))

/-- The two maps in the global Brauer row. -/
def constantHTwo : Group K →+ Connecting.hTwo G ρ.Functions :=
  Connecting.mapHTwo (ContinuousMonoidHom.id _) ρ.constants continuous_of_discreteTopology
    ρ.constants_equivariant

def principalHTwo : Connecting.hTwo G ρ.Functions →+ Connecting.hTwo G ρ.Classes :=
  Connecting.mapHTwo (ContinuousMonoidHom.id _) ρ.modConstants continuous_of_discreteTopology
    ρ.modConstants_equivariant

end FunctionFieldAction
end
end Fpt.PoonenStoll.Brauer
