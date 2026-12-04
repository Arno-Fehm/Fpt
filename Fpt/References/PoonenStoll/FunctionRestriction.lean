import Fpt.References.PoonenStoll.TorsorFunctions

/-! A semilinear map from the global function field to a local
trivialization induces the required map on continuous H². Its compatibility
with constant Brauer classes follows on cocycle representatives. -/

namespace Fpt.PoonenStoll.Brauer
noncomputable section
variable {K L F M : Type*} [Field K] [Field L] [Field F] [Field M]
  [Algebra (SeparableClosure K) F] [Algebra (SeparableClosure L) M]
  [Algebra K L] [Algebra K (SeparableClosure L)] [IsScalarTower K L (SeparableClosure L)]
  (j : SeparableClosure K →ₐ[K] SeparableClosure L)
  (ρ : FunctionFieldAction K F) (η : FunctionFieldAction L M)

/-- Map of rational functions in two trivializations, preserving the
specified embedding of geometric constants and the descent actions. -/
structure FunctionTransport where
  fieldMap : F →+* M
  on_constants (c : SeparableClosure K) : fieldMap (algebraMap (SeparableClosure K) F c) =
    algebraMap (SeparableClosure L) M (j c)
  equivariant (σ : Gal(SeparableClosure L/L)) (f : F) :
    fieldMap (ρ.act (restrictAut j σ) f) = η.act σ (fieldMap f)

namespace FunctionTransport
variable {j ρ η} (t : FunctionTransport j ρ η)

def onFunctions : ρ.Functions →+ η.Functions := (Units.map t.fieldMap.toMonoidHom).toAdditive

theorem onFunctions_equivariant (σ : Gal(SeparableClosure L/L)) (f : ρ.Functions) :
    t.onFunctions (restrictAut j σ • f) = σ • t.onFunctions f :=
  congrArg Additive.ofMul (Units.ext (t.equivariant σ f.toMul.val))

theorem onFunctions_constant (c : Scalars K) :
    η.constants (mapScalars j c) = t.onFunctions (ρ.constants c) :=
  congrArg Additive.ofMul (Units.ext (t.on_constants c.toMul.val).symm)

/-- Restriction of Brauer classes on a torsor's function field. -/
def onHTwo : Connecting.hTwo Gal(SeparableClosure K/K) ρ.Functions →+
    Connecting.hTwo Gal(SeparableClosure L/L) η.Functions :=
  Connecting.mapHTwo (restrictAut j) t.onFunctions continuous_of_discreteTopology
    t.onFunctions_equivariant

theorem onHTwo_constant (c : Group K) :
    η.constantHTwo (restrictionWith j c) = t.onHTwo (ρ.constantHTwo c) := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective
    (Connecting.differential : C(Gal(SeparableClosure K/K),Scalars K) →+
      Connecting.twoCocycles Gal(SeparableClosure K/K) (Scalars K)).range c
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  exact ContinuousMap.ext fun s => t.onFunctions_constant (z.val (restrictAut j s.1, restrictAut j s.2))

end FunctionTransport

section Along
omit [Algebra K L] [Algebra K (SeparableClosure L)] [IsScalarTower K L (SeparableClosure L)]
variable (ι : K →+* L)

/-- Use the same embedding of separable closures as `Brauer.restriction`. -/
def FunctionTransportAlong (ρ : FunctionFieldAction K F) (η : FunctionFieldAction L M) :=
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  letI : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  FunctionTransport (IsSepClosed.lift : SeparableClosure K →ₐ[K] SeparableClosure L) ρ η

namespace FunctionTransportAlong
variable {ι ρ η} (t : FunctionTransportAlong ι ρ η)

def onHTwo : Connecting.hTwo Gal(SeparableClosure K/K) ρ.Functions →+
    Connecting.hTwo Gal(SeparableClosure L/L) η.Functions := by
  letI := ι.toAlgebra
  letI : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  letI : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  exact FunctionTransport.onHTwo (j := IsSepClosed.lift) t

theorem onHTwo_constant (c : Group K) :
    η.constantHTwo (restriction ι c) = onHTwo t (ρ.constantHTwo c) := by
  let := ι.toAlgebra
  let : Algebra K (SeparableClosure L) := ((algebraMap L (SeparableClosure L)).comp ι).toAlgebra
  let : IsScalarTower K L (SeparableClosure L) := IsScalarTower.of_algebraMap_eq' rfl
  exact FunctionTransport.onHTwo_constant (j := IsSepClosed.lift) t c

end FunctionTransportAlong
end Along
end
end Fpt.PoonenStoll.Brauer
