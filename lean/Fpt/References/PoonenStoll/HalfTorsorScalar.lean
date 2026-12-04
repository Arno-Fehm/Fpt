import Fpt.References.PoonenStoll.HalfTorsorDiagonal

/-! A cocycle of principal divisors on the half-torsor lifts to a
function cochain whose differential is an actual scalar cocycle. -/

namespace Fpt.PoonenStoll.HomogeneousSpace
open Fpt.Kummer Fpt.EllipticGalois Connecting
noncomputable section
attribute [local instance] Classical.decEq
set_option maxHeartbeats 900000

variable {K : Type} [Field K] (W : WeierstrassCurve K)
local notation "Ks" => SeparableClosure K
local notation "G" => Gal(Ks/K)
local notation "A" => Points W Ks
variable {z : cocycles (Gal(SeparableClosure K/K)) (Points W (SeparableClosure K))}
variable (t : TorsorCoordinates W z)

/-- Every principal divisor cocycle gives a scalar connecting cocycle, with
its chosen function lifts and equality retained at cochain level. -/
theorem exists_scalar_differential
    (D : cocycles G (Divisor.degreeZero z)) (principal : ∀ g, Divisor.abelMap z (D.val g) = 0) :
    ∃ (f : C(G, t.functions.Functions)) (u : twoCocycles G (Brauer.Scalars K)),
      (∀ g, t.functions.modConstants (f g) = divisorFunction W z t.functions ⟨D.val g, principal g⟩) ∧
      ∀ g h, t.functions.constants (u.val (g, h)) = (differential f).val (g, h) := by
  let d (g : G) : (Divisor.abelMap z).ker := ⟨D.val g, principal g⟩
  let c := divisorFunction W z t.functions
  let ρ := t.functions
  let lift (D : Divisor.degreeZero z) : ρ.Functions :=
    if h : Divisor.abelMap z D = 0 then (ρ.modConstants_surjective (c ⟨D, h⟩)).choose else 0
  let f : C(G, ρ.Functions) := ⟨fun g => lift (D.val g),
    (continuous_of_discreteTopology : Continuous lift).comp D.property.1⟩
  have f_class (g : G) : ρ.modConstants (f g) = c (d g) := by
    change ρ.modConstants (lift (D.val g)) = _
    rw [show lift (D.val g) = (ρ.modConstants_surjective (c (d g))).choose from dite_eq_left (principal g)]
    exact (ρ.modConstants_surjective (c (d g))).choose_spec
  have hd (g h : G) : ρ.modConstants ((differential f).val (g, h)) = 0 := by
    change ρ.modConstants (f g + g • f h - f (g * h)) = 0
    rw [map_sub, map_add, ρ.modConstants_equivariant, f_class, f_class, f_class,
      ← t.on_principal, ← map_add]
    exact sub_eq_zero.mpr (congrArg c (Subtype.ext (D.property.2 g h).symm))
  let i : Brauer.Scalars K →+ ρ.modConstants.ker :=
    ρ.constants.codRestrict _ (fun x => by
      rw [← ρ.constants_exact]
      exact ⟨x, rfl⟩)
  let e : Brauer.Scalars K ≃+ ρ.modConstants.ker := AddEquiv.ofBijective i
    ⟨fun _ _ h => ρ.constants_injective (congrArg Subtype.val h), fun x => by
      have hx : x.val ∈ ρ.constants.range :=
        (congrArg (fun s : AddSubgroup ρ.Functions => x.val ∈ s) ρ.constants_exact).mpr x.property
      obtain ⟨a, ha⟩ := hx
      exact ⟨a, Subtype.ext ha⟩⟩
  have e_eq (g : G) (x : ρ.modConstants.ker) :
      e.symm (kernelSmul ρ.modConstants ρ.modConstants_equivariant g x) = g • e.symm x := by
    have x_eq : ρ.constants (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    apply e.injective
    rw [AddEquiv.apply_symm_apply]
    apply Subtype.ext
    change g • x.val = ρ.constants (g • e.symm x)
    rw [ρ.constants_equivariant, x_eq]
  let u := mapKernelCocycles ρ.modConstants ρ.modConstants_equivariant e.symm.toAddMonoidHom
    continuous_of_discreteTopology e_eq ⟨differential f, hd⟩
  refine ⟨f, u, f_class, ?_⟩
  intro g h
  exact congrArg Subtype.val (e.apply_symm_apply ⟨(differential f).val (g,h), hd g h⟩)

end
end Fpt.PoonenStoll.HomogeneousSpace
