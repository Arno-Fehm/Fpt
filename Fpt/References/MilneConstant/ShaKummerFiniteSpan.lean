import Fpt.References.MilneConstant.ShaKummerFiniteDescent

/-! Finite families of algebraic maps suffice: the integer linear
combinations needed at different torsion levels all have a common field
of definition. -/
namespace Fpt.MilneConstant.ShaTate
open AddCommGroup Fpt.CharThree Fpt.EllipticGalois Fpt.Kummer FunctionField
noncomputable section
attribute [local instance] Classical.decEq

theorem finite_points_common_stabilizer {G A I : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [AddCommGroup A] [TopologicalSpace A]
    [DiscreteTopology A] [DistribMulAction G A] [ContinuousSMul G A] [Finite I] (p : I → A) :
    ∃ (H : Subgroup G) (_ : Finite (G ⧸ H)), ∀ a ∈ AddSubgroup.closure (Set.range p),
      ∀ σ : H, σ.val • a = a := by
  let H := ⨅ i, MulAction.stabilizer G (p i)
  have hop : IsOpen (H:Set G) := by
    change IsOpen ((⨅ i, MulAction.stabilizer G (p i) : Subgroup G) : Set G)
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => stabilizer_isOpen G (p i)
  refine ⟨H, H.quotient_finite_of_isOpen hop, fun a ha σ => ?_⟩
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx; exact (Subgroup.mem_iInf.mp σ.property) i
  | zero => exact smul_zero _
  | add x y _ _ hx hy => rw [smul_add, hx, hy]
  | neg x _ hx => rw [smul_neg, hx]

variable (k : Type) {D : Type} [Field k] [CharP k 3] [Finite k] [Field D] [CharP D 3]
  [Algebra k D] [Algebra (RatFunc k) D] [IsScalarTower k (RatFunc k) D] [FunctionField k D]
  [Algebra k (SeparableClosure D)] [IsScalarTower k D (SeparableClosure D)]
local notation "E₀" => constantModel D
local notation "G" => Galois D
local notation "A" => GeometricPoints E₀

/-- A tower represented geometrically, up to a nonzero multiple, by
divisions of points from a single finitely generated subgroup of algebraic
elliptic points has trivial class in the Tate module of Sha. -/
theorem subsingleton_constantSha_of_finite_point_span
    (realization : ∀ z : tateModule 2 (cocycles G A),
      (∀ (w : AlgebraicCurve.Place k D) (n : ℕ), ∃ P,
        geometricCoboundary ((E₀).map (completionInclusion w)) P =
          (fieldLocalisation E₀ (completionInclusion w)).cocycles (z.1 n)) →
      ∃ (d : ℕ) (p : Fin d → A) (e : ℤ), e ≠ 0 ∧ ∀ n : ℕ, ∃ b : A,
        (2:ℤ)^n • b ∈ AddSubgroup.closure (Set.range p) ∧
        ∀ h : geometricSubgroup k (E:=D), e • (z.1 n).1 h.1 = h.1 • b - b) :
    Subsingleton (tateModule 2 (absoluteSha k E₀)) := by
  apply subsingleton_constantSha_tate_of_geometric_Kummer k
  apply levelwise_geometric_Kummer_of_finite_extension k
  intro z localSol
  obtain ⟨d,p,e,he,levels⟩ := realization z localSol
  obtain ⟨H,fin,fixed⟩ := finite_points_common_stabilizer («G»:=Galois D) p
  refine ⟨H,fin,e,he,fun n => ?_⟩
  obtain ⟨b,hb,hχ⟩ := levels n
  exact ⟨b,fixed _ hb,hχ⟩

end
end Fpt.MilneConstant.ShaTate
