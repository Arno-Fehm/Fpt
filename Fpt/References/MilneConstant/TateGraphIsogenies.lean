import Fpt.References.MilneConstant.TateGraphQuotient
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat

/-! Uniform approximation of a Tate graph from the finite isomorphism
types of its quotients. The integer `2^m` comes from one fixed quotient. -/
namespace Fpt.MilneConstant.TateGraph
open AddCommGroup
noncomputable section
local notation "R" => ℤ_[2]
variable {J E : Type*} [AddCommGroup J] [AddCommGroup E]
variable (u : T J →ₗ[R] T E)
abbrev Q (n : ℕ) := (J×E) ⧸ finiteGraph u n
def forward (n : ℕ) : J×E →+ Q u n := QuotientAddGroup.mk' _
def reverse (n : ℕ) : Q u n →+ J×E := fromQuotient _ n (finiteGraph_killed u n)

theorem forward_reverse (n : ℕ) (z : Q u n) : forward u n (reverse u n z)=(2:ℤ)^n • z := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (finiteGraph u n) z
  exact map_zsmul (forward u n) _ _

def throughQuotient {m n : ℕ} (e : Q u m ≃+ Q u n) : AddMonoid.End (J×E) :=
  (reverse u n).comp (e.toAddMonoidHom.comp (forward u m))

theorem range_throughQuotient_le {m n : ℕ} (e : Q u m ≃+ Q u n) :
    LinearMap.range (tateModule.map (ℓ:=2) (throughQuotient u e)) ≤
      LinearMap.range (tateModule.map (reverse u n)) := by
  rintro _ ⟨x,rfl⟩
  exact ⟨tateModule.map (e.toAddMonoidHom.comp (forward u m)) x,rfl⟩

/-- Every fixed multiple `2^m` of the graph lattice lies in the image of
the endomorphism obtained by going through an isomorphic quotient. -/
theorem range_throughQuotient_ge {m n : ℕ} (e : Q u m ≃+ Q u n)
    {t : T (J×E)} (h : t∈LinearMap.range (tateModule.map (reverse u n))) :
    (2:ℤ)^m • t ∈ LinearMap.range (tateModule.map (throughQuotient u e)) := by
  obtain ⟨s,rfl⟩ := h
  refine ⟨tateModule.map (reverse u m) (tateModule.map e.symm.toAddMonoidHom s),?_⟩
  apply Subtype.ext; funext i
  change reverse u n (e (forward u m (reverse u m (e.symm (s.1 i))))) = (2:ℤ)^m • reverse u n (s.1 i)
  rw [forward_reverse,map_zsmul,e.apply_symm_apply,map_zsmul]

/-- If the geometric quotient isogenies belong to finitely many isomorphism
classes over the ground field, a single denominator works for arbitrarily
deep graph lattices. `H` records which point homomorphisms are algebraic
over that field. -/
theorem uniform_graph_approximations {ι : Type*} [Finite ι] (label : ℕ → ι)
    (H : Set (AddMonoid.End (J×E)))
    (models : ∀ {m n}, label m=label n → ∃ e : Q u m ≃+ Q u n, throughQuotient u e∈H) :
    ∃ m : ℕ, ∀ N : ℕ, ∃ n ≥ N, ∃ g ∈ H,
      LinearMap.range (tateModule.map (ℓ:=2) g) ≤ LinearMap.range (tateModule.map (reverse u n)) ∧
      ∀ t : T (J×E), t∈LinearMap.range (tateModule.map (reverse u n)) →
        (2:ℤ)^m • t∈LinearMap.range (tateModule.map g) := by
  obtain ⟨i,hi⟩ := Finite.exists_infinite_fiber label
  have hinf : (label ⁻¹' ({i}:Set ι)).Infinite := Set.infinite_coe_iff.mp hi
  obtain ⟨m,hm⟩ := hinf.nonempty
  refine ⟨m,fun N => ?_⟩
  obtain ⟨n,hn,lt⟩ := not_bddAbove_iff.mp hinf.not_bddAbove N
  obtain ⟨e,he⟩ := models ((show label m=i from hm).trans (show label n=i from hn).symm)
  exact ⟨n,lt.le,throughQuotient u e,he,range_throughQuotient_le u e,fun _ h => range_throughQuotient_ge u e h⟩

/-- The finite graph is stable under every pair of Galois transformations
intertwined by the Tate map. -/
theorem finiteGraph_stable (j : J →+ J) (e : E →+ E)
    (comm : ∀ t, u (tateModule.map j t)=tateModule.map e (u t))
    (n : ℕ) {z : J×E} (hz : z∈finiteGraph u n) : (j z.1,e z.2)∈finiteGraph u n := by
  obtain ⟨t,rfl⟩ := hz
  refine ⟨tateModule.map j t,Prod.ext rfl ?_⟩
  exact congrArg (fun s : T E => s.1 n) (comm t)

end
end Fpt.MilneConstant.TateGraph
