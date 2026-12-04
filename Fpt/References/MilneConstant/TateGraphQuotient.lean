import WeilConjectures.GroupTheory.TateModuleQuotient

/-! The finite torsion graph and its quotient in Tate's construction.
On geometric points the quotient by a subgroup of the `2^n`-torsion
has a canonical isogeny back to the original group, induced by `[2^n]`.
Its integral Tate image consists exactly of the points whose coordinate
at level `n` belongs to the subgroup. -/
namespace Fpt.MilneConstant.TateGraph
open AddCommGroup
open scoped Pointwise
noncomputable section
local notation "R" => ℤ_[2]
variable {A J E : Type*} [AddCommGroup A] [AddCommGroup J] [AddCommGroup E]
abbrev T (M : Type*) [AddCommGroup M] := tateModule 2 M

/-- The reverse isogeny on points for a quotient by a subgroup killed by `2^n`. -/
def fromQuotient (H : AddSubgroup A) (n : ℕ) (killed : ∀ x∈H, (2:ℤ)^n • x=0) :
    A ⧸ H →+ A :=
  QuotientAddGroup.lift H ((2:ℤ)^n • AddMonoidHom.id A) (fun x hx => killed x hx)

theorem fromQuotient_mk (H : AddSubgroup A) (n : ℕ) (killed : ∀ x∈H, (2:ℤ)^n • x=0) (x : A) :
    fromQuotient H n killed (QuotientAddGroup.mk' H x) = (2:ℤ)^n • x := rfl

/-- Tate's lattice description, including the converse for each compatible
system of division points. No divisibility of the ambient group is needed. -/
theorem mem_range_fromQuotient_iff (H : AddSubgroup A) (n : ℕ) (killed : ∀ x∈H, (2:ℤ)^n • x=0)
    (t : T A) : t ∈ LinearMap.range (tateModule.map (fromQuotient H n killed)) ↔ t.1 n∈H := by
  let q := QuotientAddGroup.mk' H
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective H (s.1 n)
    change fromQuotient H n killed (s.1 n)∈H
    rw [← hx,fromQuotient_mk]
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q ((2:ℤ)^n • x)=0
    rw [map_zsmul]
    exact (congrArg ((2:ℤ)^n • ·) hx).trans (tateModule.pow_zsmul_coe s n)
  · intro ht
    have qzero : q (t.1 n)=0 := (QuotientAddGroup.eq_zero_iff _).mpr ht
    let s : T (A ⧸ H) := ⟨fun k => q (t.1 (n+k)), by
      constructor
      · intro k
        change (2:ℤ)^k • q (t.1 (n+k))=0
        rw [← map_zsmul]
        exact (congrArg q (tateModule.pow_zsmul_coe_add t n k)).trans qzero
      · intro k
        change (2:ℤ) • q (t.1 (n+(k+1)))=q (t.1 (n+k))
        rw [← map_zsmul,← Nat.add_assoc]
        exact congrArg q (tateModule.zsmul_coe_succ t (n+k))⟩
    refine ⟨s,Subtype.ext (funext fun k => ?_)⟩
    change (2:ℤ)^n • t.1 (n+k)=t.1 k
    rw [Nat.add_comm n k]
    exact tateModule.pow_zsmul_coe_add t k n

/-- The graph on geometric torsion points of the level-`n` reduction of a
Tate homomorphism, written as an image so no torsion basis is chosen. -/
def finiteGraph (u : T J →ₗ[R] T E) (n : ℕ) : AddSubgroup (J×E) :=
  (AddMonoidHom.prod ((AddSubgroup.torsionBy J ((2:ℤ)^n)).subtype.comp (tateModule.toTorsionBy 2 J n))
    (((AddSubgroup.torsionBy E ((2:ℤ)^n)).subtype.comp (tateModule.toTorsionBy 2 E n)).comp u.toAddMonoidHom)).range

theorem finiteGraph_killed (u : T J →ₗ[R] T E) (n : ℕ) (x : J×E) (hx : x∈finiteGraph u n) :
    (2:ℤ)^n • x=0 := by
  obtain ⟨s,rfl⟩ := hx
  exact Prod.ext (tateModule.pow_zsmul_coe s n) (tateModule.pow_zsmul_coe (u s) n)

/-- Equal first coordinates at level `n` give equal images at that level. -/
theorem map_coordinate_congr (u : T J →ₗ[R] T E) {s t : T J} {n : ℕ} (h : s.1 n=t.1 n) :
    (u s).1 n=(u t).1 n := by
  have hk : s-t∈(tateModule.toTorsionBy 2 J n).ker :=
    AddMonoidHom.mem_ker.mpr (Subtype.ext (sub_eq_zero.mpr h))
  rw [tateModule.ker_toTorsionBy] at hk
  change s-t ∈ (2:R)^n • (⊤ : Submodule R (T J)) at hk
  rw [Submodule.mem_smul_pointwise_iff_exists] at hk
  obtain ⟨d,_,hd⟩ := hk
  have hy : u s-u t∈(tateModule.toTorsionBy 2 E n).ker := by
    rw [tateModule.ker_toTorsionBy,← map_sub,← hd,map_smul]
    exact Submodule.smul_mem_pointwise_smul _ _ _ trivial
  exact sub_eq_zero.mp (congrArg Subtype.val (AddMonoidHom.mem_ker.mp hy))

theorem mem_finiteGraph_iff (u : T J →ₗ[R] T E) (n : ℕ) (x : T J) (y : E) :
    (x.1 n,y)∈finiteGraph u n ↔ (u x).1 n=y := by
  constructor
  · rintro ⟨s,hs⟩
    exact (map_coordinate_congr u (congrArg Prod.fst hs)).symm.trans (congrArg Prod.snd hs)
  · rintro rfl; exact ⟨x,rfl⟩

/-- The image in the product Tate module consists of the graph congruence
`y ≡ u(x) (mod 2^n)`. This holds for every source and target. -/
theorem mem_range_graphQuotient_iff (u : T J →ₗ[R] T E) (n : ℕ) (t : T (J×E)) :
    t ∈ LinearMap.range (tateModule.map (fromQuotient (finiteGraph u n) n (finiteGraph_killed u n))) ↔
      (u (tateModule.map (AddMonoidHom.fst J E) t)).1 n=(t.1 n).2 :=
  (mem_range_fromQuotient_iff _ _ _ t).trans
    (mem_finiteGraph_iff u n (tateModule.map (AddMonoidHom.fst J E) t) _)

end
end Fpt.MilneConstant.TateGraph
