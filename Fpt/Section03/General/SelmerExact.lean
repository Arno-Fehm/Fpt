import Fpt.Section03.General.Kummer

/-! Section 3.1, the descent exact sequence. The local two-torsion
conditions and the Tate–Shafarevich group are formed from the respective
restriction maps. The cokernel is the locally trivial classes killed by two. -/
namespace Fpt.Kummer
noncomputable section

variable {A Z I : Type*} [AddCommGroup A] [AddCommGroup Z] (d : A →+ Z)
  {A' Z' : I → Type*} [∀ v, AddCommGroup (A' v)] [∀ v, AddCommGroup (Z' v)]
  (d' : ∀ v, A' v →+ Z' v)
  (res : ∀ v, HOne d →+ HOne (d' v)) (resTwo : ∀ v, HOneTwo d →+ HOneTwo (d' v))

def sha : AddSubgroup (HOne d) := ⨅ v, (res v).ker

def selmer (localDouble : ∀ v, Function.Surjective (nsmulAddMonoidHom (α := A' v) 2)) :
    AddSubgroup (HOneTwo d) := ⨅ v, ((delta (d' v) (localDouble v)).range).comap (resTwo v)

abbrev ShaTwo := sha d d' res ⊓ torsionTwo (HOne d)

variable (twice : Function.Surjective (nsmulAddMonoidHom (α := A) 2))
  (localDouble : ∀ v, Function.Surjective (nsmulAddMonoidHom (α := A' v) 2))
  (comm : ∀ v x, forget (d' v) (resTwo v x) = res v (forget d x))

include comm in
theorem mem_selmer_iff (x : HOneTwo d) :
    x ∈ selmer d d' resTwo localDouble ↔ forget d x ∈ sha d d' res := by
  simp only [selmer,sha,AddSubgroup.mem_iInf,AddSubgroup.mem_comap]
  apply forall_congr'
  intro v
  rw [delta_range]
  change forget (d' v) (resTwo v x) = 0 ↔ res v (forget d x) = 0
  rw [comm]

/-- The map from a Selmer class to its locally trivial torsor class. -/
def obstruction : selmer d d' resTwo localDouble →+ ShaTwo d d' res :=
  ((forget d).comp (selmer d d' resTwo localDouble).subtype).codRestrict _ (fun x =>
    ⟨(mem_selmer_iff d d' res resTwo localDouble comm x).mp x.property,
      forget_range d twice ▸ (show forget d x.val ∈ (forget d).range from ⟨x.val,rfl⟩)⟩)

/-- The left-hand Kummer injection, with its image in the Selmer group. -/
def selmerDelta : modTwo d.ker →+ selmer d d' resTwo localDouble :=
  (delta d twice).codRestrict _ (fun x => by
    apply (mem_selmer_iff d d' res resTwo localDouble comm _).mpr
    have e : forget d (delta d twice x) = 0 := by
      apply AddMonoidHom.mem_ker.mp
      rw [←delta_range d twice]
      exact ⟨x,rfl⟩
    rw [e]
    exact (sha d d' res).zero_mem)

theorem descent_exact :
    Function.Injective (selmerDelta d d' res resTwo twice localDouble comm) ∧
    (selmerDelta d d' res resTwo twice localDouble comm).range =
      (obstruction d d' res resTwo twice localDouble comm).ker ∧
    Function.Surjective (obstruction d d' res resTwo twice localDouble comm) := by
  constructor
  · intro x y e
    apply delta_injective d twice
    exact congrArg (fun a : selmer d d' resTwo localDouble => a.val) e
  constructor
  · ext x
    change (∃ a, _ = x) ↔ _ = 0
    constructor
    · rintro ⟨a,rfl⟩
      apply Subtype.ext
      change forget d (delta d twice a) = 0
      exact AddMonoidHom.mem_ker.mp ((delta_range d twice) ▸ (show delta d twice a ∈ (delta d twice).range from ⟨a,rfl⟩))
    · intro hx
      have h : x.val ∈ (forget d).ker := congrArg Subtype.val hx
      rw [←delta_range d twice] at h
      obtain ⟨a,ha⟩ := h
      exact ⟨a,Subtype.ext ha⟩
  · intro z
    have h := z.property.2
    rw [←forget_range d twice] at h
    obtain ⟨x,hx⟩ := h
    have hz : x ∈ selmer d d' resTwo localDouble :=
      (mem_selmer_iff d d' res resTwo localDouble comm x).mpr (by rw [hx]; exact z.property.1)
    exact ⟨⟨x,hz⟩,Subtype.ext hx⟩

end
end Fpt.Kummer
