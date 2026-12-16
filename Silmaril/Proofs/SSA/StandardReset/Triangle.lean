module

public import Silmaril.Proofs.SSA.StandardReset.Obstruction
public import Silmaril.SSA.AddressSimulation.Endpoints.Thms

/-! Three incompatible alternatives in the original finite-map heap. -/

@[expose] public noncomputable section
namespace SSA.StandardReset
open Ref Nom SepAlg ResetSimulation Silmaril.SSA.FixIgnores

namespace Proofs

private theorem dst (a b) : (edge a b).val b = some (.num 1) := by
  simp [edge,Heap.set_val]

private theorem src {a b} (h : a ≠ b) : (edge a b).val a = some (.num 0) := by
  simp [edge,Heap.set_val,Heap.single_val,h]

private theorem conflict {a b c h g w} (k : b ≠ c)
    (j : Join h (edge a b) w) (l : Join g (edge b c) w) : False := by
  cases (Heap.join_val (join_comm j) (dst a b)).symm.trans (Heap.join_val (join_comm l) (src k))

theorem precise : Silmaril.SSA.FixIgnores.Precise triangle := by
  apply (precise_iff _).mpr
  rintro ⟨⟨⟨⟨_,a⟩,b⟩,c⟩,_⟩ p q u v w ⟨x,y,z,hp⟩ ⟨_,_,_,hq⟩ j k
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl
  all_goals first | rfl | exact (conflict (by assumption) j k).elim | exact (conflict (by assumption) k j).elim

private theorem avoids {n a b} (ha : n ≠ a) (hb : n ≠ b) : n ∉ supp (𝔸 := ℕ) (edge a b) := by
  intro h
  have k := Heap.supp_set_subset _ _ _ h
  simp [Heap.supp_single,Val.supp_num,ha,hb] at k

private theorem nonempty (a b) : edge a b ≠ emp := by
  intro e
  have h := dst a b
  rw [e] at h
  cases h

theorem spread {a b c} (x : a ≠ b) (y : b ≠ c) (z : c ≠ a) : Spread (cycle a b c) := by
  have h1 : edge a b ∈ cycle a b c := ⟨x,y,z,.inl rfl⟩
  have h2 : edge b c ∈ cycle a b c := ⟨x,y,z,.inr (.inl rfl)⟩
  have h3 : edge c a ∈ cycle a b c := ⟨x,y,z,.inr (.inr rfl)⟩
  constructor
  · intro s
    have e := s h1 h2
    cases (dst a b).symm.trans (e ▸ src y)
  · intro n
    by_cases h : n = a
    · subst n
      exact ⟨_,h2,nonempty b c,avoids x z.symm⟩
    by_cases h' : n = b
    · subst n
      exact ⟨_,h3,nonempty c a,avoids y x.symm⟩
    exact ⟨_,h1,nonempty a b,avoids h h'⟩

theorem inhabited : edge 0 1 ∈ M.at sample .unit :=
  ⟨emp,edge 0 1,rfl,⟨by decide,by decide,by decide,.inl rfl⟩,join_comm (join_emp _)⟩

theorem typed_drop : Der sg E (.lab .part K drop M) :=
  AddressSimulation.remove_typed (BaseStructure.heapSubst ℕ) precise Std.supp_punit Der.stoup

theorem triangle_fails : ¬ Der sg E (.eqLab K (hv triangle drop) drop M) :=
  not_removal (γ := sample) (x := .unit) precise (spread (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)) inhabited

end Proofs
end SSA.StandardReset
