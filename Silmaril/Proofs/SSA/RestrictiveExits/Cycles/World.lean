module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Iteration

/-! Exact matching of fresh outcomes using intervals with infinite slack. -/

@[expose] public section
namespace SSA.HeapTest

open Nom

variable {𝔸 X : Type}

private theorem divide {S : Set 𝔸} (h : S.Infinite) :
    ∃ A ⊆ S, A.Infinite ∧ (S \ A).Infinite := by
  let _ := h.to_subtype
  let f := Infinite.natEmbedding S
  let g := fun n => (f n).val
  have inj : Function.Injective g := Subtype.val_injective.comp f.injective
  have hi (i : ℕ) : (Set.range (fun n => g (2*n+i))).Infinite :=
    Set.infinite_range_of_injective (fun _ _ e => by have := inj e; omega)
  refine ⟨_, ?_, hi 0, (hi 1).mono ?_⟩
  · rintro _ ⟨n, rfl⟩; exact (f _).property
  · rintro _ ⟨n, rfl⟩
    refine ⟨(f _).property, ?_⟩
    rintro ⟨k, e⟩
    have := inj e
    omega

structure World (𝔸 : Type) where
  names : Set 𝔸
  within : names.Infinite
  outside : namesᶜ.Infinite

namespace World
variable {D E F : World 𝔸}

def Knows [DecidableEq 𝔸] [Infinite 𝔸] (D : World 𝔸) [Nominal 𝔸 X] (x : X) : Prop := ↑(supp (𝔸 := 𝔸) x) ⊆ D.names

/-- An interval with infinitely many new names can be split around any two
disjoint finite sets, in either order. -/
def Grows (D E : World 𝔸) : Prop := D.names ⊆ E.names ∧ (E.names \ D.names).Infinite

def Binds (D E : World 𝔸) (B : Finset 𝔸) : Prop := ↑B ⊆ E.names \ D.names

theorem initial [Infinite 𝔸] : Nonempty (World 𝔸) := by
  obtain ⟨A, _, h, j⟩ := divide (𝔸 := 𝔸) Set.infinite_univ
  exact ⟨⟨A, h, j.mono (show Set.univ \ A ⊆ _ from fun _ k => k.2)⟩⟩

theorem next (D : World 𝔸) : ∃ E, Grows D E := by
  obtain ⟨A, i, h, j⟩ := divide D.outside
  refine ⟨⟨D.names ∪ A, D.within.mono Set.subset_union_left, j.mono ?_⟩,
    Set.subset_union_left, h.mono ?_⟩
  · exact fun _ k a => a.elim k.1 k.2
  · exact fun _ k => ⟨.inr k, i k⟩

theorem Grows.trans (i : Grows D E) (j : Grows E F) : Grows D F :=
  ⟨i.1.trans j.1, i.2.mono (show E.names \ D.names ⊆ _ from fun _ k => ⟨j.1 k.1, k.2⟩)⟩

theorem Grows.split [DecidableEq 𝔸] (i : Grows D F) {B C : Finset 𝔸}
    (h : Binds D F B) (j : Binds D F C) (d : Disjoint B C) :
    ∃ E, Grows D E ∧ Grows E F ∧ Binds D E B ∧ Binds E F C := by
  obtain ⟨A, ha, inf, rest⟩ := divide (i.2.sdiff (B ∪ C).finite_toSet)
  let U := D.names ∪ (B : Set 𝔸) ∪ A
  have lo : D.names ⊆ U := fun _ k => .inl (.inl k)
  have hi : U ⊆ F.names := by
    rintro _ ((k|k)|k)
    · exact i.1 k
    · exact (h k).1
    · exact (ha k).1.1
  let E : World 𝔸 := ⟨U, D.within.mono lo, F.outside.mono (Set.compl_subset_compl.mpr hi)⟩
  refine ⟨E, ⟨lo, inf.mono (fun _ k => ⟨.inr k, (ha k).1.2⟩)⟩, ⟨hi, rest.mono ?_⟩,
    fun _ k => ⟨.inl (.inr k), (h k).2⟩, ?_⟩
  · rintro _ ⟨⟨⟨k, l⟩, m⟩, n⟩
    exact ⟨k, fun u => u.elim (fun v => v.elim l (fun b => m (Finset.mem_union_left _ b))) n⟩
  · intro x k
    refine ⟨(j k).1, ?_⟩
    rintro ((a|a)|a)
    · exact (j k).2 a
    · exact Finset.disjoint_left.mp d a k
    · exact (ha a).2 (Finset.mem_union_right _ k)

@[simp] theorem empty : Binds D E ∅ := by simp [Binds]

theorem split [DecidableEq 𝔸] (i : Grows D F) : ∃ E, Grows D E ∧ Grows E F := by
  obtain ⟨E, h, j, _⟩ := i.split empty empty (by simp)
  exact ⟨E, h, j⟩

theorem Knows.up [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] {x : X} (h : D.Knows x) (i : D.Grows E) : E.Knows x :=
  h.trans i.1

end World
end SSA.HeapTest
