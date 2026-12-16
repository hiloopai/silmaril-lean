module

public import Silmaril.SSA.WitnessCuts.Clients.Defs
import Silmaril.SSA.Krishnaswami.Std.HeapAlongSteps.Part1.Thms

/-! Each separated nonallocating postcondition is realized by a step
with no private names. Both scheduler replies must be covered. -/

@[expose] public section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std Nom SepAlg Silmaril.SSA.RestrictiveExits.Sequential
variable {N : Type} [DecidableEq N] [Infinite N]

omit [DecidableEq N] [Infinite N] in
private theorem cell {w : Heap N} {a : N} (e : a ∈ w.dom) : ∃ v, w.val a = some v := by
  cases h : w.val a with
  | none => exact ((w.hdom a).mp e h).elim
  | some v => exact ⟨v, rfl⟩

theorem exact_action {f : SEOp} (hf : f ≠ .alloc) (a : (model N).ty (sig.esrc f))
    {w : Heap N} {C : Family (Heap N) ((model N).ty (sig.etrg f))}
    (safe : SSA.Std.step f a w ≠ none)
    (next : ∀ O, SSA.Std.step f a w = some O → ∀ x h, Res.mk ∅ (x, h) ∈ O → h ∈ C x) :
    w ∈ action (specs N) .unit f a C := by
  cases f with
  | alloc => exact (hf rfl).elim
  | read =>
    change N at a
    cases eq : w.val a with
    | none => exact (safe (by simp [SSA.Std.step, eq])).elim
    | some v =>
      have j := join_comm (join_erase_single eq)
      refine ⟨v, (), _, _, rfl, ?_, j⟩
      rintro x _ _ ⟨eqx, rfl⟩ u h
      subst x
      rw [join_func h j]
      apply next {Res.mk ∅ (v, w)} (by simp [SSA.Std.step, eq])
      rfl
  | write =>
    obtain ⟨a, v⟩ := a
    have e : a ∈ w.dom := by by_contra h; exact safe (by simp [SSA.Std.step, h])
    obtain ⟨b, eq⟩ := cell e
    have j := join_comm (join_erase_single eq)
    have updated := Heap.join_set j (Heap.not_mem_right j (mem_dom_single a b)) v
    rw [set_single] at updated
    refine ⟨(), (), _, _, ⟨b, rfl⟩, ?_, j⟩
    rintro _ _ _ rfl _ h
    obtain rfl := join_func h updated
    apply next {Res.mk ∅ ((), w.set a v)} (by simp [SSA.Std.step, e])
    rfl
  | free =>
    change N at a
    have e : a ∈ w.dom := by by_contra h; exact safe (by simp [SSA.Std.step, h])
    obtain ⟨b, eq⟩ := cell e
    refine ⟨(), (), _, _, ⟨b, rfl⟩, ?_, join_comm (join_erase_single eq)⟩
    rintro _ _ _ rfl _ h
    obtain rfl := join_func h (join_comm (join_emp _))
    apply next {Res.mk ∅ ((), w.erase a)} (by simp [SSA.Std.step, e])
    rfl
  | ch =>
    refine ⟨(), (), emp, w, rfl, ?_, join_comm (join_emp w)⟩
    rintro x _ _ rfl _ h
    rw [join_func h (join_comm (join_emp w))]
    apply next _ rfl
    cases x <;> first | exact .inl rfl | exact .inr rfl

end SSA.WitnessCuts.Proofs
