module

public import Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Defs

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
open Silmaril.X86.MemoryModel.Tso
open LifetimeOwnership (Event)
open _root_.SSA.RAV (RPoolStep RPoolExits)

variable {X : Type} [SSA.Nom.Nominal Nat X]

private theorem prepend {σ τ : Pool X} {s z : Data} {e : Event} {es : List Event} {u : Config X}
    (node : Request σ e τ) (answer : Reply s e z)
    (tail : Execution Step ((τ, z.views), z.mem) (binders es) u) :
    Execution Step ((σ, s.views), s.mem) (binders (e :: es)) u := by
  cases node with
  | finish => subst z; exact tail
  | join h ready =>
    subst z
    refine .cons ?_ tail
    exact RPoolStep.join h ready
  | fork h _ fresh =>
    obtain ⟨v, m, rfl⟩ := answer
    refine .cons ?_ tail
    exact RPoolStep.fork h fresh v m
  | alloc h fresh =>
    obtain ⟨v, V, step, hz⟩ := answer
    rw [hz] at tail
    refine .cons ?_ tail
    exact RPoolStep.base h step (Finset.disjoint_singleton_left.mpr fresh)
      (Finset.disjoint_singleton_left.mpr v)
  | read h | write h | free h =>
    obtain ⟨V, step, hz⟩ := answer
    rw [hz] at tail
    refine .cons ?_ tail
    exact RPoolStep.base h step (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)

theorem project {σ τ : Pool X} {s z : Data} {es : List Event} (run : Runs σ s es τ z) :
    Execution Step ((σ, s.views), s.mem) (binders es) ((τ, z.views), z.mem) := by
  obtain ⟨cmd, ans⟩ := run
  induction cmd generalizing s with
  | nil => cases ans; exact .nil _
  | cons node tail ih =>
    cases ans with
    | cons rep rest => exact prepend node rep (ih rest)

theorem exits {p q : Config X} {bs : List (Finset Nat)} {x : X}
    (run : Execution Step p bs q) (done : q.1.1.Done x) :
    RPoolExits (SSA.RAV.mach Nat) p.1 p.2 (bs.foldr (· ∪ ·) ∅) x q.2 := by
  induction run with
  | nil => exact .done done
  | cons h _ ih => exact .step h (ih done)

theorem binder_union (es : List Event) :
    (binders es).foldr (· ∪ ·) ∅ = (es.filterMap Event.binder).toFinset := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have next : (binders (e :: es)).foldr (· ∪ ·) ∅ =
        e.binder.toList.toFinset ∪ (binders es).foldr (· ∪ ·) ∅ := by
      cases e with
      | sync _ op => cases op <;> first | rfl | exact (Finset.empty_union _).symm
      | _ => rfl
    rw [next, ih, List.filterMap_cons]
    cases e.binder <;> simp

end Silmaril.Machine.MemInterface.V2.Sail.RAVLifetime.Proofs
