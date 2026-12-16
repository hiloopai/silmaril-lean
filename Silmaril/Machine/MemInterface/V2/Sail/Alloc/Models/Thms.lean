module

public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Models.Defs
public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Extension.Thms

/-! # Executable witnesses, policy simulations and concurrency guards -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Alloc

open CategoryTheory

variable {I : Interface.{0, 0}} {T E S : Type} {p q : Policy}

theorem Policy.Narrower.allows (h : p.Narrower q) {n : Nat} {c : Choice}
    (hc : p.Allows n c) : q.Allows n c :=
  ⟨hc.1.imp_right fun ok => ⟨ok.1.trans h.2.1, Nat.dvd_trans h.1 ok.2⟩,
    hc.2.trans h.2.2⟩

theorem run_eq_step {s : Heap} {op : Op} {c : Choice} (hc : p.Allows op.request c) :
    run p s c op = step s c op := by simp [run, Policy.select, hc]

theorem choices_iff (p : Policy) (s : Heap) (op : Op) (P : Result op.Value → Prop) :
    (∃ c, p.Allows op.request c ∧ P (step s c op)) ↔ ∃ c, P (run p s c op) := by
  constructor
  · rintro ⟨c, hc, h⟩; exact ⟨c, by rw [run_eq_step hc]; exact h⟩
  · rintro ⟨c, h⟩; exact ⟨_, select_allows p op.request c, h⟩

theorem handler_iff (p : Policy) (get : S → Heap) (put : S → Heap → S)
    (ready : T → Op → S → Prop) (t : T) (op : Op) (r : api.Reply op)
    (e : Event T) (s u : S) :
    handler p get put ready t op r e s u ↔ ready t op s ∧ e = (t, ⟨op, r⟩) ∧
      ∃ c, r = (run p (get s) c op).1 ∧ u = put s (run p (get s) c op).2 :=
  and_congr_right fun _ => and_congr_right fun _ =>
    choices_iff p (get s) op (fun out => r = out.1 ∧ u = put s out.2)

/-- A smaller set of permitted layouts and reports simulates into the
larger model with identical states, offers, replies and events. -/
def refinePolicy (h : p.Narrower q) (M : Extension.Model I T E)
    (get : M.State → Heap) (put : M.State → Heap → M.State)
    (ready : T → Op → M.State → Prop) :
    attach p M get put ready ⟶ attach q M get put ready where
  base := 𝟙 M
  extra := by
    rintro t op r e s u ⟨hg, he, c, hc, hr⟩
    exact ⟨hg, he, c, h.allows hc, hr⟩

def sqliteToGeneric (T : Type) : heapModel .sqlite T ⟶ heapModel .generic T :=
  refinePolicy (by unfold Policy.Narrower; decide) _ _ _ _

def pinnedToSQLite (T : Type) : heapModel .pinned T ⟶ heapModel .sqlite T :=
  refinePolicy (by unfold Policy.Narrower; decide) _ _ _ _

def eightToFour (T : Type) : heapModel .sqlite T ⟶ heapModel .aligned4 T :=
  refinePolicy (by unfold Policy.Narrower; decide) _ _ _ _

theorem forget_heap (p : Policy) (T : Type) :
    (forget memory T (Record memory T)).obj (heapModel p T) = checked p.unwritten T := rfl

theorem forget_array (p : Policy) (T : Type) :
    (forgetCalloc _ T _).obj (arrayModel p T) = combined (heapModel p T) := rfl

theorem locked_preserves [DecidableEq T] {k : Nat} {ticket : T → V2.X86.x86Interface.Cmd → Ref}
    {t : T} {op : Op} {r : api.Reply op} {e : Event T} {s u : Locked T}
    (h : (lockedSC p k ticket).extra t op r e s u) :
    owns k t s ∧ u.1.2 = s.1.2 ∧ s.2.SafeAfter u.2 := by
  obtain ⟨hg, _, c, _, _, rfl⟩ := h
  exact ⟨hg, rfl, step_safe (getLocked s) c op⟩

theorem dead_unauthorized {k : Nat} {t : T} {s : Locked T} {r : Ref} {m : Mode}
    {addr width : Nat} (hd : s.2.Dead r.generation) :
    ¬ authorized k t s r m addr width := by
  rintro ⟨_, _, b, h⟩
  rw [dead_check (getLocked s) r m width hd] at h
  contradiction

end Silmaril.Machine.MemInterface.V2.Sail.Alloc
