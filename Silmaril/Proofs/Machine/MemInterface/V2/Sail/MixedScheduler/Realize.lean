module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Plan
import Silmaril.Machine.MemInterface.V2.Sail.BlockBridge.Thms

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

variable {l z : Site X} {w y : Protocol.World Nat} {o n : Rights}

private theorem observable {e : XEvent Nat} (node : Issue root l (.mem e) z)
    (ok : SchedulerRA.addressable e) : ∃ c r, Control.Observes e.thread c r e := by
  cases node with
  | mem h =>
    cases h with
    | @read i a b κ h =>
      obtain ⟨x, rfl⟩ := ok
      let t := SSA.Pool.tid root i
      obtain ⟨c, r, _, _, obs, he⟩ :=
        (BlockBridge.load_iff t x [.load t x.toNat [b]] [] _).mpr ⟨b, rfl, rfl⟩
      rw [← (List.cons.inj he).1] at obs; exact ⟨c, r, obs⟩
    | @write i a b κ h =>
      obtain ⟨x, rfl⟩ := ok
      let t := SSA.Pool.tid root i
      obtain ⟨c, r, _, _, obs, he⟩ :=
        (BlockBridge.store_iff t x b [.store t x.toNat [b]] [] _).mpr ⟨rfl, rfl⟩
      rw [← (List.cons.inj he).1] at obs; exact ⟨c, r, obs⟩

theorem prepend_local {t : Nat} (st : Local root l t z) (live : w.status t = .active)
    (tail : Scheduled root ((z, o), w) es r) : Scheduled root ((l, o), w) es r := by
  obtain ⟨zs, sched, eq⟩ := tail
  refine ⟨.silent t :: zs, .stepL ?_ sched, eq⟩
  exact ⟨⟨⟨st, rfl⟩, rfl⟩, live⟩

theorem prepend {a : Action Nat} (st : Issue root l a z) (tr : Transfer o a n)
    (ready : Ready w a y) (tail : Scheduled root ((z, n), y) es r) :
    Scheduled root ((l, o), w) (a :: es) r := by
  obtain ⟨zs, sched, eq⟩ := tail
  cases a with
  | mem e =>
    obtain ⟨live, addr, same⟩ := ready
    obtain ⟨cmd, b, obs⟩ := observable st addr
    exact ⟨.effect e.thread (.mem e) :: zs,
      .stepL ⟨⟨.inl cmd, b, ⟨e, obs, st, tr⟩, live, same, obs⟩, trivial⟩ sched,
      congrArg (List.cons _) eq⟩
  | sync t op =>
    refine ⟨.effect t (.sync t op) :: zs, .stepL ?_ sched, congrArg (List.cons _) eq⟩
    exact ⟨⟨.inr op, (), ⟨st, tr⟩, rfl, ready⟩, trivial⟩

theorem realize {xs : List (Action Nat)} (h : Execution (Issue root) l es z)
    (path : Execution Transfer o es n) (prot : Execution Ready w es y)
    (tail : Scheduled root ((z, n), y) xs r) : Scheduled root ((l, o), w) (es ++ xs) r := by
  induction h generalizing o w with
  | nil => cases path; cases prot; exact tail
  | cons st _ ih =>
    cases path with
    | cons tr more =>
      cases prot with
      | cons ok rest => exact prepend st tr ok (ih more rest tail)

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Proofs
