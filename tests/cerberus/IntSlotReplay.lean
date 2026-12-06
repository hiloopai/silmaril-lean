module

import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Thms

open Silmaril.Cerberus Core Dynamics MemoryTrace IntSlot

namespace IntSlotExample

open Mem.Concrete (IntRange)
open Mem.Concrete.InitializedInt (Holds)

private def slot : Sym := ⟨⟨[]⟩, 1, .id "slot"⟩
private def env (id addr : Int) : Env := extendEnv [(slot,.object (.pointer (.allocated id addr)))] ∅
private def typeArg : PE := .mk [] () (.val (.ctype (Mem.Concrete.intType [])))
private def ptrArg : PE := .mk [] () (.sym slot)

private def action (op : Op) : EE := .mk [] (.action (.mk .pos (.mk .unknown () (match op with
  | .read => .load typeArg ptrArg .na
  | .write z _ => .store false typeArg ptrArg (.mk [] () (.val (.loaded (.specified (.integer z))))) .na))))

private def discard (op : Op) : Pattern Sym := .mk [] (.base (none, match op with
  | .read => .loaded .integer
  | .write .. => .unit))

private def body : List Op → EE
  | [] => Interleave.literal [] [] .unit
  | op :: ops => .mk [] (.sseq (discard op) (.mk [] (.bound (action op))) (body ops))

private def entry (id addr : Int) (ops : List Op) : Cursor := ⟨.effectExpr (body ops) (env id addr), []⟩

private def plain : Control → Bool
  | .raise _ | .jumping .. => false
  | _ => true

private theorem plain_sound (c : Control) (h : plain c = true) : Interleave.Plain c := by
  cases c <;> simp_all [plain, Interleave.Plain]

/-- A tiny test-only driver for silent `.next` requests. A memory effect,
choice, jump or raise makes the check fail, rather than getting erased. -/
private def nexts (file : Program) (labels : Labels) (m : Mem.Concrete.State) :
    Nat → Cursor → Option Cursor
  | 0, a => some a
  | n+1, a => match requestAux file labels m a.control a.stack false with
    | .next c k => if plain c then nexts file labels m n ⟨c,k⟩ else none
    | _ => none

private theorem nexts_sound {file : Program} {labels : Labels} {m : Mem.Concrete.State}
    {n : Nat} {a b : Cursor} (h : nexts file labels m n a = some b) :
    Local file labels false (a.at m) [] (b.at m) := by
  induction n generalizing a with
  | zero => cases h; exact .refl
  | succ n ih =>
    cases a with
    | mk c k =>
      unfold nexts at h
      split at h
      · rename_i c' k' eq
        split at h
        · rename_i hp
          exact .head (ev := none) (.next eq (plain_sound c' hp)) (ih h)
        · contradiction
      · contradiction

private def segment (file : Program) (labels : Labels) (id addr : Int) (op : Op) (ops : List Op) :
    Segment file labels id addr op (entry id addr (op :: ops)) (entry id addr ops) where
  ann := []
  stack := [.bound, .strongBind (discard op) (body ops) (env id addr)]
  enter old m h := by
    refine ⟨m, ?_, ⟨h.live,rfl,fun _ _ => rfl⟩⟩
    cases op
    · apply nexts_sound (n := 7)
      simp [nexts, entry, body, action, plain, requestAux.eq_def, awaitsScheduling, arguments, Op.ready,
        typeArg, ptrArg, env, extendEnv, Map.lookup, Map.insert, runtimeValue]
    · apply nexts_sound (n := 9)
      simp [nexts, entry, body, action, plain, requestAux.eq_def, awaitsScheduling, arguments, Op.ready,
        typeArg, ptrArg, env, extendEnv, Map.lookup, Map.insert, runtimeValue, runtimeLoaded, runtimeObject]
  leave old m h := by
    refine ⟨m, ?_, ⟨h.live,rfl,fun _ _ => rfl⟩⟩
    cases op
    all_goals
      apply nexts_sound (n := 2)
      simp [nexts, entry, Op.returned, discard, plain, requestAux.eq_def, awaitsScheduling, matchPattern, extendEnv]

private theorem plan (file : Program) (labels : Labels) (id addr : Int) (ops : List Op) :
    Plan file labels id addr (entry id addr ops) ops (entry id addr []) := by
  induction ops with
  | nil => exact .nil _
  | cons op ops ih => exact .cons (segment file labels id addr op ops) ih

private def ops : List Op :=
  [.read, .write (-4) (by unfold IntRange; decide), .read, .read, .write 29 (by unfold IntRange; decide), .read]

/-- A real continuous Raw strong sequence, not a list of unrelated runs.
The two typed stores overwrite the one linked pointer, including a negative value. -/
example (file : Program) (labels : Labels) (id addr : Int) (m : Mem.Concrete.State)
    (h : Holds m id addr 8) :
    ∃ m', Replay file labels id addr ((entry id addr ops).at m) 8 ops [8,-4,-4,29]
      ((entry id addr []).at m') 29 ∧
      Run file labels ((entry id addr ops).at m) ["Load","Store","Load","Load","Store","Load"]
        ((entry id addr []).at m') ∧ Holds m' id addr 29 :=
  replay (plan file labels id addr ops) h

end IntSlotExample
