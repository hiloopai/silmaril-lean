module

public import Silmaril.Calculi.Forth.Variants.Defs
public import Silmaril.Calculi.Forth.Effects.Models
public import Std.Data.HashMap.Basic

/-! # Forth with indexed code blocks and saved program counters -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants.Indexed

variable {A N P W : Type}

abbrev Block (A N P : Type) := Array (Word A N P)
abbrev Table (A N P : Type) := N → Option (Block A N P)

/-- A sparse, reusable index. Earlier bindings take precedence. -/
def index (entries : List (Nat × Code A Nat P)) : Std.HashMap Nat (Block A Nat P) :=
  entries.foldr (fun (n, ws) t => t.insert n ws.toArray) ∅

structure Image (A P : Type) where
  entries : Std.HashMap Nat (Block A Nat P)
  main : Block A Nat P

def compile (p : Program A P) : Image A P := ⟨index p.entries, p.main.toArray⟩

def Image.dict (im : Image A P) : Table A Nat P := fun n => im.entries[n]?

structure Cursor (A N P : Type) where
  block : Block A N P
  pc : Nat := 0
  deriving Repr, DecidableEq

def Cursor.next (k : Cursor A N P) : Cursor A N P := ⟨k.block, k.pc + 1⟩

/-- Past the end is equivalent to the empty buffer. Used for observation only. -/
def Cursor.view (k : Cursor A N P) : Code A N P := k.block.toList.drop k.pc

structure Config (A N P W : Type) where
  current : Cursor A N P
  store : Effects.Store A W
  saved : List (Cursor A N P)
  deriving Repr, DecidableEq

def Config.view (c : Config A N P W) : Effects.Config A N P W :=
  ⟨⟨c.current.view, c.store.stack, c.saved.map Cursor.view⟩, c.store.world⟩

def Config.load (c : Effects.Config A N P W) : Config A N P W :=
  ⟨⟨c.state.code.toArray, 0⟩, c.store, c.state.kont.map fun ws => ⟨ws.toArray, 0⟩⟩

def Image.start (im : Image A P) (st : Effects.Store A W) : Config A Nat P W :=
  ⟨⟨im.main, 0⟩, st, []⟩

abbrev Result (A N P W : Type) := Effects.Reply A W ⊕ Config A N P W

def view : Result A N P W → Effects.Result A N P W := Sum.map id Config.view

universe v
variable {m : Type → Type v} [Monad m]

/-- One indexed fetch, return or halt. The branch trampoline keeps the
source step count, including a later call that can fail lookup. -/
def stepM (dict : Table A N P) (test : A → Bool) (h : Effects.HandlerM m A P W)
    (c : Config A N P W) : m (Result A N P W) :=
  let ⟨k, st, ks⟩ := c
  match k.block[k.pc]? with
  | none =>
    match ks with
    | [] => pure (.inl (.ok st))
    | ret :: rest => pure (.inr ⟨ret, st, rest⟩)
  | some (.lit a) => pure (.inr ⟨k.next, ⟨a :: st.stack, st.world⟩, ks⟩)
  | some (.call n) =>
    match dict n with
    | none => pure (.inl (.error .unknown st))
    | some body => pure (.inr ⟨⟨body, 0⟩, st, k.next :: ks⟩)
  | some (.prim op) => h op st >>= fun
    | .ok st' => pure (.inr ⟨k.next, st', ks⟩)
    | .error e st' => pure (.inl (.error e st'))
  | some (.branch y n) =>
    match st.stack with
    | [] => pure (.inl (.error .underflow st))
    | a :: s =>
      let target := if test a then y else n
      pure (.inr ⟨⟨#[.call target], 0⟩, ⟨s, st.world⟩, k.next :: ks⟩)

/-- No decoding of array suffixes during execution. Fuel exhaustion
returns all cursors, ready to resume on the same image. -/
def runM (dict : Table A N P) (test : A → Bool) (h : Effects.HandlerM m A P W) :
    Nat → Config A N P W → m (Result A N P W)
  | 0, c => pure (.inr c)
  | n + 1, c => stepM dict test h c >>= fun
    | .inl r => pure (.inl r)
    | .inr d => runM dict test h n d

def Image.runM (im : Image A P) (test : A → Bool) (h : Effects.HandlerM m A P W)
    (n : Nat) (st : Effects.Store A W) : m (Result A Nat P W) :=
  Indexed.runM im.dict test h n (im.start st)

def Image.run (im : Image A P) (test : A → Bool) (h : Effects.Handler A P W)
    (n : Nat) (st : Effects.Store A W) : Result A Nat P W :=
  im.runM (m := Id) test h n st

/-- Original success/fault/timeout observations. Only the test and primitive
fields of the supplied machine are used. Calls use the image dictionary. -/
def Image.runPure (im : Image A P) (M : Machine A Nat P) (n : Nat) (s : List A := []) :
    Option (Outcome A) :=
  match im.run M.test (Effects.pureHandler M) n ⟨s, ()⟩ with
  | .inl r => some r.outcome
  | .inr _ => none

end Silmaril.Calculi.Forth.Variants.Indexed
