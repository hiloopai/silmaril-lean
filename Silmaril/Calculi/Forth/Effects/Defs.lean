module

public import Silmaril.Calculi.Forth.Defs

/-! # Open Forth transitions and bounded monadic execution -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Effects

universe v
variable {A N P W : Type}

/-- Control depends on a fixed dictionary and flag interpretation only. -/
structure Rules (A N P : Type) where
  dict : Dictionary A N P
  test : A → Bool

/-- Primitive-visible state. The head is the top of the stack. -/
structure Store (A W : Type) where
  stack : List A
  world : W
  deriving Repr, DecidableEq

structure Config (A N P W : Type) where
  state : State A N P
  world : W
  deriving Repr, DecidableEq

def Config.start (code : Code A N P) (stack : List A) (world : W) : Config A N P W :=
  ⟨⟨code, stack, []⟩, world⟩

def Config.store (c : Config A N P W) : Store A W := ⟨c.state.stack, c.world⟩

/-- Even a failing primitive specifies the final stack and world. -/
inductive Reply (A W : Type) where
  | ok (store : Store A W)
  | error (fault : Fault) (store : Store A W)
  deriving Repr, DecidableEq

/-- Elgot convention. Left terminates, right continues or suspends. -/
abbrev Result (A N P W : Type) := Reply A W ⊕ Config A N P W

abbrev HandlerM (m : Type → Type v) (A P W : Type) := P → Store A W → m (Reply A W)
abbrev Handler (A P W : Type) := HandlerM Id A P W
abbrev PrimSpec (A P W : Type) := P → Store A W → Reply A W → Prop

def graph (h : Handler A P W) : PrimSpec A P W := fun p st r => h p st = r

inductive Dispatch (A N P W : Type) where
  | step (result : Result A N P W)
  | request (p : P) (rest : Config A N P W)
  deriving Repr, DecidableEq

/-- A request already contains the continuation after the primitive. -/
def dispatch (rules : Rules A N P) : Config A N P W → Dispatch A N P W
  | ⟨⟨[], s, []⟩, w⟩ => .step (.inl (.ok ⟨s, w⟩))
  | ⟨⟨[], s, k :: ks⟩, w⟩ => .step (.inr ⟨⟨k, s, ks⟩, w⟩)
  | ⟨⟨.lit a :: ws, s, ks⟩, w⟩ => .step (.inr ⟨⟨ws, a :: s, ks⟩, w⟩)
  | ⟨⟨.call n :: ws, s, ks⟩, w⟩ =>
    match rules.dict n with
    | none => .step (.inl (.error .unknown ⟨s, w⟩))
    | some body => .step (.inr ⟨⟨body, s, ws :: ks⟩, w⟩)
  | ⟨⟨.prim p :: ws, s, ks⟩, w⟩ => .request p ⟨⟨ws, s, ks⟩, w⟩
  | ⟨⟨.branch _ _ :: _, [], _⟩, w⟩ => .step (.inl (.error .underflow ⟨[], w⟩))
  | ⟨⟨.branch yes no :: ws, a :: s, ks⟩, w⟩ =>
    .step (.inr ⟨⟨[.call (if rules.test a then yes else no)], s, ws :: ks⟩, w⟩)

/-- A handler can change the store but has no access to the return stack. -/
def resume (rest : Config A N P W) : Reply A W → Result A N P W
  | .ok st => .inr ⟨{ rest.state with stack := st.stack }, st.world⟩
  | .error e st => .inl (.error e st)

variable {m : Type → Type v} [Monad m]

def stepM (rules : Rules A N P) (h : HandlerM m A P W) (c : Config A N P W) :
    m (Result A N P W) :=
  match dispatch rules c with
  | .step r => pure r
  | .request p rest => h p rest.store >>= fun reply => pure (resume rest reply)

/-- Request and reply together cost one step. Zero fuel performs no effects. -/
def runM (rules : Rules A N P) (h : HandlerM m A P W) :
    Nat → Config A N P W → m (Result A N P W)
  | 0, c => pure (.inr c)
  | n + 1, c => stepM rules h c >>= fun
    | .inl r => pure (.inl r)
    | .inr d => runM rules h n d

abbrev step (rules : Rules A N P) (h : Handler A P W) (c : Config A N P W) : Result A N P W :=
  stepM (m := Id) rules h c

abbrev run (rules : Rules A N P) (h : Handler A P W) (n : Nat) (c : Config A N P W) :
    Result A N P W :=
  runM (m := Id) rules h n c

end Silmaril.Calculi.Forth.Effects
