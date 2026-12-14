module

public import Silmaril.Calculi.Forth.Effects.Defs
public import Silmaril.Calculi.Forth.Embedding.Defs

/-! # The Forth calling convention for effectful Forsp -/

@[expose] public section

namespace Silmaril.Calculi.Forth.ForspBridge
open Embedding (Target Symbol Op encode cells unpack fault)

universe v
variable {A N P W : Type}

abbrev Host (A N P W : Type) := Forsp.Carriers.lists (Symbol N) A (Op P) W
abbrev Exit (A N P W : Type) :=
  Except (Forsp.Fault (Symbol N) × (Host A N P W).Store) (Host A N P W).Store

def rules : Forsp.Rules (Symbol N) W := { quote := .quote }

variable (T : Target A N P)

/-- The dictionary is finite. Cycles and shadowing are allowed. -/
def source [DecidableEq N] : Effects.Rules A N P := ⟨fun n => lookup n T.entries, T.test⟩

def store (s : Effects.Store A W) : (Host A N P W).Store := ⟨T.env, cells s.stack, s.world⟩

def config (c : Effects.Config A N P W) : (Host A N P W).Config :=
  ⟨.code (encode c.state.code), store T c.store, c.state.kont.map fun ws => (encode ws, T.env)⟩

/-- Reuse the embedding's enter, force and choose unchanged. -/
def admin (p : Op P) (st : (Host A N P W).Store) : (Host A N P W).Reply :=
  let (a, t) := T.handler p ⟨st.env, st.stack, ()⟩
  (a, ⟨t.env, t.stack, st.world⟩)

/-- A user reply can change both stack and world even on failure. -/
def inject (env : Forsp.Env (Symbol N) A (Op P)) : Effects.Reply A W → (Host A N P W).Reply
  | .ok s => (.next, ⟨env, cells s.stack, s.world⟩)
  | .error e s => (.fail (fault e), ⟨env, cells s.stack, s.world⟩)

/-- One user event per primitive. The legacy pure user operation in T is bypassed. -/
def forward {m : Type → Type v} [Monad m] (h : Effects.HandlerM m A P W) :
    Op P → (Host A N P W).Store → m (Host A N P W).Reply
  | .user p, st => match unpack st.stack with
    | some s => inject st.env <$> h p ⟨s, st.world⟩
    | none => pure (.fail (fault .invalidOperand), st)
  | p, st => pure (admin T p st)

/-- Exact raw exits. An empty branch leaves the two temporary blocks on
the host stack. An unbound symbol identifies the name that was missing. -/
inductive Represents : Effects.Reply A W → Exit A N P W → Prop where
  | ok (s) : Represents (.ok s) (.ok (store T s))
  | error (e s) : Represents (.error e s) (.error (fault e, store T s))
  | unbound (n s) : Represents (.error .unknown s) (.error (.unbound (.name n), store T s))
  | branch (y n w) : Represents (.error .underflow ⟨[], w⟩)
      (.error (.underflow, ⟨T.env, [.closure (Embedding.call n .nil) T.env,
        .closure (Embedding.call y .nil) T.env], w⟩))

/-- Read the Forth-visible fault. Other host faults are outside the calling convention. -/
def readFault : Forsp.Fault (Symbol N) → Option Fault
  | .unbound (.name _) => some .unknown
  | .underflow => some .underflow
  | .primitive s =>
    if s = "unknown word" then some .unknown
    else if s = "invalid operand" then some .invalidOperand else none
  | _ => none

/-- Project a terminal observation. Only branch underflow has temporary closures. -/
def decode : Exit A N P W → Option (Effects.Reply A W)
  | .ok st => (unpack st.stack).map fun s => .ok ⟨s, st.world⟩
  | .error (e, st) => do
    let f ← readFault e
    let s ← match f, st.stack with
      | .underflow, [.closure .., .closure ..] => some []
      | _, s => unpack s
    return .error f ⟨s, st.world⟩

end Silmaril.Calculi.Forth.ForspBridge
