module

public import Silmaril.Calculi.Forth.Typed.State
public import Silmaril.Calculi.Forth.Effects.Spec

/-! # Primitive contracts for recursive open Forth programs -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed.Open

open Effects

variable {A N P T W : Type}

/-- An invariant on live worlds and a postcondition on exceptional
returns. Set the latter to false to require fault-free execution. -/
structure Policy (A W : Type) where
  live : W → Prop
  fault : Fault → Store A W → Prop

def Policy.safe : Policy A W := ⟨fun _ => True, fun _ _ => False⟩

variable (S : Spec A P T) (Q : Policy A W)

def StoreOK (i : Shape T) (s : Store A W) : Prop :=
  Fits S i s.stack ∧ Q.live s.world

def ReplyOK (o : Shape T) : Reply A W → Prop
  | .ok s => StoreOK S Q o s
  | .error e s => Q.fault e s

/-- Universal over all possible replies, including faults. -/
def Preserves (rel : PrimSpec A P W) : Prop :=
  ∀ p i o, PrimType S p i o → ∀ s, StoreOK S Q i s → ∀ r, rel p s r → ReplyOK S Q o r

/-- Existence of a reply is independent of the safety of each reply. -/
def Enabled (rel : PrimSpec A P W) : Prop :=
  ∀ p i o, PrimType S p i o → ∀ s, StoreOK S Q i s → ∃ r, rel p s r

variable (sig : Signatures N T)

def Live (o : Shape T) (c : Config A N P W) : Prop :=
  Ready S sig c.state o ∧ Q.live c.world

def Good (o : Shape T) : Result A N P W → Prop
  | .inl r => ReplyOK S Q o r
  | .inr c => Live S Q sig o c

end Silmaril.Calculi.Forth.Typed.Open
