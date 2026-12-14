module

public import Silmaril.Calculi.Forth.ToSSA.Defs
public import Silmaril.Calculi.Forth.Typed.Interpretation.Defs

/-! # Observing stateful Forth replies at the λSSA boundary -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ToSSA.Effectful

open Typed Effects Isotope

universe v
variable {A P T W E : Type} {S : Spec A P T} {m : Type → Type v} [Monad m]

/-- Keep the stack and world on success. Choose how much of a fault
to expose, for example its tag and world, or its entire store. -/
def result (report : Fault → Store A W → E) : Reply A W → Except E (Store A W)
  | .ok st => .ok st
  | .error e st => .error (report e st)

def packet (st : Store A W) : Value A × W := (pack st.stack, st.world)

def observe (report : Fault → Store A W → E) (r : Reply A W) : Except E (Value A × W) :=
  (result report r).map packet

def store {i : Shape T} (p : Stack S i × W) : Store A W := ⟨p.1.val, p.2⟩

/-- A fallible version of `Typed.Open.Encodes`. Only single primitive
replies are compared. On success the whole typed stack and updated world
must agree. On failure the exception must equal the chosen observation. -/
def Encodes (report : Fault → Store A W → E) (h : HandlerM m A P W)
    (k : Typed.Handler S (StateT W (ExceptT E m))) : Prop :=
  ∀ p i o (hp : PrimType S p i o) (x : Stack S i) w,
    ExceptT.mk (result report <$> h p ⟨x.val, w⟩) = store <$> (k p hp x).run w

end Silmaril.Calculi.Forth.ToSSA.Effectful
