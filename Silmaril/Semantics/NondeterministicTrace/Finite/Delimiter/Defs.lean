module

public import Silmaril.Semantics.NondeterministicTrace.Finite.Thms
public import Mathlib.Algebra.FreeMonoid.Basic

/-! # Recovering one feedback round from a delimited trace -/

@[expose] public section

namespace Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter

open Silmaril.Elgot (iter)

universe u
variable {E S R : Type u}

/-- A round starts with an event that exposes the input state. Every
subsequent event of that round is unmarked. -/
def RoundWord (decode : E → Option S) (s : S) (w : FreeMonoid E) : Prop :=
  ∃ head tail, w.toList = head :: tail ∧ decode head = some s ∧ ∀ e ∈ tail, decode e = none

/-- Cut immediately before the next marked event, if there is one.
That event exposes the state carried by the backedge. -/
def cut (decode : E → Option S) (w : FreeMonoid E) : FreeMonoid E × Option S :=
  match w.toList with
  | [] => (1, none)
  | head :: tail =>
    let unmarked := fun e => (decode e).isNone
    (FreeMonoid.ofList (head :: tail.takeWhile unmarked),
      (tail.dropWhile unmarked).head?.bind decode)

/-- All states have a finite terminating observation. In particular any
one-round backedge can be extended to a complete trace. -/
def CanFinish (f : S → Finite (FreeMonoid E) (R ⊕ S)) : Prop :=
  ∀ s, ∃ r w, (r, w) ∈ (iter f s).outcomes

/-- Extract exits and backedges from a set of complete observations. -/
def recover (decode : E → Option S) (complete : Set (R × FreeMonoid E)) :
    Set ((R ⊕ S) × FreeMonoid E) :=
  {p | ∃ r w, (r, w) ∈ complete ∧
    p = ((cut decode w).2.elim (.inl r) .inr, (cut decode w).1)}

end Silmaril.Semantics.NondeterministicTrace.Finite.Delimiter
