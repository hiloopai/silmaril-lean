module

public import Silmaril.Process.PthreadCSL.Thms

/-! # A joinable pthread and its result-dependent resource -/

@[expose] public section

namespace Silmaril.Process.PthreadCSL

open Mt.Csl Mt.Pthread

inductive Key | entry | worker | waiter | result
inductive Value (V : Type)
  | entry (e : Option ThrSt)
  | ticket
  | result (v : Nat)
  | data (x : V)

variable {A V : Type}
abbrev Fragment (A V : Type) := Heap (Key ⊕ A) (Value V)

/-- The ticket cells are ghost state. The other observations read the
actual child entry, the parent's last join value, and the payload. -/
def threadStore (parent child : Nat) : Store (Memory A V) (Key ⊕ A) (Value V) where
  get m
    | .inl .entry => some (.entry (m.1.thr child))
    | .inl .result => some (.result (m.1.jret parent))
    | .inl _ => some .ticket
    | .inr a => (m.2 a).map Value.data

def fragment (e : Option (Option ThrSt)) (worker waiter : Bool) (result : Option Nat)
    (h : Heap A V) : Fragment A V
  | .inl .entry => e.map Value.entry
  | .inl .worker => if worker then some .ticket else none
  | .inl .waiter => if waiter then some .ticket else none
  | .inl .result => result.map Value.result
  | .inr a => (h a).map Value.data

def working (h : Heap A V) : Fragment A V := fragment none true false none h
def waiting (old : Nat) : Fragment A V := fragment none false true (some old) Heap.empty
def collected (v : Nat) (h : Heap A V) : Fragment A V := fragment none false false (some v) h

/-- Exit deposits a payload satisfying Q at the returned value.
Join removes it. Spent tickets stay in the bank until the protocol ends. -/
inductive JoinInvariant (Q : Nat → HProp A V) : Fragment A V → Prop
  | running : JoinInvariant Q (fragment (some (some {})) false false none Heap.empty)
  | ready {v h} : Q v h →
      JoinInvariant Q (fragment (some (some ⟨.exited v, false⟩)) true false none h)
  | spent : JoinInvariant Q (fragment (some none) true true none Heap.empty)

end Silmaril.Process.PthreadCSL
