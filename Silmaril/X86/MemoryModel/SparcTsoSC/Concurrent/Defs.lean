module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Defs
public import Mathlib.Data.Fintype.Sum

/-!
# SC bridge, two threads: definitions

A thread's SC trace `l` is read as the chain pomset `chain l`, the linear pomset of
`l.map eventAct` (`Pomset.ofList` relabelled). The two-thread program order of
`Silmaril.Memory.Concurrent step h l r` is `Pomset.par (chain l) (chain r)`.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC

open Silmaril.Semantics Silmaril.Semantics.SparcTso

universe u v

variable {Tid : Type v} {Addr Val : Type u}

/-- The program order of one thread: its events in trace order. -/
def chain (l : List (Silmaril.Memory.Event Tid Addr Val)) : Pomset.{0} (Act Addr Val) :=
  (Pomset.ofList l).relabel eventAct

instance (l : List (Silmaril.Memory.Event Tid Addr Val)) : Fintype (chain l).E :=
  inferInstanceAs (Fintype (Fin l.length))

instance (l : List (Silmaril.Memory.Event Tid Addr Val)) : DecidableEq (chain l).E :=
  inferInstanceAs (DecidableEq (Fin l.length))

instance (l : List (Silmaril.Memory.Event Tid Addr Val)) : DecidableRel (chain l).lt :=
  fun a b => inferInstanceAs (Decidable (@LT.lt (Fin l.length) _ a b))

section Par

variable {L : Type*} {P Q : Pomset.{u} L}

instance [Fintype P.E] [Fintype Q.E] : Fintype (Pomset.par P Q).E :=
  inferInstanceAs (Fintype (P.E ⊕ Q.E))

instance [DecidableEq P.E] [DecidableEq Q.E] : DecidableEq (Pomset.par P Q).E :=
  inferInstanceAs (DecidableEq (P.E ⊕ Q.E))

instance [DecidableRel P.lt] [DecidableRel Q.lt] : DecidableRel (Pomset.par P Q).lt
  | .inl a, .inl b => inferInstanceAs (Decidable (P.lt a b))
  | .inr a, .inr b => inferInstanceAs (Decidable (Q.lt a b))
  | .inl _, .inr _ => isFalse id
  | .inr _, .inl _ => isFalse id

end Par

/-- A trace is an SC linearisation of its own chain. -/
def SCLinearization.self (l : List (Silmaril.Memory.Event Tid Addr Val)) :
    SCLinearization (chain l) l where
  enum := Equiv.refl _
  label_enum _ := rfl
  extends_po _ _ h := h

/-- The store-buffering program order `(x:=1 → y=0) ∥ (y:=1 → x=0)` of
`Silmaril.Memory.SC.Litmus`. -/
abbrev sbOrder : Pomset.{0} (Act Bool ℕ) :=
  Pomset.par (chain Silmaril.Memory.SC.Litmus.sbLeft) (chain Silmaril.Memory.SC.Litmus.sbRight)

/-- Positions of the total order `y=0 < x=0 < x:=1 < y:=1` on `sbOrder`: events
`inl 0 : x:=1`, `inl 1 : y=0`, `inr 0 : y:=1`, `inr 1 : x=0`. -/
abbrev sbRank : sbOrder.E → ℕ := Sum.elim ![2, 0] ![3, 1]

end Silmaril.X86.MemoryModel.SparcTsoSC
