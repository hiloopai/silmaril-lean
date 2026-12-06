module

public import Silmaril.Cerberus.Core.Interleave.Defs

@[expose] public section
namespace Silmaril.Cerberus.Core.MemoryTrace

open Dynamics Interleave

variable (file : Program) (labels : Labels)

def event : Label → List String
  | .memory name => [name]
  | _ => []

def events (ls : List Label) : List String := ls.flatMap event

/-- Local transitions carry the memory label of the actual Raw request.
No label is inferred from a change (or lack of change) in memory. -/
inductive Step (wc : Bool) : State → Option String → State → Prop where
  | next {c c' : Control} {k k' : List Frame} {m : Mem.Concrete.State} :
    requestAux file labels m c k wc = .next c' k' → Interleave.Plain c' → Step wc ⟨c,k,m⟩ none ⟨c',k',m⟩
  | choose {c c' : Control} {k k' : List Frame} {m : Mem.Concrete.State} :
    requestAux file labels m c k wc = .choose [(c',k')] → Interleave.Plain c' → Step wc ⟨c,k,m⟩ none ⟨c',k',m⟩
  | update {c c' : Control} {k k' : List Frame} {m m' : Mem.Concrete.State} :
    requestAux file labels m c k wc = .update m' c' k' → Step wc ⟨c,k,m⟩ none ⟨c',k',m'⟩
  | memory {c c' : Control} {k k' : List Frame} {m m' : Mem.Concrete.State} {name : String} :
    requestAux file labels m c k wc = .memory name m' c' k' → Step wc ⟨c,k,m⟩ (some name) ⟨c',k',m'⟩

inductive Local (wc : Bool) : State → List String → State → Prop where
  | refl {s : State} : Local wc s [] s
  | head {s t u : State} {ev : Option String} {rest : List String} :
    Step file labels wc s ev t → Local wc t rest u → Local wc s (ev.toList ++ rest) u

abbrev Run (s : State) (memoryLabels : List String) (t : State) : Prop :=
  ∃ ls, (lts file labels).MTr s ls t ∧ events ls = memoryLabels

variable {file labels}

theorem Local.single {wc : Bool} {s t : State} {ev : Option String}
    (h : Step file labels wc s ev t) : Local file labels wc s ev.toList t := by
  simpa using (Local.head h Local.refl)

theorem Local.trans {wc : Bool} {s t u : State} {a b : List String}
    (h : Local file labels wc s a t) (hr : Local file labels wc t b u) : Local file labels wc s (a ++ b) u := by
  induction h with
  | refl => exact hr
  | head step _ ih => simpa only [List.append_assoc] using Local.head step (ih hr)

theorem Local.tail {wc : Bool} {s t u : State} {a : List String} {b : Option String}
    (h : Local file labels wc s a t) (hr : Step file labels wc t b u) : Local file labels wc s (a ++ b.toList) u :=
  h.trans (.single hr)

theorem Local.silentTail {wc : Bool} {s t u : State} {a : List String}
    (h : Local file labels wc s a t) (hr : Step file labels wc t none u) : Local file labels wc s a u := by
  simpa using h.tail hr

theorem Local.thenSilent {wc : Bool} {s t u : State} {a : List String}
    (h : Local file labels wc s a t) (hr : Local file labels wc t [] u) : Local file labels wc s a u := by
  simpa using h.trans hr

variable (file : Program) (labels : Labels)

def Task (wc : Bool) (s : State) (evs : List String) (v : Val) (xs : List Access)
    (endMem : Mem.Concrete.State) : Prop :=
  ∃ k, Local file labels wc s evs ⟨.value v, k, endMem⟩ ∧ annotationsOnly k = some xs

inductive Tasks (wc : Bool) (k : List Frame) : List (Nat × (Control × List Frame)) →
    Mem.Concrete.State → List String → List (Nat × (Val × List Access)) → Mem.Concrete.State → Prop where
  | nil {m : Mem.Concrete.State} : Tasks wc k [] m [] [] m
  | snoc {ts : List (Nat × (Control × List Frame))} {i : Nat} {c : Control} {fr : List Frame}
      {m first last : Mem.Concrete.State} {v : Val} {xs : List Access} {a b : List String}
      {result : List (Nat × (Val × List Access))} :
    Task file labels (taskFlag wc k ts) ⟨c,fr,m⟩ a v xs first → Tasks wc k ts first b result last →
    Tasks wc k (ts ++ [(i,c,fr)]) m (a ++ b) (result ++ [(i,v,xs)]) last

end Silmaril.Cerberus.Core.MemoryTrace
