module

public import Silmaril.Machine.MemInterface.Supported.Defs
public import Silmaril.Machine.Trace
public import Silmaril.Prelude.UB.Defs

/-! # Typed memory exchanges and two execution boundaries -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.Logged

open V2.Free V2.StepCat

/-- One completed exchange, including an abort if that was the reply. -/
abbrev Exchange (I : Interface) := Sigma I.Reply

variable {I : Interface} {E A B : Type}

/-- Instrument a total sequential handler without inspecting its replies. -/
def instrument (H : StepModel I) : StepModel I where
  State := H.State × List (Exchange I)
  step s c :=
    let (r, next) := H.step s.1 c
    (r, next, s.2 ++ [⟨c, r⟩])

/-- Projection commutes with each step, so dependent continuations see identical replies. -/
def erase (H : StepModel I) : StepHom (instrument H) H := ⟨Prod.fst, fun _ _ => rfl⟩

/-- A terminal result. Failure carries a reason. UB has its own tag. -/
abbrev Outcome (E A : Type) := UB (Except E A)

/-- Resume on success only. Aborts are replies until the program interprets them. -/
def andThen (p : FreeI I (Outcome E A)) (k : A → FreeI I (Outcome E B)) :
    FreeI I (Outcome E B) :=
  p >>= fun
    | .ok (.ok a) => k a
    | .ok (.error e) => .ret (.ok (.error e))
    | .ub => .ret .ub

/-- Forget order and multiplicity only at observation time. -/
def effects {Ev L : Type} (observe : Ev → Option L) (es : List Ev) : Set L :=
  {l | l ∈ es.filterMap observe}

namespace Interleaving

/-- The argument order of the relational SC and x86-TSO handlers. -/
abbrev Handler (I : Interface) (Tid S : Type) :=
  Tid → (c : I.Cmd) → S → I.Reply c → S → Prop

variable {Tid S : Type}

/-- One request from one thread. Other threads keep their pending computations. -/
inductive Step [DecidableEq Tid] (H : Handler I Tid S) :
    ((Tid → FreeI I A) × S) → List (Tid × Exchange I) → ((Tid → FreeI I A) × S) → Prop
  | reply {ps : Tid → FreeI I A} {t c k s r s'} :
      ps t = .request c k → H t c s r s' →
      Step H (ps, s) [(t, ⟨c, r⟩)] (Function.update ps t (k r), s')

/-- Waiting requires a policy for pending requests as well as absence of a reply.
An empty handler relation alone cannot classify an unsupported command or UB. -/
def Blocked (H : Handler I Tid S) (wait : Tid → I.Cmd → S → Prop)
    (t : Tid) (s : S) : FreeI I A → Prop
  | .ret _ => False
  | .request c _ => wait t c s ∧ ¬∃ r s', H t c s r s'

end Interleaving
end Silmaril.Machine.MemInterface.Logged
