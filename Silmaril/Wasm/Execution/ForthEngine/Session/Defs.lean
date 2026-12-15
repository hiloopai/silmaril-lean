module

public import Silmaril.Wasm.Execution.Core.Entry.Defs

/-! # Finite conversations with a resident Core instance -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session

open Core Numerics

variable {S T Q A H : Type}

/-- One request, one answer, and the state available for the next request. -/
abbrev Transition (S Q A : Type) := S → Q → S → A → Prop

/-- Each reply, including an error, ends one activation. The client may issue
another request against the resulting state. -/
inductive Run (step : Transition S Q A) : S → List Q → S → List A → Prop where
  | nil (s) : Run step s [] s []
  | cons {s q t a qs u as} (head : step s q t a) (tail : Run step t qs u as) :
      Run step s (q :: qs) u (a :: as)

/-- Both directions preserve the representation at each reply. Neither
transition need be functional or total. -/
structure Exact (source : Transition S Q A) (target : Transition T Q A)
    (repr : S → T → Prop) : Prop where
  forward : ∀ {s t q s' a}, repr s t → source s q s' a → ∃ t', target t q t' a ∧ repr s' t'
  backward : ∀ {s t q t' a}, repr s t → target t q t' a → ∃ s', source s q s' a ∧ repr s' t'

/-- Name and arguments in Core declaration order. -/
structure Request where
  name : String
  args : List Val
  deriving DecidableEq, Repr

/-- A rejection happens before entry. A Wasm status code is a normal value.
A thrown address must be interpreted in the post-call store. -/
inductive Reply where
  | rejected
  | done (result : Result)
  deriving DecidableEq, Repr

def Admitted (mi : ModuleInst) (s : Store H) (q : Request) (address : Nat) : Prop :=
  Game.Accept.exportFunc? mi q.name = some address ∧ InvokeOk s address q.args

/-- Real named invocations at the current store. An admitted request with no
finite Core result has no reply. -/
inductive Call (P : Profile) (host : HostSemantics H) (mi : ModuleInst)
    (s : Store H) (q : Request) : Store H → Reply → Prop where
  | reject (bad : ¬ ∃ address, Admitted mi s q address) : Call P host mi s q s .rejected
  | invoke {address final r} (ok : Admitted mi s q address)
      (run : Entry.Finishes P host (Core.invoke s address q.args) final r) :
      Call P host mi s q final.store (.done r)

/-- Encode an abstract request and read a reply together with its post-call
store. Keeping the raw reply in the view distinguishes traps from statuses. -/
def view (step : Transition (Store H) Request Reply) (encode : Q → Request)
    (observe : Q → Store H → Reply → A) : Transition (Store H) Q A :=
  fun s q t a => ∃ r, step s (encode q) t r ∧ observe q t r = a

/-- A validated module with typed imports, successful segments and start, and
a well-formed store on both sides of initialization. -/
structure Loaded (P : Profile) (host : HostSemantics H)
    (input : Entry.ModuleInput H) (ready : Entry.Ready H) : Prop where
  before : StoreOk input.store
  valid : ∃ mt, Validation.ModuleOk input.module_ mt ∧
    List.Forall₂ (ExternAddrOk input.store) input.imports mt.imports
  initialized : Entry.ReadyAfter P host input ready
  after : StoreOk ready.store

end Silmaril.Wasm.Execution.ForthEngine.Session
