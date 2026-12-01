module

public import Silmaril.Semantics.TrackA.Interaction.Defs

/-! Typed client contracts and open driver bags with ordered observations. -/

@[expose] public section

namespace Silmaril.Machine.DriverBag

open Silmaril.Semantics.TrackA.Interaction (Signature)

variable {Exports Imports : Signature.{0, 0}} {State View World Event Private A : Type}

/-- Complete returns, with the initial state, observations in order, and final state. -/
abbrev Returns (S : Signature.{0, 0}) (State Event : Type) :=
  (q : S.Request) → State → List Event → S.Response q → State → Prop

/-- A client chooses its own state view, admission predicate and allowed returns. -/
structure Contract (S : Signature.{0, 0}) (View Event : Type) where
  requires : S.Request → View → Prop
  allows : Returns S View Event

/-- Return behavior and a separate finite normal completion guarantee.
A model with additional failure or divergence observations must justify the
guarantee using that model. An existential return alone can be too weak. -/
structure Behavior (S : Signature.{0, 0}) (State Event : Type) where
  returns : Returns S State Event
  total : S.Request → State → Prop
  hasReturn : ∀ {q s}, total q s → ∃ log result final, returns q s log result final

/-- Correctness at related entries. Every actual return has the same typed
result and ordered observations as an allowed return, with a related end state. -/
structure Contract.Correct (spec : Contract Exports View Event) (impl : Behavior Exports State Event)
    (rep : State → View → Prop) : Prop where
  returns : ∀ {q s v log result final}, rep s v → spec.requires q v →
    impl.returns q s log result final →
    ∃ v', spec.allows q v log result v' ∧ rep final v'
  progress : ∀ {q s v}, rep s v → spec.requires q v → impl.total q s

/-- An abstract bag supplies its own operational relations, parameterized by
the import environment. Private state and the world of the imports are threaded
across calls. The client contract is stated independently. -/
structure AbstractBag (Exports Imports : Signature.{0, 0}) (Private World Event : Type) where
  behavior : Behavior Imports World Event → Behavior Exports (Private × World) Event

/-- A finite driver term. The argument is carried by the request, and the
continuation can branch on the reply at that request's response type. -/
inductive Program (Imports : Signature.{0, 0}) (A : Type) where
  | ret (result : A)
  | call (q : Imports.Request) (next : Imports.Response q → Program Imports A)

namespace Program

/-- Import calls observe batches in execution order and pass their actual
post-world to the continuation. -/
inductive Runs (env : Behavior Imports World Event) :
    Program Imports A → World → List Event → A → World → Prop where
  | ret {a w} : Runs env (.ret a) w [] a w
  | call {q next w mid final batch log reply a}
      (invoke : env.returns q w batch reply mid)
      (rest : Runs env (next reply) mid log a final) :
      Runs env (.call q next) w (batch ++ log) a final

/-- Every reached import guarantees finite normal completion and every return
of that import leads to a total continuation. -/
inductive Total (env : Behavior Imports World Event) : Program Imports A → World → Prop where
  | ret {a w} : Total env (.ret a) w
  | call {q next w}
      (progress : env.total q w)
      (rest : ∀ {batch reply mid}, env.returns q w batch reply mid → Total env (next reply) mid) :
      Total env (.call q next) w

/-- A caller establishes each import precondition and checks the continuation
for every contract-admitted reply, including its observations and post-world. -/
inductive Safe (spec : Contract Imports View Event) :
    Program Imports A → View → (List Event → A → View → Prop) → Prop where
  | ret {a v post} (done : post [] a v) : Safe spec (.ret a) v post
  | call {q next v post} (ready : spec.requires q v)
      (rest : ∀ {batch reply mid}, spec.allows q v batch reply mid →
        Safe spec (next reply) mid (fun log a final => post (batch ++ log) a final)) :
      Safe spec (.call q next) v post

end Program

/-- Each exported request selects a body and binds the initial private state.
The body returns both a typed result and the updated private state. -/
structure ProgramBag (Exports Imports : Signature.{0, 0}) (Private : Type) where
  body : (q : Exports.Request) → Private → Program Imports (Exports.Response q × Private)

def ProgramBag.Returns (bag : ProgramBag Exports Imports Private) (env : Behavior Imports World Event) :
    Returns Exports (Private × World) Event :=
  fun q s log result final => Program.Runs env (bag.body q s.1) s.2 log (result, final.1) final.2

/-- Relate implementation (left) to specification (right). Return matching
preserves the representation at the next call boundary. Progress transfers
in the other direction, from a total specification entry to its implementation. -/
structure Refines {Other : Type} (impl : Behavior Exports State Event) (spec : Behavior Exports Other Event)
    (rep : State → Other → Prop) : Prop where
  returns : ∀ {q s t log result final}, rep s t → impl.returns q s log result final →
    ∃ final', spec.returns q t log result final' ∧ rep final final'
  progress : ∀ {q s t}, rep s t → spec.total q t → impl.total q s

end Silmaril.Machine.DriverBag
