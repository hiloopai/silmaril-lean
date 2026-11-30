module

public import Silmaril.SSA.RVSDG.ActionScript.Imports.Defs

public section

namespace Silmaril.SSA.RVSDG.ActionScript.Imports.Proofs

open Lowering
open Institution.Imports (Signature)

variable {Action State Observation Fault : Type}
variable (adapter : Adapter Action State Observation Fault)

private def replayEffect (step : State → Action → Except Fault (State × Observation)) :
    State → List Action → Effect Observation Fault State
  | state, [] => pure state
  | state, action :: rest => do
    let next ← record (step state action)
    replayEffect step next rest

private theorem run_replayEffect (step : State → Action → Except Fault (State × Observation))
    (state : State) (actions : List Action) (reversed : List Observation) :
    (replayEffect step state actions).run reversed =
      let (observations, outcome) := replay step state actions
      (outcome, observations.reverse ++ reversed) := by
  induction actions generalizing state reversed with
  | nil => rfl
  | cons action rest ih =>
    rw [replayEffect, replay]
    cases h : step state action with
    | error fault => rfl
    | ok result =>
      obtain ⟨next, observation⟩ := result
      change (replayEffect step next rest).run (observation :: reversed) = _
      rw [ih]
      cases hrest : replay step next rest
      simp [hrest, List.reverse_cons, List.append_assoc]

private theorem eval_bind {args : Ports (PortType adapter.Name Unit)}
    {past sigs : List (Ports (PortType adapter.Name Unit))} (name : adapter.Name)
    (wires : Wires args past ((signature adapter.Name).profile name).inputs)
    (rest : Graph (signature adapter.Name).Opcode args (past ++ [statePorts adapter.Name])
      sigs (statePorts adapter.Name))
    (children : Children (Graph (signature adapter.Name).Opcode)
      (callNode ((signature adapter.Name).call name) wires))
    (entry : Tuple adapter.Val args) (locals : Locals adapter.Val past) :
    (rest.prepend (callNode ((signature adapter.Name).call name) wires) children).evalWith (evalShape adapter.runOpcode) entry locals = (do
      let output ← adapter.runNamed name (wires.read entry locals)
      rest.evalWith (evalShape adapter.runOpcode) entry (locals.snoc output)) := by
  cases rest
  rfl

private theorem read_next {args : Ports (PortType adapter.Name Unit)}
    (entry : Tuple adapter.Val args) (past : List (Ports (PortType adapter.Name Unit)))
    (locals : Locals adapter.Val past) (next : State) :
    (Wires.read
      (.cons (.output (lastIndex (statePorts adapter.Name) past) (lastPort .head past)) .nil)
      entry (locals.snoc (Tuple.cons next .nil))).get .head = next := by
  induction past with
  | nil => rfl
  | cons _ _ ih => exact ih locals.2

set_option backward.isDefEq.respectTransparency false in
private theorem eval_from {args : Ports (PortType adapter.Name Unit)}
    (entry : Tuple adapter.Val args) (actions : List Action)
    {past : List (Ports (PortType adapter.Name Unit))} (locals : Locals adapter.Val past)
    (stateWire : Origin args past (.state ())) (state : State)
    (source : ∀ {t}, Port (operandPorts (adapter.names actions)) t → Port args t)
    (hstate : (Wires.read (.cons stateWire .nil) entry locals).get .head = state)
    (hsource : ∀ {t} (p : Port (operandPorts (adapter.names actions)) t),
      entry.get (source p) = (adapter.operands actions).get p) :
    (termFrom (adapter.names actions) stateWire source).toGraph.evalWith
        (evalShape adapter.runOpcode) entry locals = (do
      let final ← replayEffect adapter.step state actions
      pure (.cons final .nil)) := by
  induction actions generalizing past state with
  | nil =>
    change pure (Tuple.cons ((Wires.read (.cons stateWire .nil) entry locals).get .head) .nil :
        Tuple adapter.Val (statePorts adapter.Name)) = (pure state >>= _)
    rw [hstate, pure_bind]
  | cons action rest ih =>
    change (termFrom ((adapter.encode action).1 :: adapter.names rest) stateWire source).toGraph.evalWith
      (evalShape adapter.runOpcode) entry locals = _
    rw [termFrom, Signature.bind, Term.toGraph]
    erw [eval_bind adapter (adapter.encode action).1]
    have hoperand : entry.get (source .head) = (adapter.encode action).2 := hsource .head
    simp only [Wires.read, Tuple.map] at hstate ⊢
    simp only [Tuple.get] at hstate
    erw [hstate, hoperand]
    simp only [Adapter.runNamed, adapter.decode_encode, bind_assoc, pure_bind, replayEffect]
    congr 1
    funext next
    exact ih _ _ next (fun p => source (.tail p)) (read_next adapter entry past locals next)
      (fun p => hsource (.tail p))

set_option backward.isDefEq.respectTransparency false in
theorem run_eq_replay (state : State) (actions : List Action) :
    adapter.run state actions = replay adapter.step state actions := by
  unfold Adapter.run runGraph lower
  erw [eval_from adapter (adapter.input state actions) actions (past := []) PUnit.unit (.arg .head) state
    Port.tail rfl (fun _ => rfl)]
  simp only [bind_assoc, pure_bind, Tuple.get, bind_pure]
  unfold observe
  rw [run_replayEffect]
  cases replay adapter.step state actions
  simp

end Silmaril.SSA.RVSDG.ActionScript.Imports.Proofs
