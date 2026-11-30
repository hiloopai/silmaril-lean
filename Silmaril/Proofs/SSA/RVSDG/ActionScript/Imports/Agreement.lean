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
    (rest : Term (signature adapter.Name).Opcode args (past ++ [statePorts adapter.Name])
      sigs (statePorts adapter.Name))
    (entry : Tuple adapter.Val args) (locals : Locals adapter.Val past) :
    ((signature adapter.Name).bind name wires rest).toGraph.evalWith
        (evalShape adapter.runOpcode) entry locals = (do
      let output ← adapter.runNamed name (wires.read entry locals)
      rest.toGraph.evalWith (evalShape adapter.runOpcode) entry (locals.snoc output)) := by
  change (rest.toGraph.prepend _ _).evalWith _ _ _ = _
  cases rest.toGraph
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

private theorem read_call {args : Ports (PortType adapter.Name Unit)}
    {past : List (Ports (PortType adapter.Name Unit))}
    (entry : Tuple adapter.Val args) (locals : Locals adapter.Val past)
    (stateWire : Origin args past (.state ())) (state : State)
    (name : adapter.Name) (operandPort : Port args (.value name)) (operand : adapter.Operand name)
    (hstate : (Wires.read (.cons stateWire .nil) entry locals).get .head = state)
    (hoperand : entry.get operandPort = operand) :
    Wires.read (users := ((signature adapter.Name).profile name).inputs)
      (.cons stateWire (.cons (.arg operandPort) .nil)) entry locals =
      .cons state (.cons operand .nil) := by
  have mk : ∀ (s₁ s₂ : State) (o₁ o₂ : adapter.Operand name), s₁ = s₂ → o₁ = o₂ →
      (.cons s₁ (.cons o₁ .nil) :
        Tuple adapter.Val ((signature adapter.Name).profile name).inputs) =
      .cons s₂ (.cons o₂ .nil) := by
    rintro _ _ _ _ rfl rfl; rfl
  cases stateWire with
  | arg p => exact mk _ _ _ _ hstate hoperand
  | output i p => exact mk _ _ _ _ hstate hoperand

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
    have hstep := eval_bind adapter (adapter.encode action).1
      (.cons stateWire (.cons (.arg (source .head)) .nil))
      (termFrom (adapter.names rest)
        (.output (lastIndex (statePorts adapter.Name) past) (lastPort .head past))
        (fun p => source (.tail p)))
      entry locals
    have hread := read_call adapter entry locals stateWire state
      (adapter.encode action).1 (source .head) (adapter.encode action).2 hstate (hsource .head)
    have hrun : adapter.runNamed (adapter.encode action).1
        (.cons state (.cons (adapter.encode action).2 .nil)) = (do
          let next ← record (adapter.step state action)
          pure (.cons next .nil)) := by
      change (do
        let next ← record (adapter.step state
          (adapter.decode (adapter.encode action).1 (adapter.encode action).2))
        pure (.cons next .nil : Tuple adapter.Val (statePorts adapter.Name))) = _
      rw [adapter.decode_encode]
    refine hstep.trans ?_
    rw [hread, hrun]
    simp only [bind_assoc, pure_bind, replayEffect]
    congr 1
    funext next
    exact ih _ _ next (fun p => source (.tail p)) (read_next adapter entry past locals next)
      (fun p => hsource (.tail p))

theorem run_eq_replay (state : State) (actions : List Action) :
    adapter.run state actions = replay adapter.step state actions := by
  have heval :
      runGraph adapter.runOpcode (lower (adapter.names actions)) (adapter.input state actions) =
      (do let final ← replayEffect adapter.step state actions; pure (.cons final .nil)) :=
    eval_from adapter (adapter.input state actions) actions (past := [])
      PUnit.unit (.arg .head) state Port.tail rfl (fun _ => rfl)
  have hcomp : (do
      let output ←
        runGraph adapter.runOpcode (lower (adapter.names actions)) (adapter.input state actions)
      pure (output.get .head)) = replayEffect adapter.step state actions := by
    rw [heval]
    simp only [bind_assoc, pure_bind]
    have hget : ∀ final : State,
        (pure ((Tuple.cons final .nil : Tuple adapter.Val (statePorts adapter.Name)).get .head) :
          Effect Observation Fault State) = pure final := fun _ => rfl
    simp only [hget, bind_pure]
  change observe _ = _
  rw [hcomp]
  unfold observe
  rw [run_replayEffect]
  cases replay adapter.step state actions
  simp

end Silmaril.SSA.RVSDG.ActionScript.Imports.Proofs
