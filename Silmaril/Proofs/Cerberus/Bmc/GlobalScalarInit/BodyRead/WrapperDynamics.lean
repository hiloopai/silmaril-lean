module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.DynamicsProofs
open Core Core.Dynamics

theorem lookup_saved (s : Shape) (key : s.control.runLabel.key = s.control.saveLabel.key) :
    s.labels.lookup s.control.runLabel = some ([s.control.saved], s.control.savedBody ()) := by
  have hs : saves s.dynamics = [(s.control.saveLabel, [s.control.saved], s.control.savedBody ())] := rfl
  rw [Shape.labels, hs]
  change Finmap.lookup (MapKey.key s.control.runLabel)
    ((∅ : Labels).insert s.control.saveLabel ([s.control.saved], s.control.savedBody ())) = _
  rw [show MapKey.key s.control.runLabel = MapKey.key s.control.saveLabel from key]
  exact Map.lookup_insert _ _ _

/-- The result scope is installed while the old environment remains in both
pending strong frames. The location test is used before entering conversion. -/
theorem start_transfer (s : Shape) (file : Program) (fallback : Labels) (m : Mem.Concrete.State)
    (original current : Env) (caller : List Frame) (stable : locationStable s.control.ann.transfer m = true) :
    request file fallback ⟨.effectExpr (s.control.transfer () ()) current, s.returnFrames original caller, m⟩ =
      .next (.pureExpr (s.control.conversion () ()) current)
        (.runLabel s.control.runLabel [] [] current :: s.returnFrames original caller) := by
  let c := s.control
  let next := Core.Dynamics.Control.pureExpr (c.conversion () ()) current
  let k := Frame.runLabel c.runLabel [] [] current :: s.returnFrames original caller
  let focus := (Core.SeqReach.focusMemory c.ann.transfer m).currentLocation
  simp only [request, Control.transfer, requestAux, awaitsScheduling]
  change (match (if focus == m.currentLocation then Request.next next k
      else .next (.setLocation focus next) k) with
    | .next (.jumping sym vs env) tail => jump fallback sym vs env tail
    | r => r) = _
  have h : (focus == m.currentLocation) = true := stable
  simp [h, next, k, c]

theorem jump_saved (s : Shape) (file : Program) (fallback : Labels) (m : Mem.Concrete.State)
    (original current : Env) (caller : List Frame) (v : Val)
    (key : s.control.runLabel.key = s.control.saveLabel.key) :
    request file fallback ⟨.value v,
      .runLabel s.control.runLabel [] [] current :: s.returnFrames original caller, m⟩ =
      .next (.effectExpr (s.control.savedBody ()) (extendEnv [(s.control.saved, v)] current))
        (.procedureReturn s.labels :: caller) := by
  simp only [request, Shape.returnFrames]
  rw [requestAux.eq_def]
  simp [awaitsScheduling, requestJump, hasBoundary, jump, jumpDestination, procedureContext, lookup_saved s key]

theorem saved_value (s : Shape) (file : Program) (fallback : Labels) (m : Mem.Concrete.State)
    (current : Env) (caller : List Frame) (v : Val)
    (stable : locationStable s.control.ann.savedBody m = true)
    (key : s.control.saved.key = s.control.returned.key) :
    let returned := extendEnv [(s.control.saved, v)] current
    let expr : PE := .mk s.control.ann.savedValue () (.sym s.control.returned)
    let boundary := Frame.procedureReturn s.labels :: caller
    request file fallback ⟨.effectExpr (s.control.savedBody ()) returned, boundary, m⟩ =
      .next (.pureExpr expr returned) (.diagnosticLocation m.currentLocation :: boundary) ∧
    request file fallback ⟨.pureExpr expr returned, .diagnosticLocation m.currentLocation :: boundary, m⟩ =
      .next (.value v) (.diagnosticLocation m.currentLocation :: boundary) ∧
    request file fallback ⟨.value v, .diagnosticLocation m.currentLocation :: boundary, m⟩ =
      .next (.value v) boundary ∧
    request file fallback ⟨.value v, boundary, m⟩ = .next (.value v) caller := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · let c := s.control
    let env := extendEnv [(c.saved, v)] current
    let next := Core.Dynamics.Control.pureExpr (.mk c.ann.savedValue () (.sym c.returned)) env
    let k := Frame.diagnosticLocation m.currentLocation :: .procedureReturn s.labels :: caller
    let focus := (Core.SeqReach.focusMemory c.ann.savedBody m).currentLocation
    simp only [request, Control.savedBody, requestAux, awaitsScheduling]
    change (match (if focus == m.currentLocation then Request.next next k
        else .next (.setLocation focus next) k) with
      | .next (.jumping sym vs env) tail => jump fallback sym vs env tail
      | r => r) = _
    have h : (focus == m.currentLocation) = true := stable
    simp [h, next, k, env, c]
  · have h : (extendEnv [(s.control.saved, v)] current).lookup s.control.returned = some v := by
      change Finmap.lookup (MapKey.key s.control.returned) (current.insert s.control.saved v) = _
      rw [show MapKey.key s.control.returned = MapKey.key s.control.saved from key.symm]
      exact Map.lookup_insert _ _ _
    simp [request, requestAux, awaitsScheduling, h]
  · simp [request, requestAux, awaitsScheduling]
  · simp [request, requestAux, awaitsScheduling]

theorem global_pointer {file : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Prepared file converter fn o env) :
    (BodyRead.entryEnv p.inner.global env).lookup p.shape.load.globalRef =
      some (.object (.pointer p.pointer)) := by
  obtain ⟨_, h, he⟩ := (BodyRead.read_pointer_iff _ _ _ _).mp p.inner.checked
  rw [Prepared.pointer, he, ← p.inner_load]
  exact h

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.DynamicsProofs
