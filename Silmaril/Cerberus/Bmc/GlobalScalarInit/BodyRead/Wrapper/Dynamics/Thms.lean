module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Defs
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.WrapperDynamics

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper
open Core Core.Dynamics

theorem lookup_saved (s : Shape) (key : s.control.runLabel.key = s.control.saveLabel.key) :
    s.labels.lookup s.control.runLabel = some ([s.control.saved], s.control.savedBody ()) :=
  DynamicsProofs.lookup_saved s key

theorem start_transfer (s : Shape) (file : Program) (fallback : Labels) (m : Mem.Concrete.State)
    (original current : Env) (caller : List Frame) (stable : locationStable s.control.ann.transfer m = true) :
    request file fallback ⟨.effectExpr (s.control.transfer () ()) current, s.returnFrames original caller, m⟩ =
      .next (.pureExpr (s.control.conversion () ()) current)
        (.runLabel s.control.runLabel [] [] current :: s.returnFrames original caller) :=
  DynamicsProofs.start_transfer s file fallback m original current caller stable

theorem jump_saved (s : Shape) (file : Program) (fallback : Labels) (m : Mem.Concrete.State)
    (original current : Env) (caller : List Frame) (v : Val)
    (key : s.control.runLabel.key = s.control.saveLabel.key) :
    request file fallback ⟨.value v,
      .runLabel s.control.runLabel [] [] current :: s.returnFrames original caller, m⟩ =
      .next (.effectExpr (s.control.savedBody ()) (extendEnv [(s.control.saved, v)] current))
        (.procedureReturn s.labels :: caller) :=
  DynamicsProofs.jump_saved s file fallback m original current caller v key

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
    request file fallback ⟨.value v, boundary, m⟩ = .next (.value v) caller :=
  DynamicsProofs.saved_value s file fallback m current caller v stable key

theorem Prepared.global_pointer {file : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Prepared file converter fn o env) :
    (BodyRead.entryEnv p.inner.global env).lookup p.shape.load.globalRef =
      some (.object (.pointer p.pointer)) :=
  DynamicsProofs.global_pointer p

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper
