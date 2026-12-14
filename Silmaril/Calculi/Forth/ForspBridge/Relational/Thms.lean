module

public import Silmaril.Calculi.Forth.ForspBridge.Thms
public import Silmaril.Calculi.Forth.ForspBridge.Relational.Defs
public import Silmaril.Calculi.Forth.Denotation.Relational.Thms
import Silmaril.Proofs.Calculi.Forth.ForspBridge.Relational

/-! # Operational adequacy for arbitrary primitive relations -/

public section
namespace Silmaril.Calculi.Forth.ForspBridge
open ForspTyped.Partial (result)

variable {A N P W : Type} (T : Embedding.Target A N P) (spec : Effects.PrimSpec A P W)

theorem liftSpec_user (p : P) (s : Effects.Store A W) (a : (Host A N P W).Reply) :
    liftSpec T spec (.user p) (store T s) a ↔ ∃ r, spec p s r ∧ inject T.env r = a :=
  Proofs.allowed T spec p s a

/-- Lifting a deterministic specification gives exactly the executable host handler. -/
theorem liftSpec_graph (h : Effects.Handler A P W) :
    liftSpec T (Effects.graph h) = Forsp.graph (forward (m := Id) T h) :=
  Proofs.liftedGraph T h

variable [DecidableEq N] (c : Effects.Config A N P W)

/-- Both directions compare independent executions, including faulting stores. -/
theorem exec_iff (r : Effects.Reply A W) :
    Effects.Exec (source T) spec c r ↔
      ∃ o, (∃ n, Forsp.Runs rules (liftSpec T spec) n (config T c) (result o)) ∧ Represents T r o :=
  Proofs.execIff T spec c r

/-- No raw exit is lost by restricting the comparison to related stores. -/
theorem reflects {o : Exit A N P W} {n : Nat}
    (hr : Forsp.Runs rules (liftSpec T spec) n (config T c) (result o)) :
    ∃ r, Represents T r o ∧ Effects.Exec (source T) spec c r := by
  obtain ⟨r, ho⟩ := Proofs.validExit T spec c hr
  exact ⟨r, ho, (exec_iff T spec c r).mpr ⟨o, ⟨n, hr⟩, ho⟩⟩

/-- Blocking and divergence are observed after hiding administrative requests. -/
theorem compiled_mayBlock_iff :
    Denotation.MayBlock spec (compiledTree T c) ↔
      ∃ n d, Effects.Runs (source T) spec n c (.inr d) ∧ Effects.Stuck (source T) spec d := by
  rw [compiledTree_eq, Denotation.mayBlock_iff]

theorem compiled_mayDiverge_iff :
    Denotation.MayDiverge spec (compiledTree T c) ↔ Effects.Diverges (source T) spec c := by
  rw [compiledTree_eq, Denotation.mayDiverge_iff]

end Silmaril.Calculi.Forth.ForspBridge
