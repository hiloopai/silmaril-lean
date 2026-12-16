module

public import Silmaril.Calculi.SSABridge.Dataflow.Defs
public import Silmaril.Semantics.ElgotMonads.Parallel.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Typed.Defs

/-! # A separating powerset model for open dataflow -/

@[expose] public section

namespace Silmaril.Calculi.SSABridge.Dataflow

open Isotope

/-- Every reply retains the argument, the opcode and a fresh choice of one bit.
Two independent requests can differ even when their arguments coincide. -/
inductive Value (P E : Type)
  | input (second : Bool)
  | node (f : P) (a b : Value P E)
  | reply (e : E) (bit : Bool) (arg : Value P E)

variable {P E : Type}

def answers (e : E) (x : Value P E) : SetM (Value P E) :=
  {v | ∃ bit, v = .reply e bit x}

/-- Ordered pairs take a Cartesian product of outcomes. Sharing takes the diagonal. -/
def Plan.outcomes : Plan P E → SetM (Value P E)
  | .input i => Pure.pure (.input i)
  | .request e a => a.outcomes >>= answers e
  | .node f a b | .fork f a b =>
    a.outcomes >>= fun x => b.outcomes >>= fun y => Pure.pure (.node f x y)
  | .share f a => a.outcomes >>= fun x => Pure.pure (.node f x x)

/-- Resolve all choices to the same bit. Both resolutions are possible. -/
def Plan.sample (bit : Bool) : Plan P E → Value P E
  | .input i => .input i
  | .request e a => .reply e bit (a.sample bit)
  | .node f a b | .fork f a b => .node f (a.sample bit) (b.sample bit)
  | .share f a => .node f (a.sample bit) (a.sample bit)

namespace Model

variable (P E)

abbrev atom (_ : Unit) := Value P E

def instructions (right : Bool) : Semantics.InstructionModel (Ty.denote (atom P E)) (Op (sig P E)) SetM where
  eval
    | .pure f, p => pure (.node f p.1 p.2)
    | .imp (.read e), x => answers e x
    | .imp .start, _ => pure (.input true)
    | .imp .select, _ => pure (if right then .inr (.input false) else .inl (.input false))
    | .imp .step, x => pure (.inl x)

theorem respectsPure (right : Bool) : (instructions P E right).RespectsPure (ε := Bool) := by
  rintro (f | e) h
  · exact ⟨fun p => .node f p.1 p.2, fun _ => rfl⟩
  · cases h

def inputs : Semantics.BoundEnv (Ty.denote (atom P E)) β :=
  Fin.cases (.input false) (Fin.cases (.input true) (fun i => i.elim0))

open LetIter.ProofRelevant.Semantics

/-- Use the library's structural type interpretation also for proof-relevant typing. -/
@[reducible] def types : TypeModel (Ty Unit) :=
  @LambdaSSA.Semantics.Interaction.Typed.typeModel Unit ⟨atom P E⟩

@[reducible] def nativeInstructions (right : Bool) :
    letI := types P E
    InstructionModel (Op (sig P E)) (Ty Unit) Bool SetM := by
  letI := types P E
  exact {
    denote := (instructions P E right).eval
    denotePure
      | .pure f, _ => fun p => .node f p.1 p.2
      | .imp _, h => nomatch h
    denote_pure
      | .pure _, _, _ => rfl
      | .imp _, h, _ => nomatch h
  }

variable {P E}

def iterRun (right : Bool) (a : Plan P E) : SetM (Value P E) :=
  (derivation a.source).denote (Ty.denote (atom P E)) (instructions P E right)
    (fun x => x.elim) (inputs P E)

def parRun (right : Bool) (a : Plan P E) : SetM (Value P E) :=
  letI := types P E
  letI := nativeInstructions P E right
  LetParIter.denote (ε := Bool) Elgot.Nondet.parallelPairing a.typing
    PUnit.unit ((PUnit.unit, .input true), .input false)

end Model
end Silmaril.Calculi.SSABridge.Dataflow
