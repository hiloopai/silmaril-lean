module

public import Silmaril.Wasm.Execution.ForthEngine.Session.Defs
public import Silmaril.Wasm.Execution.ForthLinked.Spec

/-! # Session semantics of the packed interpreter with a supplied word -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Session.Linked

open Core SingleThreaded SingleThreaded.Det
open ForthVM (Cell)
variable {H : Type}

/-- Packed program and initial cell. -/
abbrev Input := Cell × Cell

def encode (q : Input) : Request := ⟨"eval", [.i32 q.1, .i32 q.2]⟩

/-- Use the independent packed instruction semantics. Only opcode seven
invokes the provider. The interpreter's Wasm code plays no role here. -/
def eval (P : Numerics.Profile) (host : HostSemantics H) (a : Nat) : Transition (Store H) Input Reply :=
  fun s q t r => ∃ res, ForthLinked.Runs P host a s q.1 (.one q.2) t res ∧ r = .done res

/-- A provider call has a finite witness, restores the invariant even on
abrupt returns and returns exactly one i32 on normal completion. -/
def Reusable (o : GrowOracle) (a : Nat) (I : Store H → Prop) : Prop :=
  ∀ s x, I s → ∃ t r, Steps (profile o) noHost (invoke s a [.i32 x]) ⟨t, {}, Result.toAdmin r⟩ ∧
    I t ∧ ((∃ y, r = .values [.i32 y]) ∨ r = .trap ∨ ∃ exn, r = .throw exn)

/-- The provider and the interpreter see the same state. -/
def Rep (a b : Nat) (I : Store H → Prop) (s t : Store H) : Prop :=
  s = t ∧ ForthLinked.Installed t a b ∧ I t

def expected (e : ForthLinked.Example) (q : Input) : Reply :=
  .done (.values [.i64 (ForthLinked.pureSpec e.apply q.1 q.2)])

end Silmaril.Wasm.Execution.ForthEngine.Session.Linked
