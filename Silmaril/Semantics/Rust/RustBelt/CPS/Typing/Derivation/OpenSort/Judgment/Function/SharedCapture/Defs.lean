module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Function.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SharedCaptureExample

abbrev Scope : List VarSort := [.val, .lft, .type]

def address : Val Scope := .var .here
def loan : LftTerm Scope := .var (.there .here)
def outerVar : Var Scope .type := .there (.there .here)
def outer : Ty Scope := .var outerVar

def localLifetimes : LocalLifetimes Scope := [(loan, [])]

/-- Lend the capture lifetime using the fresh call token. The boxed
argument and result use an arbitrary outer type. -/
def signature : CallSignature Scope 0 1 :=
  ⟨.cons outer .nil, outer, [(.var .here, loan.rename (fun i => .there i))]⟩

def resourcesFor (payload : Ty Scope) : Resources Scope := [.hasty (.root address) (.shared loan payload)]

def resources : Resources Scope := resourcesFor .boolean

/-- Read through the lexically captured reference, then pass the boxed
argument to the actual return continuation. -/
def closure : FunctionIntro Scope 1 where
  self := .anon
  ret := "return"
  params := #v[.named "arg"]
  body := .letIn .anon (.read .na1 (.var "captured")) (.app (.var "return") [.var "arg"])
  captures := [("captured", address)]
  fresh := by simp [Binder.names, Binder.name?]
  closed := by simp [Expr.letIn, Expr.Closed, Expr.isClosed, Expr.areClosed, Binder.names, Binder.name?]

def copyOnly : TraitContext Scope := [(.copy, outerVar)]

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.SharedCaptureExample
