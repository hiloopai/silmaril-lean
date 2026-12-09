module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.LetCont.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LetContExample

open Iris Lifetime
open Operational (Location)

abbrev Scope : List VarSort := [.val, .val, .lft, .type]

def input : Val Scope := .var .here
def frame : Val Scope := .var (.there .here)
def κ : LftTerm Scope := .var (.there (.there .here))
def payload : Ty Scope := .var (.there (.there (.there .here)))
def locals : LocalLifetimes Scope := [(κ, [])]
def resources : Resources Scope :=
  [.hasty (.root input) (.owned 1 payload), .hasty (.root frame) (.owned 1 .boolean)]

def binding : LetCont Scope where
  name := .named "loop"
  params := [.named "arg", .anon]
  captures := [("input", input), ("frame", frame)]
  recursiveBody := .app (.var "loop") [.var "arg", .var "frame"]
  enclosingBody := .app (.var "loop") [.var "input", .var "frame"]
  fresh := by decide
  recursiveClosed := by decide
  enclosingClosed := by decide

/-- The first resource is attached to the first actual argument. The
second resource is an ambient capture that stays owned across every jump. -/
def contract : LetCont.Contract Scope binding.params.length where
  entry := locals
  demand :=
    [.hasty (.root (.var .here)) (.owned 1 (payload.subst (Substitution.weakenVals Scope 2))),
     .hasty (.root (frame.replace (Substitution.weakenVals Scope 2))) (.owned 1 .boolean)]

def loop : BodyJudgment Scope := ⟨[], locals, [], resources, binding.code⟩

def instantiate (p q : Location) (lifetime : Lft) : Substitution Scope []
  | _, .here => Atom.literal (.lit (.loc p))
  | _, .there .here => Atom.literal (.lit (.loc q))
  | _, .there (.there .here) => Atom.literal lifetime
  | _, .there (.there (.there .here)) => Ty.boolean
  | _, .there (.there (.there (.there i))) => nomatch i

def recur (q : Location) : Expr :=
  .recursive (.named "loop") [.named "arg", .anon] (.app (.var "loop") [.var "arg", .lit (.loc q)])

def reentry (p q : Location) : Expr :=
  .app (recur q) [.lit (.loc p), .lit (.loc q)]

def program (p q : Location) : Expr :=
  .letCont (.named "loop") [.named "arg", .anon]
    (.app (.var "loop") [.var "arg", .lit (.loc q)])
    (.app (.var "loop") [.lit (.loc p), .lit (.loc q)])

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LetContExample
