module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Lifetime.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LifetimeExample

abbrev Scope : List VarSort := [.val, .val, .val, .lft, .type]
abbrev LoanScope := .lft :: Scope
abbrev ResultScope := .val :: LoanScope

def target : Val Scope := .var .here
def owner : Val Scope := .var (.there .here)
def other : Val Scope := .var (.there (.there .here))
def parent : LftTerm Scope := .var (.there (.there (.there .here)))
def payload : Ty Scope := .var (.there (.there (.there (.there .here))))

def locals : LocalLifetimes Scope := [(parent, [])]
def boxedInt : Resource Scope := .hasty (.root owner) (.box .integer)
def frame : Resource Scope := .hasty (.root other) (.box payload)


def receiver : Continuation Scope :=
  let capture : Renaming Scope (vals Scope 3) := fun i => .there (.there (.there i))
  ⟨target, locals, 3,
    [.hasty (.root (.var .here)) .integer,
     .hasty (.root (.var (.there .here))) (.box .integer),
     .hasty (.root (.var (.there (.there .here)))) (.box (payload.rename capture))]⟩

def readCode : Code Scope := .template (.read .na1 (.var "owner")) [("owner", owner)] rfl

def readTail : LetTail Scope where
  binder := .named "loaded"
  body := .letIn .anon endLifetimeExpr (.app (.var "k") [.var "loaded", .var "owner", .var "other"])
  captures := [("k", target), ("owner", owner), ("other", other)]
  fresh := by simp [Binder.names, Binder.name?]
  closed := rfl

def beforeNew : BodyJudgment Scope :=
  ⟨[], locals, [receiver], [boxedInt, frame], .letIn readCode readTail⟩

def program : BodyJudgment Scope := { beforeNew with code := .newLifetime beforeNew.code }

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LifetimeExample
