module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample

open Lifetime
open Operational (Location)

abbrev Scope : List VarSort := [.val, .val, .val, .lft, .lft, .type]

def receiver : Val Scope := .var .here
def base : Val Scope := .var (.there .here)
def frame : Val Scope := .var (.there (.there .here))
def outer : LftTerm Scope := .var (.there (.there (.there .here)))
def loan : LftTerm Scope := .var (.there (.there (.there (.there .here))))
def frameType : Ty Scope := .var (.there (.there (.there (.there (.there .here)))))

def external : Edges Scope := [(loan, outer)]
def locals : LocalLifetimes Scope := [(outer, []), (loan, [])]

def signature : CallSignature Scope 1 1 :=
  let borrowed : Ty (lfts Scope 1) := .unique (.var .here) .boolean
  ⟨.cons borrowed .nil, borrowed,
    [(.var (.there .here), outer.rename (fun i => .there (.there i)))]⟩

def identityBody : Expr := .app (.var "return") [.var "owned"]
def identity : Value := .recursive .anon [.named "return", .named "owned"] identityBody rfl

def site : CallSite Scope 1 1 :=
  ⟨.root (.literal identity), Vector.singleton (.offset (.root base) 2), receiver,
    Vector.singleton loan⟩

def callable : Resource Scope := .hasty site.callee signature.type
def argument : Resource Scope := .hasty (.offset (.root base) 2) (.box (.unique loan .boolean))
def framed : Resource Scope := .hasty (.root frame) (.box frameType)
def source : Resources Scope := [callable, framed, argument]
def residual : Resources Scope := [callable, framed]

def demand : Resources (.val :: Scope) :=
  let weaken : Renaming Scope (.val :: Scope) := fun i => .there i
  [callable.subst (fun {s} i => Term.var s (.there i)),
    .hasty (.root (.var .here)) (.box (.unique (loan.rename weaken) .boolean)),
    framed.subst (fun {s} i => Term.var s (.there i))]

def continuation : Continuation Scope := ⟨receiver, locals, 1, demand⟩
def callBody : BodyJudgment Scope := ⟨external, locals, [continuation], source, site.code⟩
def identityCallBody : BodyJudgment Scope :=
  ⟨external, locals, [continuation], [framed, argument], site.code⟩

def closing (k : Value) (p q : Location) (ambient selected : Lft) : Substitution Scope []
  | _, .here => Atom.literal k
  | _, .there .here => Atom.literal (.lit (.loc p))
  | _, .there (.there .here) => Atom.literal (.lit (.loc q))
  | _, .there (.there (.there .here)) => Atom.literal ambient
  | _, .there (.there (.there (.there .here))) => Atom.literal selected
  | _, .there (.there (.there (.there (.there .here)))) => Ty.boolean
  | _, .there (.there (.there (.there (.there (.there i))))) => nomatch i

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.CallExample
