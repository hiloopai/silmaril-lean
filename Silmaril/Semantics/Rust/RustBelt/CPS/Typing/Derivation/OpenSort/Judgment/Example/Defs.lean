module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.JumpExample

open Iris Lifetime Packed
open Operational (Location)

abbrev Scope : List VarSort := [.val, .val, .val, .lft, .type]

def target : Val Scope := .var .here
def base : Val Scope := .var (.there .here)
def frame : Val Scope := .var (.there (.there .here))
def lifetime : LftTerm Scope := .var (.there (.there (.there .here)))
def payload : Ty Scope := .var (.there (.there (.there (.there .here))))
def loan : Ty Scope := .unique lifetime payload
def allocation : Ty Scope := .owned 1 payload

def sourcePath : Path Scope := .offset (.root base) 2
def framePath : Path Scope := .root frame
def paths : Vector (Path Scope) 2 := #v[sourcePath, framePath]
def external : Edges Scope := [(lifetime, .literal static)]
def locals : LocalLifetimes Scope := [(lifetime, [])]

def source : Resources Scope := [.hasty sourcePath loan, .hasty framePath allocation]

def capture : Renaming Scope (vals Scope 2) := fun i => .there (.there i)

def demand : Resources (vals Scope 2) :=
  [.hasty (.root (.var .here)) (loan.rename capture),
   .hasty (.root (.var (.there .here))) (allocation.rename capture)]

def original : Continuation Scope := ⟨target, locals, 2, demand⟩

def reordered : Continuation Scope := ⟨target, locals, 2, demand.reverse⟩

def jump : BodyJudgment Scope := ⟨external, locals, [original], source, .jump target paths⟩

def reorderedJump : BodyJudgment Scope := ⟨external, locals, [reordered], source, .jump target paths⟩

variable {GF : BundledGFunctors} [TypeG GF]

def closedSubstitution (k : Value) (κ : Lft) (l r : Location) : Substitution Scope []
  | _, .here => Atom.literal k
  | _, .there .here => Atom.literal (Value.lit (.loc l))
  | _, .there (.there .here) => Atom.literal (Value.lit (.loc r))
  | _, .there (.there (.there .here)) => Atom.literal κ
  | _, .there (.there (.there (.there .here))) => Ty.boolean
  | _, .there (.there (.there (.there (.there i)))) => nomatch i

noncomputable def exampleEnv (k : Value) (κ : Lft) (l r : Location) : Env GF Scope :=
  Substitution.environment (closedSubstitution k κ l r) Env.empty

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.JumpExample
