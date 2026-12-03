module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Inclusion.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutConversionExample

open Iris

abbrev Ambient : List VarSort := [.val, .val, .val, .lft, .lft]
abbrev Scope := .type :: Ambient

def storage : Val Scope := .var (.there .here)
def unrelated : Val Scope := .var (.there (.there .here))
def receiver : Val Scope := .var (.there (.there (.there .here)))
def short : LftTerm Scope := .var (.there (.there (.there (.there .here))))
def long : LftTerm Scope := .var (.there (.there (.there (.there (.there .here)))))
def external : Edges Scope := [(short, long)]
def locals : LocalLifetimes Scope := [(short, [])]

def outer : Ty Scope := .var .here
def pointee : Ty Scope := .shared short outer
def address : LayoutPath Scope := ⟨.root storage, some (.sizeOf outer)⟩

def original : LayoutResource Scope := .hasty address (.shared long pointee)
def linear : LayoutResource Scope := .owned ⟨.root unrelated, none⟩ (.cells 1) (.typed .integer)
def frame : LayoutResources Scope := [linear, original]

def readAccess : LayoutRead [] external locals pointee :=
  .sharedCopy short (.sharedCopy short outer) (.localEntry List.mem_cons_self (fun _ h => nomatch h))

def instruction : LayoutInstructionJudgment Scope := readAccess.instruction address

def contract : LayoutContinuation Scope :=
  ⟨receiver, locals, 1, instruction.output ++ frame.subst Substitution.weakenVal⟩

def tail : LayoutLetTail Scope :=
  ⟨.named "loaded", .app (.var "k") [.var "loaded"], [("k", .inl receiver)], by decide, rfl⟩

def jump : LayoutCode (.val :: Scope) :=
  .jump (receiver.replace Substitution.weakenVal) #v[.root (.var .here)]

def program : LayoutBodyJudgment Scope := instruction.letLayoutBody tail [contract] frame

def instantiateType (width : Nat) : Substitution Scope Ambient :=
  Substitution.single (b := .type) (.uninit width)

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (width : Nat) : Env GF Scope :=
  env.extend (s := .type) ((Ty.uninit width).interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutConversionExample
