module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Write.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutWriteExample

open Iris

abbrev Ambient : List VarSort := [.val, .val, .val, .val, .lft]
abbrev Scope := .type :: Ambient

def base : Val Scope := .var (.there .here)
def supplied : Val Scope := .var (.there (.there .here))
def other : Val Scope := .var (.there (.there (.there .here)))
def receiver : Val Scope := .var (.there (.there (.there (.there .here))))
def lifetime : LftTerm Scope := .var (.there (.there (.there (.there (.there .here)))))
def locals : LocalLifetimes Scope := [(lifetime, [])]

def prefixType : Ty Scope := .var .here
def payload : Ty Scope := .box prefixType
def destination : LayoutPath Scope := ⟨.root base, some (.sizeOf prefixType)⟩
def rhs : LayoutPath Scope := ⟨.root supplied, none⟩
def allocation : LayoutWidth Scope := .add (.sizeOf prefixType) (.cells 1)

def writeAccess : LayoutWrite [] locals payload := .owned allocation (.uninit (.cells 1))
def instruction : LayoutInstructionJudgment Scope := writeAccess.instruction destination rhs

def frame : LayoutResources Scope :=
  [.owned ⟨.root base, none⟩ allocation (.typed prefixType),
   .plain (.hasty (.root other) (.box (.unique lifetime .integer)))]

def receiverContract : LayoutContinuation Scope :=
  ⟨receiver, locals, 0, writeAccess.output destination :: frame⟩

def tail : LetTail Scope :=
  ⟨.anon, .app (.var "k") [], [("k", receiver)], by simp [Binder.names, Binder.name?], rfl⟩

def program : LayoutBodyJudgment Scope :=
  instruction.letBody tail [receiverContract] (frame ++ instruction.input)

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (width : Nat) : Env GF Scope :=
  env.extend (s := .type) ((Ty.uninit width).interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutWriteExample
