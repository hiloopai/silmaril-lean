module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutReadExample

abbrev Ambient : List VarSort := [.val, .val, .val, .lft]
abbrev Scope := .type :: Ambient

def base : Val Scope := .var (.there .here)
def other : Val Scope := .var (.there (.there .here))
def receiver : Val Scope := .var (.there (.there (.there .here)))
def lifetime : LftTerm Scope := .var (.there (.there (.there (.there .here))))
def prefixType : Ty Scope := .var .here
def payload : Ty Scope := .box prefixType
def locals : LocalLifetimes Scope := [(lifetime, [])]

def address : LayoutPath Scope := ⟨.root base, some (.sizeOf prefixType)⟩
def allocation : LayoutWidth Scope := .add (.sizeOf prefixType) (.cells 1)
def readAccess : LayoutRead (Γ := Scope) [] [] locals payload := .ownMove allocation
def instruction : LayoutInstructionJudgment Scope := readAccess.instruction address

def frame : LayoutResources Scope :=
  [.owned ⟨.root base, none⟩ allocation (.typed prefixType),
   .plain (.hasty (.root other) (.box (.unique lifetime .integer)))]

def receiverContract : LayoutContinuation Scope :=
  ⟨receiver, locals, 1, instruction.output ++ frame.subst Substitution.weakenVal⟩

def tail : LetTail Scope where
  binder := .named "loaded"
  body := .app (.var "k") [.var "loaded"]
  captures := [("k", receiver)]
  fresh := by simp [Binder.names, Binder.name?]
  closed := rfl

def program : LayoutBodyJudgment Scope :=
  instruction.letBody tail [receiverContract] (frame ++ instruction.input)

open Iris
variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (width : Nat) : Env GF Scope :=
  env.extend (s := .type) ((Ty.uninit width).interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutReadExample
