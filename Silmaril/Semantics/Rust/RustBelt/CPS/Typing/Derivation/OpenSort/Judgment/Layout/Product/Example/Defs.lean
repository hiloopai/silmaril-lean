module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutProductExample

open Iris

abbrev Ambient : List VarSort := [.val, .val, .val, .lft]
abbrev Scope := .type :: Ambient

def base : Val Scope := .var (.there .here)
def other : Val Scope := .var (.there (.there .here))
def caller : Val Scope := .var (.there (.there (.there .here)))
def lifetime : LftTerm Scope := .var (.there (.there (.there (.there .here))))
def locals : LocalLifetimes Scope := [(lifetime, [])]

def parameter : Ty Scope := .var .here
def fieldType : Ty Scope := .shared lifetime parameter
def fields : LayoutTypes Scope :=
  .cons (.plain parameter) (.cons (.product .nil) (.cons (.plain fieldType) (.cons (.plain (.box .integer)) .nil)))
def allocation : LayoutWidth Scope := fields.width
def mode : LayoutProductMode Scope := .owned allocation
def productPath : LayoutPath Scope := ⟨.root base, none⟩

def places : List (LayoutPath Scope × LayoutType Scope) :=
  fields.places productPath.base (.cells 0)
def index : Fin (mode.fields productPath fields).length := ⟨2, by decide⟩
def readPath : LayoutPath Scope := places[2].1
def remainder : LayoutResources Scope := (mode.fields productPath fields).eraseIdx index.val

def whole : LayoutResource Scope := mode.whole productPath fields
def frame : LayoutResources Scope :=
  [.plain (.hasty (.root other) (.box (.unique lifetime .integer)))]

def readAccess : LayoutRead [] [] locals fieldType :=
  .ownCopy allocation (.sharedCopy lifetime parameter)
def readInstruction : LayoutInstructionJudgment Scope := readAccess.instruction readPath

def receiver : LayoutContinuation Scope :=
  ⟨caller, locals, 1,
    whole.subst Substitution.weakenVal ::
      .plain (.hasty (.root (.var .here)) (fieldType.subst Substitution.weakenVal)) ::
      frame.subst Substitution.weakenVal⟩

def tail : LetTail Scope :=
  ⟨.named "n", .app (.var "k") [.var "n"], [("k", caller)], by decide, rfl⟩

def program : LayoutBodyJudgment Scope :=
  readInstruction.letBody tail [receiver] (whole :: frame)

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (n : Nat) : Env GF Scope :=
  env.extend (s := .type) ((Ty.uninit n).interp env)

noncomputable def fieldLayout (env : Env GF Scope) : Nat × Nat × Nat :=
  ((places[1].1.offset.getD (.cells 0)).interp env,
    (readPath.offset.getD (.cells 0)).interp env, allocation.interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutProductExample
