module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Alloc.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.External.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample

open Iris

abbrev Ambient : List VarSort := [.val, .val, .val, .val, .lft, .lft]
abbrev Scope := .type :: Ambient
abbrev ReturnScope := .val :: Scope

def callee : Val Scope := .var (.there .here)
def argument : Val Scope := .var (.there (.there .here))
def receiver : Val Scope := .var (.there (.there (.there .here)))
def unrelated : Val Scope := .var (.there (.there (.there (.there .here))))
def short : LftTerm Scope := .var (.there (.there (.there (.there (.there .here)))))
def long : LftTerm Scope := .var (.there (.there (.there (.there (.there (.there .here))))))
def external : Edges Scope := [(short, long)]
def locals : LocalLifetimes Scope := [(short, [])]

def payload {Γ : List VarSort} (outer : Ty Γ) (κ : LftTerm Γ) : Ty Γ :=
  .product (.cons outer (.cons (.shared κ .integer) .nil))

def sourceType : Ty Scope := payload (.var .here) long
def targetType : Ty Scope := payload (.var .here) short

def signature : CallSignature Scope 1 1 :=
  let ty := payload (.var (.there .here)) (.var .here)
  ⟨.cons ty .nil, ty, []⟩

def slots : SlotRequirements Scope := fun i => by
  cases i with
  | here => exact some .empty
  | there _ => exact none

def calleePath : LayoutPath Scope := ⟨.root callee, none⟩
def argumentPath : LayoutPath Scope := ⟨.root argument, none⟩
def site : LayoutCallSite Scope 1 1 := ⟨calleePath, #v[argumentPath], receiver, #v[short]⟩

def callable : LayoutResource Scope := calleePath.hasty signature.type
def linear : LayoutResource Scope := .owned ⟨.root unrelated, none⟩ (.cells 1) (.typed .integer)
def frame : LayoutResources Scope := [callable, linear]
def input : LayoutResources Scope := frame ++ [argumentPath.hasty (.box sourceType)]

def returnPath : LayoutPath ReturnScope := ⟨.root (.var .here), none⟩
def returnType : Ty ReturnScope := targetType.subst Substitution.weakenVal

/-- This delete is available to the continuation at the actual returned
pointer. The instruction's input uses the full allocation width. -/
def returnedDelete : LayoutInstructionJudgment ReturnScope :=
  let size : LayoutWidth ReturnScope := .sizeOf returnType
  deleteInstruction (external.replace Substitution.weakenVal) (locals.replace Substitution.weakenVal)
    returnPath size size (.typed returnType)

def contract : LayoutContinuation Scope :=
  ⟨receiver, locals, 1, returnedDelete.input ++ frame.subst Substitution.weakenVal⟩

def program : LayoutBodyJudgment Scope := ⟨external, locals, [contract], input, site.code⟩

def instantiateType (width : Nat) : Substitution Scope Ambient :=
  Substitution.single (b := .type) (.uninit width)

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (width : Nat) : Env GF Scope :=
  env.extend (s := .type) ((Ty.uninit width).interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBoxSubtypeExample
