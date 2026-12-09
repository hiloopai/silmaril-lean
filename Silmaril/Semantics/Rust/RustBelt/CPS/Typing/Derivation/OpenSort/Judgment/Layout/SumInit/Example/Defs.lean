module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.SumInit.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutSumInitExample

open Iris

abbrev Ambient : List VarSort := [.val, .val, .val, .val, .lft]
abbrev Scope := .type :: Ambient

def dstBase : Val Scope := .var (.there .here)
def srcBase : Val Scope := .var (.there (.there .here))
def other : Val Scope := .var (.there (.there (.there .here)))
def receiver : Val Scope := .var (.there (.there (.there (.there .here))))
def lifetime : LftTerm Scope := .var (.there (.there (.there (.there (.there .here)))))
def locals : LocalLifetimes Scope := [(lifetime, [])]

def parameter : Ty Scope := .var .here
def payload : Ty Scope := .product (.cons parameter (.cons (.box .integer) .nil))
def variants : List (Ty Scope) := [.uninit 6, payload]
def variant : SumVariant variants payload := ⟨1, rfl⟩
def sumType : Ty Scope := .sumOf variants

def payloadWidth : LayoutWidth Scope := .sizeOf payload
def sumWidth : LayoutWidth Scope := .sizeOf sumType
def paddingWidth : LayoutWidth Scope := .sub (.sub sumWidth (.cells 1)) payloadWidth
def dstOffset : LayoutWidth Scope := .sizeOf parameter
def dstAllocation : LayoutWidth Scope := .add dstOffset sumWidth
def destination : LayoutPath Scope := ⟨.root dstBase, some dstOffset⟩
def source : LayoutPath Scope := ⟨.root srcBase, none⟩

def writeAccess : LayoutWrite [] locals sumType := .owned dstAllocation (.uninit sumWidth)
def readAccess : LayoutRead [] [] locals payload := .ownMove payloadWidth
def instruction : LayoutInstructionJudgment Scope :=
  variant.memcpyInstruction writeAccess readAccess destination payloadWidth source

def frame : LayoutResources Scope :=
  [.owned ⟨.root dstBase, none⟩ dstAllocation (.typed parameter),
   .plain (.hasty (.root other) (.box (.unique lifetime .integer)))]

def receiverContract : LayoutContinuation Scope :=
  ⟨receiver, locals, 0,
    .owned destination dstAllocation (.typed sumType) ::
    .owned source payloadWidth (.uninit payloadWidth) :: frame⟩

def tail : LetTail Scope :=
  ⟨.anon, .app (.var "k") [], [("k", receiver)], by simp [Binder.names, Binder.name?], rfl⟩

def program : LayoutBodyJudgment Scope :=
  instruction.letBody tail [receiverContract] (frame ++ instruction.input)

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (width : Nat) : Env GF Scope :=
  env.extend (s := .type) ((Ty.uninit width).interp env)

noncomputable def initLayout (env : Env GF Scope) : Nat × Nat × Nat × Nat × Nat :=
  (sumWidth.interp env, payloadWidth.interp env, paddingWidth.interp env,
    dstOffset.interp env, dstAllocation.interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutSumInitExample
