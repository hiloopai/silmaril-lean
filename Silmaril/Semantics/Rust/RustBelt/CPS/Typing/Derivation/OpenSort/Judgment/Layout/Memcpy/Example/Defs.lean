module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Memcpy.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutMemcpyExample

open Iris

abbrev Ambient : List VarSort := [.val, .val, .val, .val, .lft]
abbrev Scope := .type :: Ambient

def dstBase : Val Scope := .var (.there .here)
def srcBase : Val Scope := .var (.there (.there .here))
def other : Val Scope := .var (.there (.there (.there .here)))
def receiver : Val Scope := .var (.there (.there (.there (.there .here))))
def lifetime : LftTerm Scope := .var (.there (.there (.there (.there (.there .here)))))
def locals : LocalLifetimes Scope := [(lifetime, [])]

def prefixType : Ty Scope := .var .here
def payload : Ty Scope := .product (.cons prefixType (.cons (.box .integer) .nil))
def copyWidth : LayoutWidth Scope := .sizeOf payload
def dstOffset : LayoutWidth Scope := .sizeOf prefixType
def srcOffset : LayoutWidth Scope := .cells 1
def destination : LayoutPath Scope := ⟨.root dstBase, some dstOffset⟩
def source : LayoutPath Scope := ⟨.root srcBase, some srcOffset⟩
def dstAllocation : LayoutWidth Scope := .add dstOffset copyWidth
def srcAllocation : LayoutWidth Scope := .add srcOffset copyWidth

def writeAccess : LayoutWrite [] locals payload := .owned dstAllocation (.uninit copyWidth)
def readAccess : LayoutRead [] [] locals payload := .ownMove srcAllocation
def instruction : LayoutInstructionJudgment Scope :=
  memcpyInstruction writeAccess readAccess destination copyWidth source

def frame : LayoutResources Scope :=
  [.owned ⟨.root dstBase, none⟩ dstAllocation (.typed prefixType),
   .owned ⟨.root srcBase, none⟩ srcAllocation (.uninit srcOffset),
   .plain (.hasty (.root other) (.box (.unique lifetime .integer)))]

def receiverContract : LayoutContinuation Scope :=
  ⟨receiver, locals, 0, writeAccess.output destination :: readAccess.output source :: frame⟩

def tail : LetTail Scope :=
  ⟨.anon, .app (.var "k") [], [("k", receiver)], by simp [Binder.names, Binder.name?], rfl⟩

def program : LayoutBodyJudgment Scope :=
  instruction.letBody tail [receiverContract] (frame ++ instruction.input)

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (width : Nat) : Env GF Scope :=
  env.extend (s := .type) ((Ty.uninit width).interp env)

noncomputable def copyLayout (env : Env GF Scope) : Nat × Nat × Nat × Nat × Nat :=
  (copyWidth.interp env, dstOffset.interp env, srcOffset.interp env,
    dstAllocation.interp env, srcAllocation.interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutMemcpyExample
