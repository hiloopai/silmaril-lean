module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Alloc.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutAllocExample

open Iris

abbrev Ambient : List VarSort := [.val, .val, .lft]
abbrev Scope := .type :: Ambient

def parameter : Ty Scope := .var .here
def caller : Val Scope := .var (.there .here)
def other : Val Scope := .var (.there (.there .here))
def lifetime : LftTerm Scope := .var (.there (.there (.there .here)))
def locals : LocalLifetimes Scope := [(lifetime, [])]
def width : LayoutWidth Scope := .sizeOf parameter

def frame : LayoutResources Scope :=
  [.plain (.hasty (.root other) (.box (.unique lifetime .integer)))]

def receiver : LayoutContinuation Scope :=
  ⟨caller, locals, 0, frame⟩

def alloc : LayoutInstructionJudgment Scope := newInstruction [] locals width

def resultAddress : LayoutPath (.val :: Scope) := ⟨.root (.var .here), none⟩
def resultWidth : LayoutWidth (.val :: Scope) := width.subst Substitution.weakenVal

def dispose : LayoutInstructionJudgment (.val :: Scope) :=
  deleteInstruction [] (locals.replace Substitution.weakenVal)
    resultAddress resultWidth resultWidth (.uninit resultWidth)

def afterDelete : LetTail (.val :: Scope) :=
  ⟨.anon, .app (.var "k") [], [("k", caller.replace Substitution.weakenVal)],
    by simp [Binder.names, Binder.name?], rfl⟩

def deleteBody : LayoutBodyJudgment (.val :: Scope) :=
  dispose.letBody afterDelete [receiver.subst Substitution.weakenVal]
    (dispose.input ++ frame.subst Substitution.weakenVal)

def afterAlloc : LayoutLetTail Scope :=
  ⟨.named "p", .letIn .anon (.app deleteFn.toExpr [.var "width", .var "p"]) (.app (.var "k") []),
    [("k", .inl caller), ("width", .inr width)], by decide, rfl⟩

def program : LayoutBodyJudgment Scope := alloc.letLayoutBody afterAlloc [receiver] frame

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (n : Nat) : Env GF Scope :=
  env.extend (s := .type) ((Ty.uninit n).interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutAllocExample
