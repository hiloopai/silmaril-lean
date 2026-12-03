module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.NestedRead.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutNestedReadExample

open Iris

abbrev Ambient : List VarSort := [.val, .val, .val, .lft, .lft]
abbrev Scope := .type :: Ambient

def base : Val Scope := .var (.there .here)
def other : Val Scope := .var (.there (.there .here))
def caller : Val Scope := .var (.there (.there (.there .here)))
def outer : LftTerm Scope := .var (.there (.there (.there (.there .here))))
def inner : LftTerm Scope := .var (.there (.there (.there (.there (.there .here)))))

def localsFor {Γ : List VarSort} (short long : LftTerm Γ) : LocalLifetimes Γ :=
  [(short, [long]), (long, [])]

theorem outerAlive {Γ : List VarSort} (short long : LftTerm Γ) :
    LifetimeAlive [] (localsFor short long) short :=
  .localEntry List.mem_cons_self fun _ member =>
    (List.mem_singleton.mp member).symm ▸ .localEntry (List.mem_cons_of_mem _ List.mem_cons_self)
      (fun _ impossible => nomatch impossible)

theorem innerIncluded : LifetimeIncl [] (localsFor outer inner) outer inner :=
  .localParent List.mem_cons_self List.mem_cons_self

def parameter : Ty Scope := .var .here
def payload : LayoutType Scope := .plain (.product (.cons parameter (.cons .integer .nil)))
def offset : LayoutWidth Scope := .sizeOf parameter
def allocation : LayoutWidth Scope := .add offset (.cells 3)
def owner : LayoutType Scope := .owned allocation payload
def address : LayoutPath Scope := ⟨.root base, some offset⟩

def outerRead : LayoutNestedRead [] (localsFor outer inner) outer :=
  .unique inner (outerAlive outer inner) innerIncluded

def first : LayoutInstructionJudgment Scope :=
  outerRead.instruction .unique owner address

def ownerRead : LayoutNestedRead []
    ((localsFor outer inner).replace Substitution.weakenVal) (outer.replace Substitution.weakenVal) :=
  .owned (allocation.subst Substitution.weakenVal)
    (outerAlive (outer.replace Substitution.weakenVal) (inner.replace Substitution.weakenVal))

def second : LayoutInstructionJudgment (.val :: Scope) :=
  ownerRead.instruction .unique (payload.subst Substitution.weakenVal) ⟨.root (.var .here), none⟩

def frame : LayoutResources Scope :=
  [.plain (.hasty (.root other) (.box .integer))]

def receiver : LayoutContinuation Scope :=
  ⟨caller, localsFor outer inner, 1,
    .hastyLayout ⟨.root (.var .here), none⟩ ((LayoutType.unique outer payload).subst Substitution.weakenVal) ::
      frame.subst Substitution.weakenVal⟩

def afterSecond : LetTail (.val :: Scope) :=
  ⟨.named "v", .app (.var "k") [.var "v"], [("k", caller.replace Substitution.weakenVal)],
    by decide, rfl⟩

def secondBody : LayoutBodyJudgment (.val :: Scope) :=
  second.letBody afterSecond [receiver.subst Substitution.weakenVal]
    (second.input ++ frame.subst Substitution.weakenVal)

def afterFirst : LayoutLetTail Scope :=
  ⟨.named "p", .letIn (.named "v") (.read .na1 (.var "p")) (.app (.var "k") [.var "v"]),
    [("k", .inl caller)], by decide, rfl⟩

def program : LayoutBodyJudgment Scope :=
  first.letLayoutBody afterFirst [receiver] (frame ++ first.input)

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (n : Nat) : Env GF Scope :=
  env.extend (s := .type) ((Ty.uninit n).interp env)

noncomputable def pointerLayout (env : Env GF Scope) : Nat × Nat × Nat :=
  (offset.interp env, allocation.interp env, (payload.interp env).size)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutNestedReadExample
