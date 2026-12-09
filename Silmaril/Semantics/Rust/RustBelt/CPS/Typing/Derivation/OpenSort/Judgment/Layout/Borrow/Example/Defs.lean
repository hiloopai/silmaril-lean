module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Borrow.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Lifetime.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Product.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBorrowExample

open Iris

abbrev Ambient : List VarSort := [.val, .val, .val, .lft]
abbrev Scope := .type :: Ambient
abbrev LongScope := .lft :: Scope
abbrev LoanScope := .lft :: LongScope

def base : Val Scope := .var (.there .here)
def other : Val Scope := .var (.there (.there .here))
def caller : Val Scope := .var (.there (.there (.there .here)))
def callerLifetime : LftTerm Scope := .var (.there (.there (.there (.there .here))))
def locals : LocalLifetimes Scope := [(callerLifetime, [])]

def parameter : Ty Scope := .var .here
def fields : LayoutTypes Scope := .cons (.plain parameter) (.cons (.plain .integer) .nil)
def allocation : LayoutWidth Scope := fields.width
def mode : LayoutProductMode Scope := .owned allocation
def productPath : LayoutPath Scope := ⟨.root base, none⟩
def address : LayoutPath Scope := (fields.places productPath.base (.cells 0))[1].1
def fieldIndex : Fin (mode.fields productPath fields).length := ⟨1, by decide⟩

def whole : LayoutResource Scope := mode.whole productPath fields
def fieldOwner : LayoutResource Scope := .hastyLayout address (.owned allocation (.plain .integer))
def unrelated : LayoutResources Scope :=
  [.plain (.hasty (.root other) (.box (.unique callerLifetime .integer)))]
def frame : LayoutResources Scope := (mode.fields productPath fields).eraseIdx fieldIndex.val ++ unrelated

def receiver : LayoutContinuation Scope := ⟨caller, locals, 0, whole :: unrelated⟩

def recovered : LayoutBodyJudgment Scope :=
  ⟨[], locals, [receiver], fieldOwner :: frame, .jump caller #v[]⟩

def finishTail {Γ : List VarSort} (target : Val Γ) : LetTail Γ :=
  ⟨.anon, .letIn .anon endLifetimeExpr (.letIn .anon endLifetimeExpr (.app (.var "k") [])),
    [("k", target)], by simp [Binder.names, Binder.name?], rfl⟩

def beforeLong : LayoutBodyJudgment Scope :=
  { recovered with code := .newLifetime (.letIn (.readOne address) (finishTail caller)) }

def long : LftTerm LongScope := .var .here
def parent : LftTerm LoanScope := long.replace Substitution.weakenLft
def short : LftTerm LoanScope := .var .here

def longPath : LayoutPath LongScope := address.subst Substitution.weakenLft
def longAllocation : LayoutWidth LongScope := allocation.subst Substitution.weakenLft
def longFrame : LayoutResources LongScope := frame.subst Substitution.weakenLft

def withLong : LayoutBodyJudgment LongScope := beforeLong.newLifetimeTail []
def beforeShort : LayoutBodyJudgment LongScope :=
  { withLong with
    input := layoutBorrowOutput longPath longAllocation (.plain .integer) long ++ longFrame
    code := .letIn (.readOne longPath) (finishTail (caller.replace Substitution.weakenLft)) }

def withShort : LayoutBodyJudgment LoanScope := beforeShort.newLifetimeTail [long]

def loanPath : LayoutPath LoanScope := longPath.subst Substitution.weakenLft
def loanAllocation : LayoutWidth LoanScope := longAllocation.subst Substitution.weakenLft
def loanFrame : LayoutResources LoanScope := longFrame.subst Substitution.weakenLft

def parentView : LayoutResource LoanScope := .hastyLayout loanPath (.unique parent (.plain .integer))
def shortView : LayoutResource LoanScope := .hastyLayout loanPath (.unique short (.plain .integer))
def blockedOwner : LayoutResource LoanScope :=
  .blockedLayout loanPath parent (.owned loanAllocation (.plain .integer))
def blockedParent : LayoutResource LoanScope :=
  .blockedLayout loanPath short (.unique parent (.plain .integer))

def finalJump : LayoutBodyJudgment LoanScope :=
  (recovered.subst Substitution.weakenLft).subst Substitution.weakenLft
def exitLong : LayoutBodyJudgment LoanScope :=
  finalJump.endLifetime parent [] (blockedOwner :: loanFrame)
def afterShort : LayoutBodyJudgment LoanScope :=
  { exitLong with input := parentView :: exitLong.input }
def exitShort : LayoutBodyJudgment LoanScope :=
  afterShort.endLifetime short [parent] (blockedParent :: exitLong.input)

theorem shortAlive : LifetimeAlive [] withShort.localLifetimes short :=
  .localEntry List.mem_cons_self fun _ member =>
    (List.mem_singleton.mp member).symm ▸
      .localEntry (List.mem_cons_of_mem _ List.mem_cons_self) (fun _ impossible => nomatch impossible)

theorem shortIncluded : LifetimeIncl [] withShort.localLifetimes short parent :=
  .localParent List.mem_cons_self List.mem_cons_self

def readAccess : LayoutRead [] [] withShort.localLifetimes .integer :=
  .uniqueCopy short .integer shortAlive
def readInstruction : LayoutInstructionJudgment LoanScope := readAccess.instruction loanPath
def loanTail : LetTail LoanScope :=
  finishTail ((caller.replace Substitution.weakenLft).replace Substitution.weakenLft)

def program : LayoutBodyJudgment Scope :=
  { beforeLong with input := whole :: unrelated, code := .newLifetime beforeLong.code }

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (n : Nat) : Env GF Scope :=
  env.extend (s := .type) ((Ty.uninit n).interp env)

noncomputable def loanLayout (env : Env GF Scope) : Nat × Nat :=
  ((address.offset.getD (.cells 0)).interp env, allocation.interp env)

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutBorrowExample
