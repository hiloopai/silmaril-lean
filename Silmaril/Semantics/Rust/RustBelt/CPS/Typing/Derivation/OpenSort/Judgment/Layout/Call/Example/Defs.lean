module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Call.External.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Call.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Let.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Judgment.Layout.Read.Defs

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample

open Iris

abbrev Ambient : List VarSort := [.val, .val, .val, .val, .val, .lft, .lft]
abbrev Scope := .type :: Ambient
abbrev ReadScope := .val :: Scope

def fn : Val Scope := .var (.there .here)
def base : Val Scope := .var (.there (.there .here))
def other : Val Scope := .var (.there (.there (.there .here)))
def flag : Val Scope := .var (.there (.there (.there (.there .here))))
def caller : Val Scope := .var (.there (.there (.there (.there (.there .here)))))
def childSlot : Var Ambient .lft := .there (.there (.there (.there (.there .here))))
def parentSlot : Var Ambient .lft := .there (.there (.there (.there (.there (.there .here)))))
def lifetime : LftTerm Scope := .var (.there childSlot)
def parent : LftTerm Scope := .var (.there parentSlot)
def external : Edges Scope := [(lifetime, parent)]
def locals : LocalLifetimes Scope := [(lifetime, [])]

def outerType : Ty Scope := .var .here

/-- The parameter is stored directly. The recursive occurrence is
guarded by the shared reference at the child lifetime. -/
def body : ParametricRecursiveBody (LftTerm Scope) 1 :=
  .product [.parameter 0, .shared lifetime .self]

theorem guarded : body.Guarded :=
  .product (.cons (.parameter 0) (.cons (.shared lifetime .self) .nil))

def payload : Ty Scope := .recursiveOpen body guarded (.cons outerType .nil)

def slots : SlotRequirements Scope := fun i => by
  cases i with
  | here => exact some ⟨[lifetime], [(lifetime, parent)]⟩
  | there _ => exact none

def selection : Vector (LftTerm Scope) 1 := #v[parent]

def signature : CallSignature Scope 1 2 :=
  let captured := payload.rename (fun i => .there i)
  ⟨.cons captured (.cons (.unique (.var .here) .boolean) .nil), captured,
    [(lifetime.replace Substitution.weakenLft |>.replace Substitution.weakenLft, .var (.there .here))]⟩
def callable : LayoutResource Scope := .plain (.hasty (.root fn) signature.type)
def flagOwner : LayoutResource Scope := .plain (.hasty (.root flag) (.box (.unique parent .boolean)))

def fields : LayoutTypes Scope := .cons (.plain outerType) (.cons (.plain (.box payload)) .nil)
def allocation : LayoutWidth Scope := fields.width
def mode : LayoutProductMode Scope := .owned allocation
def productPath : LayoutPath Scope := ⟨.root base, none⟩
def fieldPath : LayoutPath Scope := (fields.places productPath.base (.cells 0))[1].1
def whole : LayoutResource Scope := mode.whole productPath fields
def firstField : LayoutResource Scope := (mode.fields productPath fields)[0]

def otherPath : LayoutPath Scope := ⟨.root other, none⟩
def otherOwner : LayoutResource Scope := .hastyLayout otherPath (.owned (.cells 1) (.plain .integer))
def afterBorrow : LayoutResources Scope := layoutBorrowOutput otherPath (.cells 1) (.plain .integer) lifetime

def readAccess : LayoutRead [] external locals (.box payload) := .ownMove allocation
def readInstruction : LayoutInstructionJudgment Scope := readAccess.instruction fieldPath
def readSource : LayoutResources Scope := [callable, whole, otherOwner, flagOwner]
def readFrame : LayoutResources Scope := [callable, firstField, otherOwner, flagOwner]

def callFrame : LayoutResources Scope :=
  [callable, readAccess.output fieldPath, firstField] ++ afterBorrow

def receiver : LayoutContinuation Scope :=
  ⟨caller, locals, 1,
    .plain (.hasty (.root (.var .here)) (.box (payload.subst Substitution.weakenVal))) ::
      callFrame.subst Substitution.weakenVal⟩

def site : LayoutCallSite ReadScope 1 2 :=
  ⟨⟨.root (fn.replace Substitution.weakenVal), none⟩,
    #v[⟨.root (.var .here), none⟩, ⟨.root (flag.replace Substitution.weakenVal), none⟩],
    caller.replace Substitution.weakenVal, #v[parent.replace Substitution.weakenVal]⟩

def callSignature : CallSignature ReadScope 1 2 := signature.subst Substitution.weakenVal

def tail : LayoutLetTail Scope :=
  ⟨.named "arg",
    .app (.var "fn")
      [.recursive .anon [.named "_r"] (.letIn .anon endLifetimeExpr (.app (.var "k") [.var "_r"])),
        .var "arg", .var "flag"],
    [("fn", .inl fn), ("flag", .inl flag), ("k", .inl caller)], by decide, rfl⟩

def program : LayoutBodyJudgment Scope := readInstruction.letLayoutBody tail [receiver] readSource

/-- Two concrete instantiations can have the same lifetime metadata and
different payload layouts. -/
def concrete (width : Nat) : Ty Ambient :=
  .product (.cons (.unique (.var childSlot) (.shared (.var parentSlot) .integer))
    (.cons (.uninit (width - 1)) .nil))

def instantiateType (width : Nat) : Substitution Scope Ambient :=
  Substitution.single (b := .type) (concrete width)

variable {GF : BundledGFunctors} [TypeG GF]

noncomputable def atWidth (env : Env GF Ambient) (n : Nat) : Env GF Scope :=
  env.extend (s := .type) ((concrete n).interp env)

noncomputable def fieldOffset (env : Env GF Scope) : Nat :=
  (fieldPath.offset.getD (.cells 0)).interp env

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.LayoutCallExample
