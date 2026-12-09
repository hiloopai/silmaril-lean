module

public import Silmaril.Languages.Rust.Syntax.AssociatedItem.Defs
public import Silmaril.Languages.Rust.Token.Defs

@[expose] public section

namespace Silmaril.Languages.Rust.Grammar

inductive ImplHeadKind where
  | plain
  | parameterized
  | generic
  deriving Repr, DecidableEq

/-- A pre-body trait head. Written empty clauses are not erased. -/
structure TraitHead where
  name : Ident
  generics : Option GenericParams
  whereClause : Option WhereClause

def TraitHead.hasClauses (head : TraitHead) : Bool :=
  head.generics.isSome || head.whereClause.isSome

/-- A pre-body impl head. Start slices are retained for the existing item
spelling/reparse, not claimed to be the consumed token prefixes. -/
structure ImplHead where
  generics : Option GenericParams
  firstStart : List TokenTree
  traitRef : Option ImplTrait
  selfTy : Ty
  selfStart : List TokenTree
  whereClause : Option WhereClause
  kind : ImplHeadKind

def ImplHead.mode (head : ImplHead) : AssociatedItemMode :=
  if head.traitRef.isSome then .traitImpl else .inherentImpl

/-- Reuse the already parsed generic and where clause contracts. This
relation fixes their order and the exact body input handed to both facades. -/
inductive TraitHeadPrefix
    (ident : List TokenTree → Ident → List TokenTree → Prop)
    (params : List TokenTree → Option GenericParams → List TokenTree → Prop)
    (where_ : List TokenTree → Option WhereClause → List TokenTree → Prop) :
    List TokenTree → TraitHead → List TokenTree → Prop where
  | written {input afterName afterParams body : List TokenTree} {name : Ident}
      {generics : Option GenericParams} {clause : Option WhereClause} (nameRead : ident input name afterName) (paramsRead : params afterName generics afterParams)
      (whereRead : where_ afterParams clause body) :
      TraitHeadPrefix ident params where_ input ⟨name, generics, clause⟩ body

/-- Absence is structural: only an unraw leading `for` commits. -/
def NoImplFor (trees : List TokenTree) : Prop :=
  ∀ span tail, trees ≠ .leaf span (.word "for") :: tail

/-- The inherent arm uses the original first-type start and suffix. The
trait arm takes a second type after the exact `for` token, with no fallback. -/
inductive ImplTargetPrefix (ty : List TokenTree → Ty → List TokenTree → Prop)
    (first : Ty) (firstStart : List TokenTree) :
    List TokenTree → Option ImplTrait → Ty → List TokenTree → List TokenTree → Prop where
  | inherent {rest : List TokenTree} (absent : NoImplFor rest) : ImplTargetPrefix ty first firstStart rest none first firstStart rest
  | positive {afterFor rest : List TokenTree} {self : Ty} {forSpan : Span} (target : ty afterFor self rest) :
      ImplTargetPrefix ty first firstStart (.leaf forSpan (.word "for") :: afterFor)
        (some ⟨first, forSpan⟩) self afterFor rest

/-- Written outer angle arguments, including empty arguments. -/
def WrittenImplArgs : Ty → Prop
  | .path span name _ => span ≠ name.span
  | .multiPath _ path => path.first.arguments.isSome = true ∨ path.second.segment.arguments.isSome = true ∨
      ∃ step ∈ path.rest, step.segment.arguments.isSome = true
  | .sourcePath path => path.first.arguments.isSome = true ∨ ∃ step ∈ path.rest, step.segment.arguments.isSome = true
  | _ => False

/-- The plain branch retains the identifier-only path profile. -/
def PlainImplType : Ty → Prop
  | t@(.path ..) | t@(.multiPath ..) => ¬ WrittenImplArgs t
  | _ => False

def ExtendedImplType : Ty → Prop
  | .path .. | .multiPath .. | .sourcePath .. => True
  | _ => False

def ImplHasClauses (generics : Option GenericParams) (clause : Option WhereClause) : Prop :=
  generics ≠ none ∨ clause ≠ none

/-- A nonempty run of identifier segments. -/
inductive ImplIdentifierRun : List PathName → Prop where
  | last {name : Ident} : ImplIdentifierRun [.ident name]
  | next {name : Ident} {rest : List PathName} (tail : ImplIdentifierRun rest) :
      ImplIdentifierRun (.ident name :: rest)

/-- Zero or more parent-module segments, followed by a nonempty identifier run. -/
inductive ImplParentRun : List PathName → Prop where
  | names {rest : List PathName} (tail : ImplIdentifierRun rest) : ImplParentRun rest
  | parent {span : Span} {rest : List PathName} (tail : ImplParentRun rest) :
      ImplParentRun (.keyword span .super :: rest)

/-- Selected roots. A crate keyword or an absolute root cannot introduce a
parent chain. A relative `self` can, as can a leading `super`. -/
inductive RootedImplNames : Option Span → List PathName → Prop where
  | absolute {root : Span} {names : List PathName} (tail : ImplIdentifierRun names) :
      RootedImplNames (some root) names
  | cratePath {span : Span} {names : List PathName} (tail : ImplIdentifierRun names) :
      RootedImplNames none (.keyword span .crate :: names)
  | selfPath {span : Span} {names : List PathName} (tail : ImplParentRun names) :
      RootedImplNames none (.keyword span .self :: names)
  | superPath {span : Span} {names : List PathName} (tail : ImplParentRun names) :
      RootedImplNames none (.keyword span .super :: names)

/-- Exact AST predicate over the existing type/path delegate, not a second
path parser. Written empty angles also fail the angle-less gate. -/
def RootedImplType : Ty → Prop
  | .sourcePath path =>
      RootedImplNames path.leadingColonColon (path.first.name :: path.rest.map (·.segment.name)) ∧
      path.first.arguments = none ∧ ∀ step ∈ path.rest, step.segment.arguments = none
  | _ => False

def SelectedPlainImplType (ty : Ty) : Prop := PlainImplType ty ∨ RootedImplType ty

/-- Checking a reference head does not recursively admit unrelated compound
or parameterized pointees. The leaves use the selected angle-less paths. -/
inductive ImplRefTarget : Ty → Prop where
  | path {ty : Ty} (plain : SelectedPlainImplType ty) : ImplRefTarget ty
  | reference {span : Span} {lifetime : Option Lifetime} {mutability : Mutability} {ty : Ty}
      (pointee : ImplRefTarget ty) : ImplRefTarget (.ref span lifetime mutability ty)

/-- Only a positive trait impl gets the reference-self rule. -/
def ReferencePlainSelf : Option ImplTrait → Ty → Prop
  | some _, .ref _ _ _ pointee => ImplRefTarget pointee
  | _, ty => SelectedPlainImplType ty

/-- Generic clauses take precedence over written path arguments. The plain
branch can use different acceptance rules for the trait and self positions. -/
inductive ImplHeadBranchAt (plainTrait : Ty → Prop) (plainSelf : Option ImplTrait → Ty → Prop) (generics : Option GenericParams) (clause : Option WhereClause)
    (first self : Ty) (traitRef : Option ImplTrait) : ImplHeadKind → Prop where
  | generic (written : ImplHasClauses generics clause)
      (target : ExtendedImplType self) (traitPath : ∀ tr, traitRef = some tr → ExtendedImplType tr.path) :
      ImplHeadBranchAt plainTrait plainSelf generics clause first self traitRef .generic
  | parameterized (bare : ¬ ImplHasClauses generics clause)
      (args : WrittenImplArgs first ∨ (traitRef ≠ none ∧ WrittenImplArgs self))
      (target : ExtendedImplType self) (traitPath : ∀ tr, traitRef = some tr → ExtendedImplType tr.path) :
      ImplHeadBranchAt plainTrait plainSelf generics clause first self traitRef .parameterized
  | plain (bare : ¬ ImplHasClauses generics clause)
      (args : ¬ (WrittenImplArgs first ∨ (traitRef ≠ none ∧ WrittenImplArgs self)))
      (target : plainSelf traitRef self) (traitPath : ∀ tr, traitRef = some tr → plainTrait tr.path) :
      ImplHeadBranchAt plainTrait plainSelf generics clause first self traitRef .plain

abbrev ImplHeadBranchWith (plain : Ty → Prop) := ImplHeadBranchAt plain (fun _ => plain)
abbrev ImplHeadBranch := ImplHeadBranchWith PlainImplType

/-- A successful initial qualification probe excludes both ordinary arms.
A failed probe reads no input: the parameters delegate sees `input` again. -/
inductive ImplHeadPrefixAt (plainTrait : Ty → Prop) (plainSelf : Option ImplTrait → Ty → Prop)
    (qualified : List TokenTree → Prop)
    (params : List TokenTree → Option GenericParams → List TokenTree → Prop)
    (ty : List TokenTree → Ty → List TokenTree → Prop)
    (where_ : List TokenTree → Option WhereClause → List TokenTree → Prop) :
    List TokenTree → ImplHead → List TokenTree → Prop where
  | written {input firstStart afterFirst selfStart afterTarget body : List TokenTree}
      {generics : Option GenericParams} {first self : Ty} {traitRef : Option ImplTrait}
      {clause : Option WhereClause} {kind : ImplHeadKind} (noInitialQualification : ¬ ∃ span spacing tail,
        input = .leaf span (.punct '<' spacing) :: tail ∧ qualified input)
      (paramsRead : params input generics firstStart) (firstRead : ty firstStart first afterFirst)
      (target : ImplTargetPrefix ty first firstStart afterFirst traitRef self selfStart afterTarget)
      (whereRead : where_ afterTarget clause body)
      (branch : ImplHeadBranchAt plainTrait plainSelf generics clause first self traitRef kind) :
      ImplHeadPrefixAt plainTrait plainSelf qualified params ty where_ input
        ⟨generics, firstStart, traitRef, self, selfStart, clause, kind⟩ body

abbrev ImplHeadPrefixWith (plain : Ty → Prop) := ImplHeadPrefixAt plain (fun _ => plain)
abbrev ImplHeadPrefix := ImplHeadPrefixWith PlainImplType

abbrev ImplHeadBranchWith.generic {plain : Ty → Prop} := @ImplHeadBranchAt.generic plain (fun _ => plain)
abbrev ImplHeadBranchWith.parameterized {plain : Ty → Prop} := @ImplHeadBranchAt.parameterized plain (fun _ => plain)
abbrev ImplHeadBranchWith.plain {plain : Ty → Prop} := @ImplHeadBranchAt.plain plain (fun _ => plain)
abbrev ImplHeadPrefixWith.written {plain : Ty → Prop} := @ImplHeadPrefixAt.written plain (fun _ => plain)

abbrev ImplHeadBranch.generic := @ImplHeadBranchWith.generic PlainImplType
abbrev ImplHeadBranch.parameterized := @ImplHeadBranchWith.parameterized PlainImplType
abbrev ImplHeadBranch.plain := @ImplHeadBranchWith.plain PlainImplType
abbrev ImplHeadPrefix.written := @ImplHeadPrefixWith.written PlainImplType

end Silmaril.Languages.Rust.Grammar
