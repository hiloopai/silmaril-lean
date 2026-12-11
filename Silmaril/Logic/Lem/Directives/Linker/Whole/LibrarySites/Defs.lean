module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Union
public import Silmaril.Logic.Lem.Library.Word.Prepared
public import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
public import Silmaril.Logic.Lem.Recursion.Source.Hooks

/-! # Library directives with no written expression -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites
open Core Elaboration Reconstruction
open Library

abbrev Carriers := Surface.Target → String → (arity : Nat) → Option (TyEnv arity → HOL.Pointed)

def wordToken : Surface.Target → Option String
  | .hol => some "words$word"
  | .isabelle => some "Word.word"
  | _ => none

/-- One interpretation per backend token and arity. No lookup by
source name or site, even for the many distinct decimal width tokens. -/
def table (P : Word.Profile) (t : Surface.Target) (text : String) :
    (arity : Nat) → Option (TyEnv arity → HOL.Pointed)
  | 0 => do
    let some _ := wordToken t | none
    let some n := P.lookup ("ty" ++ text) | none
    return fun _ => Word.index n
  | 1 => do
    let some word := wordToken t | none
    if text = word then return fun a => ⟨BitVec (P.width (a 0)), 0⟩
    else if text = "itself" then return fun _ => ⟨Unit, ()⟩
    else none
  | _ => none

/-- Evaluate a nested application using the same interpretation for
both the printed decimal index and the unary word operator. -/
def wordAt (K : Carriers) (t : Surface.Target) (text : String) (n : Nat) : Option HOL.Pointed := do
  let width ← K t (toString n) 0
  let word ← K t text 1
  return word (fun _ => width Fin.elim0)

variable (P : Word.Profile) (t : Surface.Target)

/-- Only a bound type variable in its original position or a
nullary width name. A size parameter cannot stand for the former. -/
inductive Spelling : TypeCtor → List Surface.Param → String → List Surface.Ty → Prop where
  | word {x l text} : wordToken t = some text →
      Spelling Word.wordHead [.ty x] text [⟨l, .var x.val⟩]
  | itself {x l} : (wordToken t).isSome →
      Spelling Word.itselfHead [.ty x] "itself" [⟨l, .var x.val⟩]
  | width {name n} : (wordToken t).isSome → P.lookup name = some n →
      Spelling (Library.Scalar.head ["Machine_word"] name) [] (toString n) []

def typePub (c : TypeCtor) : Publication := {metadata := ["type_rep " ++ c.name]}

structure Carrier (s : Scope) (d : Surface.Decl) (pub : Publication) where
  id : Surface.Path
  formals : List Surface.Param
  loc : Surface.Span
  token : String
  args : List Surface.Ty
  original : d.val = .directive (.typeRep t id formals ⟨loc, .backend token args⟩)
  head : TypeCtor
  known : s.visible.typeAt (components id) = some head
  owner : s.path = head.modulePath
  spelling : Spelling P t head formals token args
  publication : pub = typePub head

variable {P t} {s : Scope} {d : Surface.Decl} {pub : Publication}

def Carrier.Agrees (a : Carrier P t s d pub) (K : Carriers) (D : TypeModel) : Prop :=
  ∀ ν, K t a.token a.head.arity = some (D.interpret a.head ν)

def wordModule (owner : Key) (name : String) : Prop :=
  (owner = ["Word"] ∧ name = "Lem_word") ∨ (owner = ["Machine_word"] ∧ name = "Lem_machine_word")

instance (k name) : Decidable (wordModule k name) := by unfold wordModule; infer_instance

/-- A termination request grants no termination proof. A warning on
a type-only signature does not supply an implementation. -/
inductive Header (P : Word.Profile) (t : Surface.Target) (s : Scope) :
    {w v : World} → Extension w v → Surface.Decl → Publication → Prop where
  | carrier {w d pub} (a : Carrier P t s d pub) : Header P t s (.id w) d pub
  | rename {w ts l name} : selected t ts → wordModule s.path name.val →
      Header P t s (.id w) ⟨l, .directive (.renameModule ts name)⟩ Library.Adapter.renameSite
  | request {w d pub} : Recursion.Source.Requested t w.frame s d pub w.frame → Header P t s (.id w) d pub
  | warning {w l ts x msg a} : selected t ts → Library.Numbers.Sites.unavailable t (s.key x.val) = some a →
      s.exports.unavailableAt (s.key x.val) = some ⟨[], a⟩ → w.lookup (s.key x.val) = none →
      Header P t s (.id w) ⟨l, .directive (.compileMessage ts ⟨x, []⟩ msg)⟩
        (Library.Numbers.Sites.warningSite x.val)

def contract (P : Word.Profile) (t : Surface.Target) : Whole.Contract :=
  fun {w _} f s d p _ => w.rules.map Rules.target = some t ∧ Header P t s f d p

/-- All occurrences share one table. A missing or disagreeing entry
cannot authorize the corresponding carrier interpretation. -/
def law (P : Word.Profile) (t : Surface.Target) (K : Carriers) : Whole.Contract.Law (contract P t) :=
  fun {w v _ s d p} _ => v = w ∧ ∀ a : Carrier P t s d p, a.Agrees K w.types

end Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites
