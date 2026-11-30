module

public import Silmaril.Logic.Fragments.Institution.Thms
public import Mathlib.CategoryTheory.Category.Preorder

/-! # SQLite datetime observations

[SQLite's date and time functions](https://www.sqlite.org/lang_datefunc.html) give the
seven public names. A signature is any subset of them, ordered by inclusion. The subset
controls which calls a sentence can name. A backend can use any of the seven internally.

`Model.ofEvaluator` takes the adapter's typed calls, context and SQL outcome relation.
Its `FunctionName` labels can dispatch to the backend's own call tags. The adapter
chooses which arguments are represented for each name and supplies the SQL outcome type,
with SQL NULL in the value case and SQL errors in their own case. The context can carry
the statement clock, localtime oracle and initial state as separate inputs. `localtime`
and `utc` are call modifiers whose interpretation belongs to the evaluator. Signature
inclusion preserves the entire context and call.

An atom says that the evaluator relates a call in a given context to a given SQL outcome.
A source adapter can project SQL outcomes from its evaluation traces. Backend failures
remain in the backend semantics, with a SQL outcome recorded only when the backend
semantics yields one. The relation can admit several outcomes or none. Sentence negation
denies an observation. The institution makes no totality, determinism or termination claim.
-/

@[expose] public section

namespace Silmaril.Machine.SQLite.DateTime.Institution

open CategoryTheory Silmaril.Logic.Institution Silmaril.Logic.Fragments

universe u

inductive FunctionName where
  | date | time | datetime | julianday | unixepoch | strftime | timediff
  deriving DecidableEq

abbrev Signature := Set FunctionName

abbrev Signature.Symbol (S : Signature) := {f : FunctionName // f ∈ S}

variable {S T : Signature}

def Signature.inclusion (h : S ⊆ T) (f : S.Symbol) : T.Symbol :=
  ⟨f.val, h f.property⟩

structure Atom (S : Signature) (Context : Type u) (Call : FunctionName → Type u)
    (Outcome : Type u) where
  function : S.Symbol
  context : Context
  call : Call function.val
  outcome : Outcome

variable {Context Outcome : Type u} {Call : FunctionName → Type u}

def Atom.translate (h : S ⊆ T) (a : Atom S Context Call Outcome) : Atom T Context Call Outcome :=
  ⟨Signature.inclusion h a.function, a.context, a.call, a.outcome⟩

abbrev Model (S : Signature) (Context : Type u) (Call : FunctionName → Type u)
    (Outcome : Type u) := Atom S Context Call Outcome → Prop

/-- Use the same evaluator at any signature. It receives a public name, typed call and context. -/
def Model.ofEvaluator (S : Signature)
    (eval : (f : FunctionName) → Context → Call f → Outcome → Prop) :
    Model S Context Call Outcome :=
  fun a => eval a.function.val a.context a.call a.outcome

def Model.reduct (h : S ⊆ T) (M : Model T Context Call Outcome) : Model S Context Call Outcome :=
  M ∘ Atom.translate h

def Model.eval (M : Model S Context Call Outcome) (f : S.Symbol) (context : Context)
    (call : Call f.val) (outcome : Outcome) : Prop :=
  M ⟨f, context, call, outcome⟩

abbrev Sentence (S : Signature) (Context : Type u) (Call : FunctionName → Type u)
    (Outcome : Type u) := ConjNeg (Atom S Context Call Outcome)

def Sentence.translate (h : S ⊆ T) (φ : Sentence S Context Call Outcome) :
    Sentence T Context Call Outcome :=
  φ.map (Atom.translate h)

def Sentence.Holds (M : Model S Context Call Outcome) (φ : Sentence S Context Call Outcome) : Prop :=
  φ.eval M

def atomSignatures (Context : Type u) (Call : FunctionName → Type u) (Outcome : Type u) :
    Signature ⥤ AtomicSignature.{u} where
  obj S := ⟨Atom S Context Call Outcome⟩
  map f := ⟨Atom.translate (leOfHom f)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The room at each exposure signature uses conjunction and negation over call observations. -/
def institution (Context : Type u) (Call : FunctionName → Type u) (Outcome : Type u) :
    Signature ⥤ Room.{u, u, u} :=
  conjunctionNegation.institution (atomSignatures Context Call Outcome ⋙ atomicInstitution)

abbrev room (S : Signature) (Context : Type u) (Call : FunctionName → Type u) (Outcome : Type u) :
    Room.{u, u, u} :=
  (institution Context Call Outcome).obj S

def corridor (Context : Type u) (Call : FunctionName → Type u) (Outcome : Type u)
    (h : S ⊆ T) : room S Context Call Outcome ⟶ room T Context Call Outcome :=
  (institution Context Call Outcome).map (homOfLE h)

end Silmaril.Machine.SQLite.DateTime.Institution
