module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Case

@[expose] public section

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Maybe

open Lem

/-- Declarations from library/maybe.lem, retaining the HOL target. -/
def source := "type maybe 'a = Nothing | Just of 'a
declare hol target_rep type maybe 'a = `option` 'a
declare hol target_rep function Just = `SOME`
declare hol target_rep function Nothing = `NONE`"

/-- Resolver for the isolated type group. Use the constructor index
from the datatype linker and the arity of that exact branch. -/
def resolver {H : Lem.Datatype.Header} (G : Lem.Datatype.Group H) : Directives.Resolver
  | .ty, [x] => if H.names.contains x then some ⟨H.modulePath ++ [x], H.params⟩ else none
  | .function, [x] => do
    let k := H.modulePath ++ [x]
    let ⟨i, c⟩ ← G.constructor? k
    return ⟨k, (G.layout i c).arity⟩
  | _, _ => none

variable {O : TypeOps} (B : Library O) (fresh : O head = none)

def widths : (k : Nat) → Fin k → Nat
  | 0 => Fin.elim0
  | _ + 1 => fun _ => 0

structure Original (file : Surface.File) where
  defs : List Surface.TypeDef
  span : Surface.Span
  rest : List Surface.Decl
  original : file.decls = ⟨span, .types defs⟩ :: rest
  batch : Lem.Datatype.Source.Batch ["Maybe"] .initial defs

def elaborate (file : Surface.File) : Option (Original file) :=
  match he : file.decls with
  | ⟨span, .types defs⟩ :: rest => do
    let batch ← (Lem.Datatype.Source.elaborate ["Maybe"] .initial defs).toOption
    return ⟨defs, span, rest, he, batch⟩
  | _ => none

def process {file} (g : Original file) :=
  (g.rest.mapM (Directives.prepare (resolver g.batch.group) ["Maybe"])).toOption.map List.flatten

def inspect {file} (g : Original file) (us : List Directives.Update) :=
  checkImports us [head] constants g.batch.group (widths _) plan (pin B fresh).library (ctors B fresh)

/-- Keep the header, layouts and binding table together for comparison
with the independent declaration used in the model proof. -/
abbrev Linked := Σ H : Lem.Datatype.Header, Σ G : Lem.Datatype.Group H,
  Bindings G (widths H.lengths) plan (pin B fresh).library (ctors B fresh)

def expected : Linked B fresh := ⟨_, group, bindings B fresh⟩

def Verified : Prop :=
  ∃ f g us b, Surface.parseFile source = .ok f ∧ elaborate f = some g ∧
    process g = some us ∧ inspect B fresh g us = some b ∧ ⟨_, g.batch.group, b.val⟩ = expected B fresh

/-- The separate value directive in the same library. -/
def caseText := "declare hol target_rep function maybe d f mb = `option_CASE` mb d f"

def caseScope : Directives.Resolver
  | .function, ["maybe"] => some ⟨["Maybe", "maybe"], 3⟩
  | _, _ => none

/-- Match the three formals and their uses, up to renaming. Only the
scrutinee-first application of the resolved case constant is accepted. -/
def permutation (t : Directives.Template) : Option QName := do
  let ⟨.targetRep, false, [d, f, mb], .replacement rhs⟩ := t | none
  let .app g a := rhs.val | none
  let .app h b := g.val | none
  let .app k c := h.val | none
  let .backend text := k.val | none
  let formals ← [mb, d, f].mapM fun x => match x.val with
    | .app ⟨n, []⟩ [] => some n.val
    | _ => none
  let actual ← [c, b, a].mapM fun x => match x.val with
    | .ident ⟨n, []⟩ => some n.val
    | _ => none
  guard (formals.Nodup ∧ actual = formals)
  return (← resolve constants text).val

/-- Type check by construction at the given element and result types. -/
def translateCase (A C : Ty (pin B fresh).ops 0) (text : String) :
    Option (Term (sig B fresh) [] (.arr C (.arr (.arr A C) (.arr (optionTy B fresh A) C)))) := do
  let file ← (Surface.parseFile text).toOption
  let [d] := file.decls | none
  let us ← (Directives.prepare caseScope ["Maybe"] d).toOption
  let slot ← (Directives.collect .hol ⟨.function, ["Maybe", "maybe"]⟩ us).toOption
  let template ← slot.obligations.term
  guard (slot.presentation.renamed.isNone && permutation template.val == some casesKey)
  return maybeT B fresh A C

end Silmaril.Logic.HOL4.FromLem.Datatype.Maybe
