module

public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Thms
public import Silmaril.Logic.Lem.Library.Lists.Sites
public import Silmaril.Logic.Lem.Library.Basic.Operations
public import Silmaril.Logic.Lem.Pattern.Primitives.Defs

/-! # Dependencies of the selected list equality test -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Lists.Inline.Check
open Core Elaboration Literal
variable {w : World}

abbrev Empty (w : World) := Symbol w ["List", "null"] (elt.list.arr .bool)
abbrev Equality (w : World) := Symbol w Basic.Op.structural.key (Basic.cmpTy elt)

/-- Access to the actual symbols chosen for case tests and structural
equality. The verifier never runs the latter on a sample of types. -/
structure NullImports (w : World) where
  patterns : @Pattern.Includes w.types _ _ w.runtime (@Pattern.Primitives.model w.types)
  full : @Sugar.Full w.types _ w.runtime

def NullImports.ofRuntime {D : TypeModel} (hd : w.types = D)
    (tests : @Pattern.Includes w.types _ _ w.runtime (@Pattern.Primitives.model w.types))
    (full : @Sugar.Full D _ (w.runtimeAt hd)) : NullImports w := by
  cases hd
  exact ⟨tests, full⟩

def NullImports.source (p : NullImports w) (hw : w.rules.isSome) : Closed w.frag (elt.list.arr .bool) :=
  letI := w.types
  let D : Pattern.Includes w.runtime Data.model := ⟨w.data, w.dataLaw hw⟩
  let test : Term w.frag (Ctx.push Fin.elim0 elt.list) .bool :=
    .app ((Pattern.Primitives.empty elt).map p.patterns.hom) (.var 0)
  .lam (Pattern.branch D (Pattern.branch D test (.bool true) (.bool false))
    (.bool true) (Pattern.branch D (.bool true) (.bool false) (.bool true)))

def NullImports.structural (p : NullImports w) (hw : w.rules.isSome) :=
  letI := w.types
  Basic.structural ⟨⟨w.data, w.dataLaw hw⟩, ⟨w.lists, w.listsLaw hw⟩⟩ p.full

def atList (e : Equality w) : Closed w.frag (Basic.cmpTy elt.list) :=
  (Ref.mk ⟨1, Basic.cmpTy elt⟩ e.sym (fun _ => elt.list)).term rfl

abbrev Factory (w : World) (k : Key) := Symbol w k (eqClass.dict elt)
abbrev methodTy := Basic.cmpTy elt
abbrev restTy := methodTy.prod .bool

/-- Both methods can have their own printer directives. Only the first
projection contributes to the equality test. -/
def withFirst (w : World) (eq : Closed w.frag methodTy) (rest : Closed w.frag restTy) :
    Closed w.frag (eqClass.dict elt) :=
  .app (.app ((Data.pair methodTy restTy).map w.data) eq) rest

/-- A candidate for the second component. It acquires no meaning until
the verifier compares the complete dictionary against the stored body. -/
def rest? (w : World) (k : Key) : Option (Closed w.frag restTy) := do
  let old ← w.bodyAt k
  if h : old.scheme = ⟨1, eqClass.dict elt⟩ then
    let term : Body w.frag ⟨1, eqClass.dict elt⟩ := h ▸ old.term
    let .app (a := a) _ x := term | none
    if ha : a = restTy then some (ha ▸ x) else none
  else none

def selectedEq {k} (f : Factory w k) : Closed w.frag (Basic.cmpTy elt.list) :=
  let inst : Closed w.frag (eqClass.dict elt.list) :=
    (Ref.mk ⟨1, eqClass.dict elt⟩ f.sym (fun _ => elt.list)).term rfl
  Classes.Dictionary.project w.data inst (⟨0, by decide⟩ : eqClass.Field)

end Silmaril.Logic.Lem.Library.Lists.Inline.Check
