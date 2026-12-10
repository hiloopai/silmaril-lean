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

abbrev Inequality (w : World) := Symbol w ["Basic_classes", "unsafe_structural_inequality"] (Basic.cmpTy elt)
abbrev Factory (w : World) (k : Key) := Symbol w k (eqClass.dict elt)

def defaultEq (e : Equality w) (ne : Inequality w) : Closed w.frag (eqClass.dict elt) :=
  Classes.Dictionary.pack w.data (k := 2) (ts := fun _ => Basic.cmpTy elt)
    (fun i => if i = 0 then e.term else ne.term)

def selectedEq {k} (f : Factory w k) : Closed w.frag (Basic.cmpTy elt.list) :=
  let inst : Closed w.frag (eqClass.dict elt.list) :=
    (Ref.mk ⟨1, eqClass.dict elt⟩ f.sym (fun _ => elt.list)).term rfl
  Classes.Dictionary.project w.data inst (⟨0, by decide⟩ : eqClass.Field)

end Silmaril.Logic.Lem.Library.Lists.Inline.Check
