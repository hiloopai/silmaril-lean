module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Defs

/-! # Candidate decision trees in the final link's datatype basis -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options

open Core Datatype Library.Structural.Maybe
open scoped Core

structure Inputs (w : Elaboration.World) where
  old : List TypeCtor
  exported : Standard.Variant.Exported w (schema old)
  ops : @Pattern.Includes w.types _ _ w.runtime exported.layout.model
  no : Ctor w (schema old) (0 : Fin 1) (0 : Fin 2) "Nothing"
  yes : Ctor w (schema old) (0 : Fin 1) (1 : Fin 2) "Just"
  equality : w.frag.Const Library.Basic.Op.structural.scheme
  found : w.lookup Library.Basic.Op.structural.key = some ⟨_, equality⟩
  realized : Library.Basic.Op.structural.Realized w.frame

def inputs? {t ss} (d : Linked t ss) : Option (Inputs d.development.world) := do
  let g ← Standard.Variant.exports? d schema
  let ops := Elaboration.includeThrough (datatypeInputs d).includes (Adapter.inclusion g.property.layout)
  let no ← ctor? d (schema g.val) (0 : Fin 1) (0 : Fin 2) "Nothing"
  let yes ← ctor? d (schema g.val) (0 : Fin 1) (1 : Fin 2) "Just"
  let e ← ToIsabelle.Basic.structural? d
  return ⟨g.val, g.property, ops, no, yes, e.val, e.property.2, e.property.1⟩

variable {w : Elaboration.World} (L : Inputs w) {d : Nat} {Γ : Ctx 0 d}

abbrev Inputs.valid : (group L.old).Realizes w.types := L.exported.layout

abbrev bit : HOL.Pointed := ⟨Bool, false⟩

def Inputs.view : @Val _ w.types Fin.elim0 opt ≃ Option Bool :=
  ToIsabelle.Maybe.atSize L.valid Adapter.anchor (fun _ => bit) (A := ⟨Bool, ⟨false⟩⟩) (Equiv.refl Bool)

def absent : Term w.frag Γ opt :=
  .global ⟨_, L.no.val, fun _ => .bool⟩

def present : Term w.frag Γ (.arr .bool opt) :=
  .global ⟨_, L.yes.val, fun _ => .bool⟩

def hit (c : Fin 2) : Term w.frag Γ (.arr opt .bool) :=
  Group.useOp L.ops Datatype.Adapter.anchor (0 : Fin 1) c (fun _ => .bool) .test

def payload : Term w.frag Γ (.arr opt .bool) :=
  Group.useOp L.ops Datatype.Adapter.anchor (0 : Fin 1) (1 : Fin 2) (fun _ => .bool) .select

def choose {a : Ty 0} (x : Term w.frag Γ opt) (n j : Term w.frag Γ a) : Term w.frag Γ a :=
  let if' := (Data.cond a).map w.data
  let guard := fun i => lem_app% ((Data.cond .bool).map w.data) [.app (hit L i) x, .bool true, .bool false]
  lem_app% if' [guard 1, j, lem_app% if' [guard 0, n, j]]

def caseOp (a : Ty 0) : Term w.frag Γ (.arr a (.arr (.arr .bool a) (.arr opt a))) :=
  .lam (.lam (.lam (choose L (.var 0) (.var 2) (.app (.var 1) (.app (payload L) (.var 0))))))

def boolMethod (w : Elaboration.World) (i : Fin 2) : Term w.frag Fin.elim0 (.arr .bool bb) :=
  if i == 0 then (Boolean.body (.bin .equiv)).map w.data
  else .lam (.lam (lem_app% ((Data.cond .bool).map w.data) [
    lem_app% ((Data.cond .bool).map w.data) [.var 1, .var 0,
      lem_app% ((Data.cond .bool).map w.data) [.var 0, .bool false, .bool true]], .bool false, .bool true]))

open HOL4.FromLem.Basic.Lowering.Comparator (candidate)
open Classes.Dictionary (project pack)

def source : Directives.Inline.Templates fragment w.frag 0
  | ⟨_, .op .absent, _⟩ => absent L
  | ⟨_, .op .present, _⟩ => present L
  | ⟨_, .op .isJust, _⟩ => .lam (choose L (.var 0) (.bool false) (.bool true))
  | ⟨_, .op .isNothing, _⟩ => .lam (choose L (.var 0) (.bool true) (.bool false))
  | ⟨_, .op .cases, _⟩ => caseOp L .bool
  | ⟨_, .op .first, _⟩ => .lam (.lam (.lam (lem_app% (caseOp L .bool) [.var 1, .var 0, .var 2])))
  | ⟨_, .op .map, _⟩ => .lam (lem_app% (caseOp L opt) [absent L, .lam (.app (present L) (.app (.var 1) (.var 0)))])
  | ⟨_, .op .bind, _⟩ => .lam (.lam (lem_app% (caseOp L opt) [absent L, .var 0, .var 1]))
  | ⟨_, .op .id, _⟩ => .lam (.var 0)
  | ⟨_, .op .neg, _⟩ => (Boolean.body .neg).map w.data
  | ⟨_, .op .equiv, _⟩ => project w.data (pack w.data (boolMethod w)) (0 : Fin 2)
  | ⟨_, .op .eq, _⟩ => candidate opt w L.equality false true
  | ⟨_, .op .ne, _⟩ => candidate opt w L.equality true true

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options
