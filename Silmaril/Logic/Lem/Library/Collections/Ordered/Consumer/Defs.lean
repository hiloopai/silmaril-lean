module

public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch
public import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Defs
public import Silmaril.Logic.Lem.Library.Basic.Operations
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Defs
public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Defs
public import Silmaril.Logic.Lem.Recursion.Ranked.Equality

/-! # Checking the saved Set_extra.setCompareBy equation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer
open Core Elaboration Lists.Inline.Check

/-- Keep the canonical empty substitution of the linked nullary type. -/
abbrev constructor : Ty 0 := Directives.Linker.OrderingTokens.sig.result
abbrev result {n} : Ty n := constructor.subst (fun _ => .bool)
abbrev elem : Ty 1 := .param 0
abbrev comparison := elem.arr (elem.arr result)
abbrev ty (s : Ty 1) := comparison.arr (s.arr (s.arr result))
abbrev dict {n} (x : Ty n) := (Basic.cmpTy x).prod ((Basic.cmpTy x).prod .bool)

/-- Propose the Eq ordering factory from its declaration span. The saved
body and structural equality checks below still decide whether it was used. -/
def orderingEq? (fs : List Surface.File) : Option Key := do
  let b ← fs.find? (fun f => moduleName f == some "Basic_classes")
  let d ← b.decls.find? fun d => match d.val with
    | .instanceDef false none cls ⟨_, .app a []⟩ _ => components cls == ["Eq"] && components a == ["ordering"]
    | _ => false
  return ["Basic_classes", Classes.Adapter.factoryName d.span]

structure Inputs (w : World) (key : Key) where
  eqDict : Symbol w key (dict (result : Ty 0))
  lt : Symbol w ["Basic_classes", "LT"] constructor
  lex : Symbol w ["List", "lexicographicCompareBy"] (ty elem.list)
  convert : Symbol w Op.ordered.slot.key Op.ordered.profile.lower.body
  consumer : Symbol w ["Set_extra", "setCompareBy"] (ty (set elem))

variable {w : World} {key : Key} (i : Inputs w key)

/-- The equality field in the two-method Eq dictionary, at ordering. -/
def equal {n d} {Γ : Ctx n d} : Term w.frag Γ (Basic.cmpTy result) :=
  let ref : Ref w.frag n := ⟨_, i.eqDict.sym, fun _ => .bool⟩
  .app ((Data.fst (Basic.cmpTy result) ((Basic.cmpTy result).prod .bool)).map w.data) (ref.term rfl)

/-- After contracting the two lets, both calls share this exact strict test. -/
def template : Body w.frag ⟨1, ty (set elem)⟩ :=
  let ctx := ((Ctx.push Fin.elim0 comparison).push (set elem)).push (set elem)
  let tag : Ref w.frag 1 := ⟨_, i.lt.sym, fun _ => .bool⟩
  let p : Term w.frag ctx (Basic.cmpTy elem) :=
    .lam (.lam (lem_app% (equal i) [lem_app% (Term.var 4) [.var 1, .var 0], tag.term rfl]))
  let xs : Term w.frag ctx ((set elem).arr elem.list) :=
    .app (Lists.Inline.Literal.ident _ i.convert.sym) p
  .lam (.lam (.lam (lem_app% (Lists.Inline.Literal.ident _ i.lex.sym)
    [.var 2, .app xs (.var 1), .app xs (.var 0)])))

structure Checked (w : World) (key : Key) extends Inputs w key where
  equality : Recursion.Ranked.Equality w (equal toInputs)
  agrees : @Term.value _ w.types _ _ w.runtime (template toInputs) = consumer.value

/-- Refuse missing bodies, changed symbols or substitutions, and dictionary
fields that cannot be certified as structural equality. -/
def validate? (w : World) (on : w.rules.isSome) (key : Key) : Option (Checked w key) := do
  let i : Inputs w key := ⟨← resolve w key (dict (result : Ty 0)), ← resolve w ["Basic_classes", "LT"] constructor,
    ← resolve w ["List", "lexicographicCompareBy"] (ty elem.list),
    ← resolve w Op.ordered.slot.key Op.ordered.profile.lower.body,
    ← resolve w ["Set_extra", "setCompareBy"] (ty (set elem))⟩
  let ⟨ok⟩ ← i.consumer.check w.symbolEq (template i)
  let ⟨law⟩ ← Recursion.Ranked.equality w on 6 (equal i)
  return ⟨i, law, ok⟩

abbrev Label (w : World) := @Val 0 w.types Fin.elim0 result

def lt : Label w := i.lt.value (fun _ => ⟨Bool, false⟩)

def Checked.less (q : Checked w key) (δ : TyEnv 1) (c : (δ 0).carrier → (δ 0).carrier → Label w)
    (x y : (δ 0).carrier) : Bool :=
  @Term.value _ w.types _ _ w.runtime (equal q.toInputs) Fin.elim0 (c x y) (lt q.toInputs)

end Silmaril.Logic.Lem.Library.Collections.Ordered.Consumer
