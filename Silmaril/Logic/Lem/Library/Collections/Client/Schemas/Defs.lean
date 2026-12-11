module

public import Silmaril.Logic.Lem.Library.Collections.Ordered.Thms
public import Silmaril.Logic.Lem.Library.Collections.Client.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Agreement
public import Silmaril.Logic.Lem.Shallow.Thms

/-! # Typed templates for polymorphic claims in an arbitrary linked collection library -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas
open Core Elaboration

abbrev Var : Ty 1 := .param 0
abbrev Pred := set Var
/-- The hidden SetType argument precedes the explicit arguments. -/
abbrev context (a : Ty 1) := (show Ctx 1 1 from fun _ => a).push .bool

/-- An exact, qualified runtime lookup at the dictionary-lowered scheme. -/
structure Symbol (w : World) (o : Op) where
  sym : w.frag.Const o.profile.lower
  named : w.lookup o.slot.key = some ⟨o.profile.lower, sym⟩

def symbol? (w : World) (o : Op) : Option (Symbol w o) :=
  match e : w.lookup o.slot.key with
  | none => none
  | some ⟨a, c⟩ => if h : a = o.profile.lower then
      some ⟨h ▸ c, by subst a; exact e⟩
    else none

variable {w : World}

def inst {d} {o : Op} {Γ : Ctx o.profile.plain.arity d} (u : Symbol w o) :
    Term w.frag Γ o.profile.lower.body :=
  (Ref.mk _ u.sym Ty.param : Ref w.frag _).term (Ty.subst_id _)

def reflexive (s : Symbol w .subset) : Sentence w.frag :=
  ⟨1, 2, context Pred, lem_app% (inst s) [.var 0, .var 1, .var 1]⟩

def universal (m : Symbol w .member) (u : Symbol w .universal) : Sentence w.frag :=
  ⟨1, 2, context Var, lem_app% (inst m) [.var 0, .var 1, .app (inst u) (.var 0)]⟩

abbrev LogicLib (w : World) := @Sugar.Library w.types _ w.runtime

variable (L : LogicLib w)

abbrev setsCtx : Ctx 1 3 := ((show Ctx 1 1 from fun _ => Pred).push Pred).push .bool
abbrev memberCtx : Ctx 1 4 := (((show Ctx 1 1 from fun _ => Pred).push Pred).push Var).push .bool

def irreflexive (z : Symbol w .proper) : Sentence w.frag :=
  letI := w.types
  ⟨1, 2, context Pred, L.neg (lem_app% (inst z) [.var 0, .var 1, .var 1])⟩

def strict (s : Symbol w .subset) (z : Symbol w .proper) : Sentence w.frag :=
  letI := w.types
  let left : Term w.frag setsCtx .bool := lem_app% (inst z) [.var 0, .var 1, .var 2]
  let fwd : Term w.frag setsCtx .bool := lem_app% (inst s) [.var 0, .var 1, .var 2]
  let rev : Term w.frag setsCtx .bool := lem_app% (inst s) [.var 0, .var 2, .var 1]
  ⟨1, 3, setsCtx, lem_app% (L.binary .equiv) [left, lem_app% (L.binary .conj) [fwd, L.neg rev]]⟩

inductive Binary where
  | union | inter | diff

def Binary.op : Binary → Op
  | .union => .union
  | .inter => .inter
  | .diff => .diff

def Binary.apply : (o : Binary) → Symbol w o.op → Term w.frag memberCtx Pred
  | .union, s => lem_app% (inst s) [.var 0, .var 2, .var 3]
  | .inter, s => lem_app% (inst s) [.var 0, .var 2, .var 3]
  | .diff, s => lem_app% (inst s) [.var 0, .var 2, .var 3]

def Binary.formula (op : Binary) (a b : Term w.frag memberCtx .bool) : Term w.frag memberCtx .bool :=
  letI := w.types
  match op with
  | .union => lem_app% (L.binary .disj) [a, b]
  | .inter => lem_app% (L.binary .conj) [a, b]
  | .diff => lem_app% (L.binary .conj) [a, L.neg b]

def pointwise (o : Binary) (z : Symbol w o.op) (m : Symbol w .member) : Sentence w.frag :=
  letI := w.types
  let test : Term w.frag memberCtx (.arr Pred .bool) := lem_app% (inst m) [.var 0, .var 1]
  ⟨1, 4, memberCtx, lem_app% (L.binary .equiv)
    [.app test (o.apply z), o.formula L (.app test (.var 2)) (.app test (.var 3))]⟩

variable {D : TypeModel} (h : Carriers D)

def Binary.value : (o : Binary) → o.op.Value D
  | .union => (h.executable .hol none .union).get rfl
  | .inter => (h.executable .hol none .inter).get rfl
  | .diff => (h.executable .hol none .diff).get rfl

def member : Op.member.Value D := (h.executable .hol none .member).get rfl
def univ : Op.universal.Value D := (h.executable .hol none .universal).get rfl

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} {fs : List Surface.File}
    (b : DevelopmentWith r p.types fs)

/-- Catalogue installations survive except for the separately parameterized ordered conversion. -/
def Imports : Prop :=
  ∀ (o : Op), o ≠ .ordered → b.files.jobs.any (installs o) →
    ∃ f, p.collections o = some f ∧ Realized o f b.world.frame

def logic : LogicLib b.world :=
  ⟨b.world.dataIncludes b.files.extension.rules_eq rfl, b.world.listsIncludes b.files.extension.rules_eq rfl⟩

inductive Site where
  | refl | irrefl | strict | pointwise (op : Binary) | univ

def Site.key : Site → Key
  | .refl => ["Set", "isSubsetOf_refl"]
  | .irrefl => ["Set", "isProperSubsetOf_irrefl"]
  | .strict => ["Set", "isProperSubsetOf_def"]
  | .pointwise .union => ["Set", "union_in"]
  | .pointwise .inter => ["Set", "intersection_in"]
  | .pointwise .diff => ["Set", "difference_in"]
  | .univ => ["Set_extra", "in_univ_thm"]

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas
