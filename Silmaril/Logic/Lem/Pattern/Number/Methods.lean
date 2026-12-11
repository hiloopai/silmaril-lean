module

public import Silmaril.Logic.Lem.Pattern.Number.Terms
public import Silmaril.Logic.Lem.Pattern.Resolver.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Defs

/-! # Resolve the implicit operations of a numeric pattern before its branch -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Number
open Core Elaboration
open Classes.Adapter (Context Installed Exposes methodKey)

variable {n : Nat} {w : World} {a b : Ty n}

/-- The absolute class method and a fully selected dictionary, including
its prerequisites. No local dictionary is guessed or manufactured. -/
inductive Projected (w : World) (ctx : Context) (rs : List (Classes.Entry w.frag))
    (path key : Key) (a : Ty n) : {b : Ty n} → Closed w.frag b → Prop where
  | intro {c : Classes.Class} {i : c.Field} {u : Closed w.frag (c.dict a)}
      {p : Classes.Evidence w.frag ⟨c, a⟩} :
      c.path = path → Exposes w ctx key ⟨_, .method c i⟩ →
      Classes.Selected rs p → Classes.Builds (fun _ => none) p u →
      Projected w ctx rs path key a (Classes.Dictionary.project w.data u i)

def project? (w : World) (ctx : Context) (rs : List (Classes.Entry w.frag))
    (path key : Key) (a b : Ty n) : Option {u : Closed w.frag b // Projected w ctx rs path key a u} :=
  match h : ctx.methods.lookup key with
  | none => none
  | some ⟨c, i⟩ => do
    if ok : c.path = path ∧ key = methodKey c i ∧ ctx.replacements.lookup key = none ∧ c.field a i = b then
      let sym ← Classes.Link.qualified? w key (c.signature i)
      match eq : Classes.synth rs 512 (Γ := Fin.elim0) (fun _ => none) ⟨c, a⟩ with
      | none => none
      | some u =>
        let out := Classes.Dictionary.project w.data u i
        have pr : Projected w ctx rs path key a out := by
          obtain ⟨p, sel, build⟩ := Classes.synth_sound eq
          exact .intro ok.1 (.method c i sym.val h ok.2.1 ok.2.2.1 sym.property) sel build
        some (ok.2.2.2 ▸ ⟨out, pr⟩)
    else none

variable {base : TypeModel} {hd : w.types = Library.Scalar.types base}

/-- All three projections use the same ordered, installed inventory.
The threshold is the conversion of the entire written numeral. -/
def Selected (lib : Library.Adapter.Imports base w hd) (ctx : Context) (ns : Namespace)
    (k : Nat) (o : Ops w.frag a) : Prop :=
  Classes.Adapter.HasNumerals w ctx ns ∧ Classes.Grouping.clear a ∧ Classes.isParam a = false ∧
  ∃ rs conv, Installed w ctx.factories rs ∧
    Projected w ctx rs Classes.Adapter.numeralClass.path Classes.Adapter.conversionKey a conv ∧
    Projected w ctx rs ["Basic_classes", "Ord"] ["Basic_classes", "<="] a o.le ∧
    Projected w ctx rs ["Num", "NumMinus"] ["Num", "-"] a o.sub ∧
    o.numeral = Library.Adapter.applyNumeral lib conv k

def select? (lib : Library.Adapter.Imports base w hd) (ctx : Context) (ns : Namespace)
    (k : Nat) (a : Ty n) : Option {o : Ops w.frag a // Selected lib ctx ns k o} := do
  if ok : Classes.Adapter.HasNumerals w ctx ns ∧ Classes.Grouping.clear a ∧ Classes.isParam a = false then
    let ⟨rs, h⟩ ← Classes.Adapter.load w ctx.factories
    let ⟨conv, hc⟩ ← project? w ctx rs Classes.Adapter.numeralClass.path Classes.Adapter.conversionKey
      a (.arr Library.Scalar.numeral a)
    let ⟨le, hl⟩ ← project? w ctx rs ["Basic_classes", "Ord"] ["Basic_classes", "<="] a (.arr a (.arr a .bool))
    let ⟨sub, hs⟩ ← project? w ctx rs ["Num", "NumMinus"] ["Num", "-"] a (.arr a (.arr a a))
    return ⟨⟨Library.Adapter.applyNumeral lib conv k, le, sub⟩, ok.1, ok.2.1, ok.2.2, rs, conv, h, hc, hl, hs, rfl⟩
  else none

/-- Freeze the same class history and scalar payload inclusion as the
expression checker. The frame is the one *preceding* this job. -/
inductive Authorized (ns : Namespace) (k : Nat) (a : Ty n) : (f : Frame) → Ops f.frag a → Prop where
  | mk {r base} (w : World) (hr : w.rules = some r) (m : NoteMap Classes.Adapter.Note r.Note)
      {hd : w.types = Library.Scalar.types base} (lib : Library.Adapter.Imports base w hd) {o} :
      Selected lib (Classes.Adapter.inventory ((w.notesFor hr).filterMap m.get?) ns).context ns k o →
      Authorized ns k a w.frame o

structure Support (f : Frame) where
  operators : ∀ {n} (ns : Namespace) (k : Nat) (a : Ty n),
    Option {o : Ops f.frag a // Authorized ns k a f o}

def Support.ofWorld {r} (hr : w.rules = some r) (m : NoteMap Classes.Adapter.Note r.Note)
    (lib : Library.Adapter.Imports base w hd) : Support w.frame where
  operators ns k a :=
    let ctx := (Classes.Adapter.inventory ((w.notesFor hr).filterMap m.get?) ns).context
    (select? lib ctx ns k a).map fun ⟨o, h⟩ => ⟨o, .mk w hr m lib h⟩

def extend {f : Frame} {O : @Observations f.types} (s : Option (Support f)) (ns : Namespace)
    (r : @Resolver f.types O _ f.runtime n) : @Resolver f.types O _ f.runtime n :=
  match s with
  | none => r
  | some supported =>
    letI := f.types
    letI := O
    {r with number? := fun k a => r.number? k a <|> (supported.operators ns k a).map (·.val.offset)}

end Silmaril.Logic.Lem.Pattern.Number
