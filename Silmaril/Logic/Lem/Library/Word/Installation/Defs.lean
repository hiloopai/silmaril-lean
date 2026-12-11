module

public import Silmaril.Logic.Lem.Library.Word.Compatibility.Recovery.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Installation.Defs
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive.Whole
public import Silmaril.Logic.Lem.Standard.Denotation.Whole.Defs

/-! # Source headers and issued word definitions under a containing policy -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Installation
open Core Elaboration
open Numbers.Installation (Defines)
open Reconstruction.Whole (operands)
variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
    {w v : World} (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication)

/-- The source introduces a spelling for a carrier already allocated by
preparation. No value or primitive batch is added at this declaration. -/
structure Carrier where
  types : w.types = p.types
  width : p.size.isNone = false
  owner : s.path = ["Machine_word"]
  original : Surface.TypeDef
  written : d.val = .types [original]
  head : TypeCtor
  recognized : opaque? (Standard.wordProfile p.size) original = some head
  published : pub = {types := [head]}
  fresh : pub.valid s
  identity : Unavailable.Inactive.Whole.Unchanged f

/-- Include the actual prepared word basis, with all type arguments. -/
def imports (on : w.rules = some r) (hd : w.types = p.types) :
    let P := Standard.wordProfile p.size
    @Pattern.Includes (P.types p.types) _ _ (w.runtimeAt (hd.trans p.machine.eq_types.symm))
      (model p.backend P p.types) :=
  inputs p.machine.eq_types ((Compatibility.Recovery.wordPart p).trans inc) on hd

def inclusion (on : w.rules = some r) (hd : w.types = p.types) : Hom fragment w.frag :=
  letI := (Standard.wordProfile p.size).types p.types
  (imports p inc on hd).hom

/-- A plain val adds just the definition. A Size val also posts one
definition note for the same operation and ordered qualified scheme. -/
inductive Effect (p : Standard.Prepared t) (inc : Component p.rules r p.types) (s : Scope) (d : Surface.Decl)
    (on : w.rules = some r) (e : Symbol) (body : Body w.frag e.scheme) :
    {v : World} → Extension w v → Prop where
  | plain {v : World} {g : Extension w v} : e.sizeOp? = none → Defines e.key body g → Effect p inc s d on e body g
  | sized {o z} (g : Extension w z) (n : NoteType z.rules) :
      e = .sized o →
      SizeHeader s (Classes.Adapter.inventory ((p.classes.trans inc).readNotes on) s.visible) o d.val →
      Defines e.key body g →
      (p.classes.trans inc).notes.get? (cast (congrArg NoteType (g.rules_eq.trans on)) n) =
        some (.definition o.key o.qualified) →
      Effect p inc s d on e body (g.comp (.note z n))

structure Binding where
  on : w.rules = some r
  types : w.types = p.types
  op : Symbol
  configured : op.owner = ["Machine_word"] → p.size.isNone = false
  origin : Origin p.backend.target s op d.val
  published : pub = op.publication
  effect : Effect p inc s d on op (op.body.map (inclusion p inc on types)) f

def contract : Reconstruction.Whole.Contract :=
  fun {w _} f s d pub _ => w.rules = some r ∧
    (Nonempty (Carrier p f s d pub) ∨ Nonempty (Binding p inc f s d pub))

variable {p inc f s d pub}

def Binding.slot (b : Binding p inc f s d pub) : w.frag.Const b.op.scheme :=
  inclusion p inc b.on b.types _ (.symbol b.op)

/-- Every ordered argument, including each Size dictionary, is passed
to this one symbol. Other input assignments may vary freely. -/
def Binding.Agrees (b : Binding p inc f s d pub) (N : Interpretation v.frag) : Prop :=
  ∃ c, v.lookup b.op.key = some ⟨b.op.scheme, c⟩ ∧ N.terms _ c = (N.reduct f.hom).terms _ b.slot

def Carrier.Agrees (a : Carrier p f s d pub) (D : TypeModel) : Prop :=
  D.interpret a.head = ((Standard.wordProfile p.size).extend .unit).interpret a.head

variable (p inc)

/-- The designated carriers have their fixed interpretation. An arbitrary
candidate retains its incoming type interpretation through the identity.
Every admitted model of a val obeys the declared wrapper equation. -/
def meaning : Standard.Denotation.Whole.Meaning (contract p inc) :=
  fun {w v f s d pub} _ N =>
    (∀ a : Carrier p f s d pub, v = w ∧ a.Agrees w.types ∧ HEq (N.reduct f.hom) N) ∧
    (∀ b : Binding p inc f s d pub,
      b.op.Realized p.backend (Standard.wordProfile p.size) p.types v.frame ∧ b.Agrees N)

end Silmaril.Logic.Lem.Library.Word.Installation
