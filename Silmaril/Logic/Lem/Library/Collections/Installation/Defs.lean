module

public import Silmaril.Logic.Lem.Library.Numbers.Installation.Defs
public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Defs
public import Silmaril.Logic.Lem.Library.Collections.Ordered.Defs

/-! # Original collection specifications and their incoming symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Installation
open Core Elaboration
open Classes.Reconstruction.Declarations (Added Recorded prior)
open Numbers.Installation (Defines defines?)

variable {D : TypeModel} {t : Surface.Target} {r : Rules} {lib : Supply D}
    (inc : Component (rules lib t) r D) (cls : Component (Classes.Adapter.rules t) r D)
    {w v : World}

/-- Use the same component as the installer, including in a larger policy. -/
def here (hr : w.rules = some r) (hd : w.types = D) :
    Pattern.Includes (w.runtimeAt hd) (model lib) :=
  includeThrough (inc.includes hr hd) (Basis.onSelf (model lib))

def standardPart (p : Standard.Prepared t) (i : Component p.rules r p.types) :
    Component (rules p.collections t) r p.types :=
  let cat := (Component.right (a := Standard.siteRules t) (b := p.libraryRules) rfl).trans (p.cataloguePart.trans i)
  (Component.right (a := p.printerRules.union p.wordRules p.selected.symm) (b := rules p.collections t) rfl).trans cat

/-- Check the projected note, including every class identity and parameter position. -/
def posted? (hr : w.rules = some r) (n : NoteType w.rules) (expected : Classes.Adapter.Note) :
    Option (PLift (Recorded cls hr (.note w n) expected)) := do
  let ⟨x, hx⟩ ← (cls.notes.get? (cast (congrArg NoteType hr) n)).attach
  let same : (a b : Classes.Adapter.Note) → Option (PLift (a = b))
    | .definition k q, .definition l z | .typeOnly k q, .typeOnly l z =>
      letI := sameProfile
      if h : k = l ∧ q = z then some ⟨by rw [h.1, h.2]⟩ else none
    | _, _ => none
  let ⟨eq⟩ ← same x expected
  return ⟨by
    change ((cast (congrArg NoteType hr) n :: w.notesFor hr).filterMap cls.notes.get?) = _
    erw [List.filterMap_cons, hx, eq]; rfl⟩

/-- Exactly one fresh definition followed by its definition note. -/
def added? (hr : w.rules = some r) (o : Op) (b : Body w.frag o.profile.lower) :
    {v : World} → (f : Extension w v) →
    Option (PLift (Added w o.slot.key _ b f ∧ Recorded cls hr f (.definition o.slot.key o.profile)))
  | _, .comp g (.note _ x) => do
    let ⟨added⟩ ← defines? o.slot.key b g
    let ⟨note⟩ ← posted? cls (g.rules_eq.trans hr) x (.definition o.slot.key o.profile)
    return ⟨by cases added with | add fresh => exact ⟨.mk fresh x, note⟩⟩
  | _, _ => none

structure Binding (f : Extension w v) (s : Scope) (d : Surface.Decl) (pub : Publication) where
  on : w.rules = some r
  types : w.types = D
  op : Op
  supplied : (lib op).isSome
  source : Origin t s (prior cls on s) op d.val
  published : pub = op.publication
  added : Added w op.slot.key _ ((body lib op supplied).map (here inc on types).hom) f
  recorded : Recorded cls on f (.definition op.slot.key op.profile)

def check? (hr : w.rules = some r) (hd : w.types = D) (f : Extension w v)
    (s : Scope) (d : Surface.Decl) (pub : Publication) : Option (Binding inc cls f s d pub) := do
  let .spec x .. := d.val | none
  let o ← external? t (s.key x.val)
  if ok : (lib o).isSome ∧ pub = o.publication then
    let src ← (checkSource t s (prior cls hr s) o d).toOption
    let ⟨h⟩ ← added? cls hr o ((body lib o ok.1).map (here inc hr hd).hom) f
    return ⟨hr, hd, o, ok.1, src.down, ok.2, h.1, h.2⟩
  else none

def contract : Reconstruction.Whole.Contract := fun f s d p _ => Nonempty (Binding inc cls f s d p)

variable {inc cls} {f : Extension w v} {s : Scope} {d : Surface.Decl} {pub : Publication}

theorem Binding.noOperands (a : Binding inc cls f s d pub) : Reconstruction.Whole.operands d.val = [] := by
  have h := a.source
  generalize d.val = node at h ⊢
  cases h; rfl

def Binding.installation (a : Binding inc cls f s d pub) :
    Reconstruction.Whole.Installation (contract inc cls) f s d pub :=
  let zero := congrArg List.length a.noOperands
  ⟨fun j => (j.cast zero).elim0, ⟨a⟩, fun j => (j.cast zero).elim0⟩

def Binding.slot (a : Binding inc cls f s d pub) : w.frag.Const a.op.profile.lower :=
  (here inc a.on a.types).hom _ (.op a.op a.supplied)

/-- Equality of the entire polymorphic functions, including dictionary
arguments, in the candidate's carriers. -/
def Exports (f : Extension w v) (k : Key) {q : Scheme} (slot : w.frag.Const q)
    (N : Interpretation v.frag) : Prop :=
  ∃ c, v.lookup k = some ⟨q, c⟩ ∧ N.terms q c = (N.reduct f.hom).terms q slot

theorem Exports.along {k q} {slot : w.frag.Const q} {z} (g : Extension v z) {N : Interpretation z.frag}
    (h : Exports f k slot (N.reduct g.hom)) : Exports (f.comp g) k slot N := by
  obtain ⟨c, found, eq⟩ := h
  exact ⟨g.hom _ c, g.lookup found, eq⟩

end Silmaril.Logic.Lem.Library.Collections.Installation
