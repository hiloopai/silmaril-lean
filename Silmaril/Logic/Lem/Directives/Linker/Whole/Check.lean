module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Carriers.Hooks

/-! # Checking non-field directives at their actual installation cut -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole
open Core Elaboration Reconstruction

local instance : DecidableEq Surface.Target := fun t u =>
  decidable_of_iff (t == u) (by cases t <;> cases u <;> simp +decide)

variable {w v : World} {r : Rules} {t : Surface.Target} {D : TypeModel}

/-- Components locate the reservations and dictionary profiles in a
composed history. No projection of untyped notes is trusted. -/
structure Config (t : Surface.Target) (r : Rules) (D : TypeModel) where
  selected : r.target = t
  formats : Option (Component (External.rules t) r D) := none
  classes : Option (Component (Classes.Adapter.rules t) r D) := none
  hooks : Hooks (some r) D
  fuel : Nat := 512
  carriers : Σ heads, List (Carriers.Binding D heads) := ⟨[], []⟩

def Config.bodies (c : Config t r D) (w : World) (hr : w.rules = some r) (hd : w.types = D)
    (ns : Namespace) : Bodies w ns :=
  fun ps => synthUsing w (c.hooks.runGroup w hr hd) ns ps c.fuel

variable (c : Config t r D) (hr : w.rules = some r) (hd : w.types = D) (s : Scope) (d : Surface.Decl) (pub : Publication)

def live? (k : Key) : Option {sig // Live t w s.visible k sig} :=
  match found : w.lookup k with
  | none => none
  | some ⟨sig, _⟩ => do
    if plain : ((w.claimSignatures s.visible).lookup k).any (fun u => u.2.2.isNone) then
      return ⟨sig, .plain found plain⟩
    let inc ← c.classes
    let q ← Classes.Adapter.frozen (Classes.Adapter.inventory (inc.readNotes hr) s.visible) k sig
    if agrees : ((w.claimSignatures s.visible).lookup k).map Sigma.fst = some q.val.plain then
      return ⟨q.val.plain, .qualified hr inc found q.property agrees⟩
    else none

def recorded? (k : Key) (f : Extension w v) : Option (PLift (Recorded t s k f pub)) :=
  match f with
  | .id _ =>
    let x := k.getLastD ""
    if h : s.key x = k ∧ pub = {metadata := [x]} then
      some ⟨h.2.symm ▸ .localSlot h.1⟩
    else none
  | .note _ n => do
    let inc ← c.formats
    let key : Option Key := inc.notes.get? (cast (congrArg NoteType hr) n)
    if h : key = some k ∧ k ∉ (show List Key from inc.readNotes hr) ∧ pub = annotateKey k then
      return ⟨h.2.2.symm ▸ .note hr inc h.1 h.2.1⟩
    else none
  | _ => none

abbrev Offer (t : Surface.Target) (f : Extension w v) :=
  {rows : Slots w d // Header t s f d pub rows}

def external? (f : Extension w v) : Option (Offer s d pub t f) := do
  let proposal ← External.propose t s d.span d.val
  match ← proposal.toOption with
  | .inl a =>
    let ⟨h⟩ ← recorded? c hr s pub (External.slot true a.key) f
    have empty : Whole.operands d.val = [] := congrArg Whole.operands a.original
    return ⟨_, .sorts a empty h⟩
  | .inr a =>
    let ⟨h⟩ ← recorded? c hr s pub (External.slot false a.key) f
    let ⟨sig, live⟩ ← live? c hr s a.key
    let p ← (External.checkInputs (c.bodies w hr hd s.visible) a sig).toOption
    return ⟨_, .special p.val h (p.property.1.symm ▸ live) p.property.2⟩

def preserves? : Option (PLift (Preserves t w.frame s d pub w.frame)) := do
  let proposal ← Linker.propose t s d.span d.val
  let ⟨cmd, rule⟩ ← proposal.toOption
  if eq : cmd.publication s = pub then
    let check : (cmd : Command) → Plans t s d.val cmd →
        Option (PLift (Preserves t w.frame s d (cmd.publication s) w.frame))
      | .spec .., h => some ⟨.spec h⟩
      | .typeRep _, h => some ⟨.typeRep h⟩
      | .ignore, h => some ⟨.ignore h⟩
      | .admin sym _, h =>
        if ok : known w.frame s sym ∧ renameFree t s d.val sym then some ⟨.metadata h ok.1 ok.2⟩
        else none
      | .template .., _ => none
    let ⟨h⟩ ← check cmd rule
    return ⟨eq ▸ h⟩
  else none

def libraryRename? : Option (Offer s d pub t (.id w)) :=
  match d with
  | ⟨_, .directive (.renameModule ts _)⟩ =>
    if h : Library.Adapter.libraryModule s.path ∧ selected t ts ∧ pub = Library.Adapter.renameSite then
      some ⟨_, h.2.2.symm ▸ Header.libraryRename h.1 h.2.1⟩
    else none
  | _ => none

def direct? : Option (Offer s d pub t (.id w)) := do
  if empty : Whole.operands d.val = [] then
    if let some ⟨h⟩ := preserves? (t := t) (w := w) s d pub then
      return ⟨_, .direct empty (.inl h)⟩
    if ok : Unavailable.required pub d.val ∧
        ((pub.unavailable.isSome || pub.qualifiedUnavailable.isSome) → pub.awaitUndefined) then
      let h ← (Unavailable.validate t s d pub).toOption
      return ⟨_, .direct empty (.inr (.inr ⟨h.down ok.1, ok.2, rfl⟩))⟩
    if let some o := libraryRename? s d pub then return o
    let prop ← Carriers.proposal t c.carriers.2 s d.val
    let ⟨k, h⟩ ← prop.toOption
    if eq : pub = annotateKey k then
      have site : Carriers.Site t w.types s d.val k := hd.symm ▸ h
      return ⟨_, .direct empty (.inr (.inl ⟨k, site, eq, rfl⟩))⟩
    else none
  else none

end Silmaril.Logic.Lem.Directives.Linker.Whole
