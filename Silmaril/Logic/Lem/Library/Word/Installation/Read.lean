module

public import Silmaril.Logic.Lem.Library.Word.Installation.Defs

/-! # Recover a word header from the actual installation at its lexical position -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Installation
open Core Elaboration
open Numbers.Installation (defines?)
open Reconstruction.Whole (operands)
variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
    {w v : World} (on : w.rules = some r) (hd : w.types = p.types)
    (s : Scope) (d : Surface.Decl) (pub : Publication)

def carrier? (f : Extension w v) : Option (Carrier p f s d pub) :=
  match src : d.val with
  | .types [a] => do
    if ok : s.path = ["Machine_word"] ∧ p.size.isNone = false then
      match h : opaque? (Standard.wordProfile p.size) a with
      | some c => do
        if eq : pub = {types := [c]} ∧ pub.valid s then
          let ⟨unchanged⟩ ← Unavailable.Inactive.Whole.unchanged? f
          return ⟨hd, ok.2, ok.1, a, src, c, h, eq.1, eq.2, unchanged⟩
        else none
      | none => none
    else none
  | _ => none

/-- A Size declaration adds the wrapper first, then exactly one
note in the class component. Reject any other intervening effects. -/
def sized? (o : SizeOp) (sig : SizeHeader s (Classes.Adapter.inventory
    ((p.classes.trans inc).readNotes on) s.visible) o d.val) (u : Body w.frag (Symbol.sized o).scheme) :
    {v : World} → (f : Extension w v) → Option (PLift (Effect p inc s d on (.sized o) u f))
  | _, .comp g (.note _ n) => do
    let ⟨add⟩ ← defines? (Symbol.sized o).key u g
    match h : (p.classes.trans inc).notes.get? (cast (congrArg NoteType (g.rules_eq.trans on)) n) with
    | some (.definition k q) =>
      if eq : k = o.key ∧ q = o.qualified then
        some ⟨.sized g n rfl sig add (by rw [eq.1, eq.2] at h; exact h)⟩
      else none
    | _ => none
  | _, _ => none

def binding? (f : Extension w v) : Option (Binding p inc f s d pub) := do
  let .spec x none _ := d.val | none
  let candidate ← find? p.backend.target (s.key x.val)
  if candidate.sizeOp?.isSome then
    let info := Classes.Adapter.inventory ((p.classes.trans inc).readNotes on) s.visible
    let ⟨o, src, eq, sig⟩ ← (checkSize p.backend info s d pub).toOption
    if has : p.size.isNone = false then
      let ⟨ok⟩ ← sized? p inc on s d o sig ((Symbol.sized o).body.map (inclusion p inc on hd)) f
      return ⟨on, hd, .sized o, fun _ => has, src, eq, ok⟩
    else none
  else
    let ⟨e, src⟩ ← (checkSpec p.backend.target s d).toOption
    if ok : e.sizeOp? = none ∧ pub = e.publication ∧
        (e.owner = ["Machine_word"] → p.size.isNone = false) then
      let ⟨add⟩ ← defines? e.key (e.body.map (inclusion p inc on hd)) f
      return ⟨on, hd, e, ok.2.2, src, ok.2.1, .plain ok.1 add⟩
    else none

variable {p inc s d pub} {f : Extension w v}

theorem Binding.noOperands (b : Binding p inc f s d pub) : operands d.val = [] := by
  have h := b.origin
  generalize d.val = node at h ⊢
  cases h; rfl

def Binding.installation (b : Binding p inc f s d pub) :
    Reconstruction.Whole.Installation (contract p inc) f s d pub :=
  let zero := congrArg List.length b.noOperands
  ⟨fun j => (j.cast zero).elim0, ⟨b.on, .inr ⟨b⟩⟩, fun j => (j.cast zero).elim0⟩

def Carrier.installation (a : Carrier p f s d pub) (inc : Component p.rules r p.types)
    (on : w.rules = some r) : Reconstruction.Whole.Installation (contract p inc) f s d pub :=
  let zero : (operands d.val).length = 0 := by rw [a.written]; rfl
  ⟨fun j => (j.cast zero).elim0, ⟨on, .inl ⟨a⟩⟩, fun j => (j.cast zero).elim0⟩

end Silmaril.Logic.Lem.Library.Word.Installation
