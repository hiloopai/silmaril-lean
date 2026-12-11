module

public import Silmaril.Logic.Lem.Directives.Cmm.Whole.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Equality

/-! # Checking relational printers and set definitions at the cut -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Cmm.Whole
open Core Elaboration Reconstruction

variable (p : Standard.Prepared .hol) {r : Rules} (inc : Component p.rules r p.types)
  {w v : World} (hr : w.rules = some r) (hd : w.types = p.types) (s : Scope) (pub : Publication)

def entry? (d : Surface.Decl) (f : Extension w v) : Option (Entry p inc s hr f d pub) :=
  match d, f with
  | ⟨l, .directive (.termRep .hol .function id [] (.replacement ⟨pos, .backend text⟩))⟩, .id _ => do
    let some o := Standard.Cmm.candidate s (written id pos text) | none
    let some ⟨site⟩ := Standard.Cmm.site? s o (written id pos text) | none
    let info := Classes.Adapter.inventory ((p.classes.trans inc).readNotes hr) s.visible
    let some ⟨q, hq⟩ := Classes.Adapter.frozen info o.key (qualified o).lower | none
    if ok : text = o.token ∧ pub = o.publication ∧ q = qualified o then do
      let some i := inputs? p inc w hr hd | none
      let some c := (o.check i).toOption | none
      return ok.1.symm ▸ ok.2.1.symm ▸ Entry.existing (l := l) o (ok.1 ▸ site) (by rw [ok.2.2] at hq; exact hq) c
    else none
  | ⟨l, .directive (.termRep .hol .function id [] (.replacement ⟨pos, .backend text⟩))⟩,
      f => do
    let some o := candidate s (written id pos text) | none
    let some ⟨site⟩ := site? s o (written id pos text) | none
    if ok : text = o.name ∧ pub = o.publication ∧ s.pending.lookup o.name = some o.signature ∧
        w.familyAt o.key = none then do
      let some i := inputs? p inc w hr hd | none
      let some ⟨step⟩ := Library.Numbers.Installation.defines? o.key (i.term o) f | none
      return ok.1.symm ▸ ok.2.1.symm ▸ Entry.defined (l := l) o i (ok.1 ▸ site) ok.2.2.1 ok.2.2.2 step
    else none
  | _, _ => none

def reader : Whole.InstallReaderAt (law p inc) (some r) p.types :=
  fun {_ s d pub} hr hd i =>
    match entry? p inc hr hd s pub d i.extension with
    | none => none
    | some a =>
      if here : s.remaining.head? = some d then
        some ⟨certificate a hd i.justified here, hr, a, hd, i.justified, here, rfl⟩
      else none

theorem reader_iff {d} (i : CheckedInstallation w s d pub) :
    (reader p inc hr hd i).isSome ↔
      (entry? p inc hr hd s pub d i.extension).isSome ∧ s.remaining.head? = some d := by
  unfold reader
  cases entry? p inc hr hd s pub d i.extension <;> simp

end Silmaril.Logic.Lem.Directives.Cmm.Whole
