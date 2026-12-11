module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Read

/-! # Keeping the expression reader's chosen trees at their original positions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Core Elaboration Expression

variable {P : Profile} {A : Alignment P} {r : Option Rules} {D : TypeModel}
    (R : ReaderAt A r D) {w v : World} {js : List Job}

/-- The issued term is fixed by its erasure. The last equality identifies
the actual reader result even if several trees can emit that term. -/
structure Saved.Reading (b : Saved w) where
  rules : w.rules = r
  types : w.types = D
  term : b.site.Code w.frag
  issued : term.erase = b.linked
  result : Read.Result w b.ns (A.code w b.ns b.params) (A.ok w b.ns b.params)
    b.site.locals b.site.ctx b.site.node term
  read : R.expression w rules types b.ns b.params b.site.locals b.site.ctx b.site.node term = some result

def ReaderAt.saved? (hr : w.rules = r) (hd : w.types = D) (b : Saved w)
    (term : b.site.Code w.frag) (same : term.erase = b.linked) : Option (Saved.Reading R b) :=
  match h : R.expression w hr hd b.ns b.params b.site.locals b.site.ctx b.site.node term with
  | none => none
  | some u => some ⟨hr, hd, term, same, u, h⟩

def ReaderAt.matrix? (hr : w.rules = r) (hd : w.types = D) {ns} (e : Surface.Expr) (c : ClaimBody w ns e.val) :
    Option (Saved.Reading R (Saved.claim ns e (eraseMatrix c))) :=
  match c with
  | .concrete t => R.saved? hr hd _ t.term rfl
  | .schema _ _ _ _ t => R.saved? hr hd _ t.term rfl

/-- Installation callbacks certify existence. They need not enumerate
a possibly infinite family of operand trees. -/
def Row.Reading {j} : Row j → Type 1
  | .definition (ns := ns) (rhs := e) _ sig b => Saved.Reading R (Saved.definition ns e sig b)
  | .claim (ns := ns) (e := e) _ b => Saved.Reading R (Saved.claim ns e b)
  | .install (s := s) (d := d) (p := p) f => ULift (PLift (∃ x : Installation P.install f s d p, A.install x))

abbrev Readings (a : Script w js v) := ∀ i, Row.Reading R (row a i)

def FileReadings {reg w fs out v} : Chain reg w fs out v → Type 1
  | .nil .. => PUnit
  | .cons a tail => Readings R a.script × FileReadings tail

namespace ReaderAt

/-- Data-retaining counterpart of `code?`. Each callback runs once. -/
def readings? {w js v} (c : Code w js v) (hr : w.rules = r) (hd : w.types = D) :
    Option (Readings R (eraseCode c)) :=
  match c with
  | .done _ => some (fun i => i.elim0)
  | .install i _ tail => do
    let h ← (R.install hr hd i).map ULift.up
    let rest ← readings? tail (i.extension.rules_eq.trans hr) (i.extension.types_eq.trans hd)
    return Fin.cases h rest
  | .defn (ns := ns) (e := e) sig t _ _ tail => do
    let u ← R.saved? hr hd (Saved.definition ns e sig t.term.erase) t.term rfl
    let rest ← readings? tail hr hd
    return Fin.cases u rest
  | .claim (e := e) t tail => do
    let u ← R.matrix? hr hd e t
    let rest ← readings? tail hr hd
    return Fin.cases u rest

def readFiles? {t reg w fs out v} (c : Files t reg w fs out v) (hr : w.rules = r) (hd : w.types = D) :
    Option (FileReadings R (eraseFiles c)) :=
  match c with
  | .nil .. => some .unit
  | .cons a tail => do
    let first ← R.readings? a.code hr hd
    let rest ← readFiles? tail (a.code.extension.rules_eq.trans hr) (a.code.extension.types_eq.trans hd)
    return (first, rest)

end ReaderAt

variable {R}

/-- Expression branches project the saved result directly. Only the
installation branch selects a witness from a proposition. -/
noncomputable def Row.Reading.matched {j} (b : Row j) :
    Row.Reading R b → {x : b.Tree P // b.Matches A x} :=
  match b with
  | .definition .. => fun u => ⟨⟨u.result.tree⟩, Saved.ofResult u.issued u.result⟩
  | .claim .. => fun u => ⟨⟨u.result.tree⟩, Saved.ofResult u.issued u.result⟩
  | .install _ => fun h => ⟨h.down.down.choose, h.down.down.choose_spec⟩

noncomputable def FileReadings.matched {t reg w fs out v} (a : Chain reg w fs out v) :
    a.Typed t → FileReadings R a → {x : ChainTree P t a // ChainTree.Matches A a x} :=
  match a with
  | .nil .. => fun _ _ => ⟨.unit, trivial⟩
  | .cons b tail => fun h u =>
    let rows := fun i => Row.Reading.matched (row b.script i) (u.1 i)
    let block := Classical.choice ((block_iff rfl).mp h.1.layout)
    let rest := FileReadings.matched tail h.2 u.2
    ⟨(⟨h.1, block, fun i => (rows i).val⟩, rest.val), fun i => (rows i).property, rest.property⟩

variable {t : Surface.Target} {reg : Registry} {fs : List Surface.File}

/-- Executable evidence along the checked history. -/
structure Certificate (R : ReaderAt A r D) (b : Build t reg w fs) where
  readings : FileReadings R (eraseFiles b.files)

def ReaderAt.readBuild? (R : ReaderAt A r D) (b : Build t reg w fs) (hr : w.rules = r) (hd : w.types = D) :
    Option (Certificate R b) :=
  (R.readFiles? b.files hr hd).map Certificate.mk

variable {b : Build t reg w fs}

noncomputable def Certificate.tree (u : Certificate R b) : BatchTree P t fs (eraseBuild b) :=
  ⟨b.perm, (FileReadings.matched _ (files_typed b.files) u.readings).val⟩

theorem Certificate.matches (u : Certificate R b) : u.tree.Matches A :=
  (FileReadings.matched _ (files_typed b.files) u.readings).property

end Silmaril.Logic.Lem.Reconstruction.Whole
