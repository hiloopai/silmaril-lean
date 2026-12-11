module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.Check
public import Silmaril.Logic.Lem.Library.Collections.Unavailable.Thms
public import Silmaril.Logic.Lem.Library.Basic.Defs

/-! # The public subject of a library printer -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
open Core Elaboration Library

/-- A foreign notation never supplies the implementation of an extremum.
Keep the checked qualified record and both vacancy facts at the cut. -/
inductive Status (t : Surface.Target) (w : World) (s : Scope) (d : Surface.DeclNode) (p : Publication)
    (k : Key) (sig : Scheme) : Prop where
  | live : Live t w s.visible k sig → Status t w s d p k sig
  | missing : Collections.Unavailable.Extrema t w.frame s d p →
      s.exports.unavailable k = some sig → w.lookup k = none → w.familyAt k = none → Status t w s d p k sig

def termPublication (k : Key) : Publication :=
  if k.dropLast == ["Basic_classes"] then Basic.notationSite (k.getLastD "") else Lists.publication k

structure Subject (t : Surface.Target) (w : World) (s : Scope) (id : Surface.Path)
    (xs : List Surface.Name) (rhs : Surface.TermRep) (p : Publication) where
  key : Key
  sig : Scheme
  resolved : s.visible.Resolves (components id) key
  owner : s.path = key.dropLast
  status : Status t w s (.directive (.termRep t .function id xs rhs)) p key sig
  publication : p = termPublication key
  unlocked : locked t s.visible id key = false
  fresh : Lists.free s p
  operands : operandsOK .function (arity sig.body) xs rhs
  binders : formalsOK s.visible (xs.map variablePattern)

variable {w : World} {t : Surface.Target} {r : Rules} {D : TypeModel}
  (c : Config t r D) (hr : w.rules = some r) (s : Scope) (p : Publication)

def status? (k : Key) (d : Surface.Decl) : Option {sig // Status t w s d.val p k sig} := do
  if let some ⟨sig, h⟩ := live? c hr s k then return ⟨sig, .live h⟩
  match typed : s.exports.unavailable k with
  | none => none
  | some sig =>
    let inc ← c.classes
    let o ← Collections.external? t k
    let info := Classes.Adapter.inventory (inc.readNotes hr) s.visible
    let ⟨h⟩ ← (Collections.Unavailable.checkExtremum (t := t) w info s d p o).toOption
    if ok : w.lookup k = none ∧ w.familyAt k = none then
      return ⟨sig, .missing h.1 typed ok.1 ok.2⟩
    else none

def subject? (l : Surface.Span) (id : Surface.Path) (xs : List Surface.Name) (rhs : Surface.TermRep) :
    Option (Subject t w s id xs rhs p) := do
  let ⟨key, found⟩ ← (s.visible.resolve l (components id)).toOption
  let ⟨sig, h⟩ ← status? c hr s p key ⟨l, .directive (.termRep t .function id xs rhs)⟩
  if ok : s.path = key.dropLast ∧ p = termPublication key ∧ locked t s.visible id key = false ∧
      Lists.free s p ∧ operandsOK .function (arity sig.body) xs rhs ∧ formalsOK s.visible (xs.map variablePattern) then
    return ⟨key, sig, found, ok.1, h, ok.2.1, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2.1, ok.2.2.2.2.2⟩
  else none

end Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
