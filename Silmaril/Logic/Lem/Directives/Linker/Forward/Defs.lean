module

public import Silmaril.Logic.Lem.Classes.Adapter.Defs

/-! # A pure representation of a preceding signature

The class inventory carries the frozen scheme across module boundaries.
Only the original val introduces spellings. A replacement checks a closed
Lem term at the plain type before abstracting the dictionary prefix.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Forward
open Core Elaboration
open Classes (Qualified)

def publication {ns lookup ty} (x : String) (ascii : Option String)
    (a : Classes.Source.SignatureIn ns lookup ty) : Publication :=
  { forwardSpec := some (x, ascii)
    metadata := if a.needs.isEmpty then [] else [Classes.Adapter.qualifiedTag x]
    schemeKeys := a.shape.toList.map fun z => (x, ⟨a.sig.scheme, z.val⟩) }

def abstractBody {F : Fragment} (q : Qualified) (b : Body F q.plain) : Body F q.lower :=
  let ds := q.domains Ty.param
  Classes.abstractArgs ds (Indreln.Binders.rename (Indreln.Binders.outer Fin.elim0 ds) b)

structure Written (t : Surface.Target) (s : Scope) (d : Surface.DeclNode) (k : Key) where
  dst : Surface.Target
  path : Surface.Path
  xs : List Surface.Name
  rhs : Surface.Expr
  original : d = .directive (.termRep dst .function path xs (.replacement rhs))
  selected : t == dst
  subject : Address s.visible .function path k
  valid : formalsOK s.visible (xs.map variablePattern)
  unlocked : locked t s.visible path k = false
  pureRhs : Inactive.Replacement.quoted rhs = false

def Written.closed {t s d k} (a : Written t s d k) : Surface.Expr :=
  curry (a.xs.map variablePattern) a.rhs

def written? (t : Surface.Target) (s : Scope) (k : Key) :
    (d : Surface.DeclNode) → Option (Written t s d k)
  | .directive (.termRep dst .function p xs (.replacement e)) => do
    let ⟨key, hk⟩ ← (address s.visible .function p).toOption
    if ok : key = k ∧ (t == dst) ∧ formalsOK s.visible (xs.map variablePattern) ∧
        locked t s.visible p k = false ∧ Inactive.Replacement.quoted e = false then
      return ⟨dst, p, xs, e, rfl, ok.2.1, ok.1 ▸ hk, ok.2.2.1, ok.2.2.2.1, ok.2.2.2.2⟩
    else none
  | _ => none

variable {w : World} {r : Rules}

def prior (w : World) (hr : w.rules = some r) (m : NoteMap Classes.Adapter.Note r.Note) (s : Scope) :=
  Classes.Adapter.inventory ((w.notesFor hr).filterMap m.get?) s.visible

inductive Reserves : Frame → Scope → Surface.Decl → Publication → Frame → Prop where
  | spec (w : World) {r} (hr : w.rules = some r) (m : NoteMap Classes.Adapter.Note r.Note)
      {s l n ascii ty} (a : Classes.Source.SignatureIn s.visible ((prior w hr m s).constraints s.visible) ty) :
      w.lookup (s.key n.val) = none → w.familyAt (s.key n.val) = none →
      Reserves w.frame s ⟨l, .spec n ascii ty⟩ (publication n.val ascii a)
        (w.prepend (w.noteOf hr (m.put (.specification (s.key n.val) (a.sig.params, a.qualified))))).frame

inductive Implements (t : Surface.Target) :
    (w : Frame) → Scope → Surface.Decl → Publication → Frame → List (DeclPremise w.frag) → Prop where
  | define (w : World) {r} (hr : w.rules = some r) (m : NoteMap Classes.Adapter.Note r.Note)
      {s d k ps q c} (a : Written t s d.val k) (b : Body w.frag q.plain) :
      (prior w hr m s).specs.lookup k = some (ps, q) →
      w.lookup k = none → w.familyAt k = none → a.xs.length ≤ arity q.plain.body →
      Classes.Adapter.ChildOf s.visible ps [] a.closed.val b c →
      Implements t w.frame s d (annotateKey k)
        ((w.extend k q.lower (abstractBody q b)).prepend (w.noteOf hr (m.put (.definition k q)))).frame [c]

def rules (t : Surface.Target) : Rules where
  target := t
  declaration := Reserves
  declarationStep := Implements t

end Silmaril.Logic.Lem.Directives.Linker.Forward
