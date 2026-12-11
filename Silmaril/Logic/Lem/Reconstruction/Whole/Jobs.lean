module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Defs

/-! # Original source judgments at every position of a Lem script -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Core Elaboration

/-- An ordinary equation, a concrete claim or the matrix of a claim
closed by the linker's `Closes` judgment. -/
structure Saved (w : World) where
  ns : Namespace
  params : List String
  site : Expression.Site params
  linked : Linked w.frag params.length site.locals.length

variable {w v : World} {js : List Job}

def Saved.definition (ns : Namespace) (rhs : Surface.Expr) (sig : Signature)
    (term : Linked w.frag sig.params.length 0) : Saved w :=
  ⟨ns, sig.params, ⟨[], Fin.elim0, rhs.val, sig.result⟩, term⟩

def Saved.claim (ns : Namespace) (e : Surface.Expr) : Matrix w.frag → Saved w
  | .concrete b => ⟨ns, [], ⟨[], Fin.elim0, e.val, .bool⟩, b⟩
  | .schema ls ds src b => ⟨ns, ds.params, ⟨ls, ds.ctx, src, .bool⟩, b⟩

def Saved.context (b : Saved w) (P : Profile) : Context :=
  ⟨b.params, b.site.locals, b.site.ctx, b.site.type, P.forms w b.ns b.params⟩

/-- The script fixes the lexical world, exact claim or definition body,
and actual map on symbols of each installed declaration. -/
inductive Row : Job → Type 1 where
  | definition {k ns spec rhs} (w : World) (sig : Signature) (b : Linked w.frag sig.params.length 0) :
      Row (.definition k ns spec rhs)
  | claim {k ns kind e} (w : World) (b : Matrix w.frag) : Row (.claim k ns kind e)
  | install {s d p w u} (f : Extension w u) : Row (.install s d p)

/-- One lookup by position, never by spelling, equality of bodies or
membership in a subset of generated equations. -/
def row {w js v} : Script w js v → (i : Fin js.length) → Row (js.get i)
  | .done _, i => i.elim0
  | .install f rest, i => Fin.cases (.install f) (row rest) i
  | .defn sig b rest, i => Fin.cases (.definition w sig b) (row rest) i
  | .claim b rest, i => Fin.cases (.claim w b) (row rest) i

def Saved.Typed (b : Saved w) (P : Profile) : Prop := (b.context P).Typed w b.ns b.site.node

abbrev Saved.Tree (b : Saved w) (P : Profile) := (b.context P).Tree w b.ns b.site.node

/-- In particular, a schema's displayed matrix must come from
`Closes` on the written claim. A type alone cannot justify it. -/
def Row.Checked {j} : Row j → Prop
  | .definition (k := k) (ns := ns) (spec := spec) (rhs := e) w sig b => ∃ u, Equation w u k ns spec e sig b
  | .claim (ns := ns) (e := e) w b => b.Typed w ns e.val
  | .install (s := s) (d := d) (p := p) (w := w) (u := u) _ => Authorized w u s d p ∧ p.provided s w u

def Row.Typed (P : Profile) {j} : Row j → Prop
  | .definition (ns := ns) (rhs := rhs) _ sig b => (Saved.definition ns rhs sig b).Typed P
  | .claim (ns := ns) (e := e) _ b => (Saved.claim ns e b).Typed P
  | .install (s := s) (d := d) (p := p) f => Covered P.install f s d p

def Row.Tree (P : Profile) {j} : Row j → Type 2
  | .definition (ns := ns) (rhs := rhs) _ sig b => ULift.{2} ((Saved.definition ns rhs sig b).Tree P)
  | .claim (ns := ns) (e := e) _ b => ULift.{2} ((Saved.claim ns e b).Tree P)
  | .install (s := s) (d := d) (p := p) f => Installation P.install f s d p

def AllTyped (P : Profile) (a : Script w js v) : Prop :=
  ∀ i, (row a i).Typed P

abbrev Trees (P : Profile) (a : Script w js v) :=
  ∀ i, (row a i).Tree P

end Silmaril.Logic.Lem.Reconstruction.Whole
