module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Files
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Defs

/-! # Matching an entire typed source development against the issued code -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole
open Core Elaboration Expression

/-- Further evidence about the very trees chosen for an installation.
A clause can quantify over assignments and models or identify a particular
external obligation. Ordinary expression typing implies none of these laws. -/
abbrev Contract.Law (C : Contract) :=
  ∀ {w v : World} {f : Extension w v} {s d p}, Installation C f s d p → Prop

structure Alignment (P : Profile) where
  code : ∀ w ns ps, Handler (P.forms w ns ps) (Site.Code w.frag)
  ok : ∀ w ns ps, Condition (P.forms w ns ps) w.frag
  install : Contract.Law P.install

def Alignment.ordinary : Alignment Profile.ordinary :=
  ⟨fun _ _ _ => noForms, fun _ _ _ => fun _ _ => True, fun _ => False⟩

variable {P : Profile} {w v : World} {t : Surface.Target} {f : Surface.File} {fs : List Surface.File}
    {js : List Job} {reg : Registry}

def Saved.Matches (b : Saved w) (A : Alignment P) (x : b.Tree P) : Prop :=
  let code : Handler (P.forms w b.ns b.params) (Site.Code w.frag) := A.code w b.ns b.params
  (x.emit code).erase = b.linked ∧ x.Meets code (A.ok w b.ns b.params)

def Row.Matches (A : Alignment P) {j} (r : Row j) : r.Tree P → Prop :=
  match r with
  | .definition (ns := ns) (rhs := rhs) _ sig b => fun x => (Saved.definition ns rhs sig b).Matches A x.down
  | .claim (ns := ns) (e := e) _ b => fun x => (Saved.claim ns e b).Matches A x.down
  | .install _ => fun x => A.install x

def Trees.Match (A : Alignment P) (a : Script w js v) (x : Trees P a) : Prop :=
  ∀ i, (row a i).Matches A (x i)

def FileTree.Matches (A : Alignment P) {a : File w v} (x : FileTree P t reg f a) : Prop :=
  Trees.Match A a.script x.trees

def ChainTree.Matches (A : Alignment P) {reg w fs out v} (a : Chain reg w fs out v) :
    ChainTree P t a → Prop :=
  match a with
  | .nil .. => fun _ => True
  | .cons _ tail => fun x => x.1.Matches A ∧ ChainTree.Matches A tail x.2

def BatchTree.Matches (A : Alignment P) {b : Batch reg w} (x : BatchTree P t fs b) : Prop :=
  ChainTree.Matches A b.chain x.files

/-- A local reader need only find a tree for each particular position.
No compatibility across competing expression derivations is assumed. -/
def Ready (A : Alignment P) (a : Script w js v) : Prop :=
  ∀ i, ∃ x, (row a i).Matches A x

def ChainReady (A : Alignment P) {reg w fs out v} : Chain reg w fs out v → Prop
  | .nil .. => True
  | .cons a tail => Ready A a.script ∧ ChainReady A tail

end Silmaril.Logic.Lem.Reconstruction.Whole
