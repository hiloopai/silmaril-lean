module

public import Silmaril.Logic.Lem.Elaboration.Scope.Defs
public import Silmaril.Logic.Lem.Core.Library.Defs

/-! # Typed linking by conservative, nonrecursive definition extensions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

abbrev Entry (F : Fragment) := Σ s : Scheme, F.Const s

def Entry.map {F G : Fragment} (f : Hom F G) (c : Entry F) : Entry G :=
  ⟨c.1, f _ c.2⟩

inductive Single (s : Scheme) : Scheme → Type where
  | fresh : Single s s

def single (s : Scheme) : Fragment := ⟨Single s⟩

abbrev Body (F : Fragment) (s : Scheme) := Term F (Fin.elim0 : Ctx s.arity 0) s.body

def define {F : Fragment} {s : Scheme} (t : Body F s) : Definitions F (single s)
  | _, .fresh => t

/-- Visibility is file-local. This table contains only canonical identities. -/
structure World where
  frag : Fragment
  data : Hom Data.fragment frag
  lists : Hom Lists.fragment frag
  lookup : Key → Option (Entry frag)
  model : [TypeModel] → Model frag

def World.initial : World :=
  ⟨Data.fragment.sum Lists.fragment, Hom.left, Hom.right, fun _ => none,
    fun [_] => Data.model.sum Lists.model⟩

def World.extend (w : World) (k : Key) (s : Scheme) (t : Body w.frag s) : World where
  frag := w.frag.sum (single s)
  data := w.data.comp Hom.left
  lists := w.lists.comp Hom.left
  lookup x := if x = k then some ⟨s, .inr .fresh⟩ else (w.lookup x).map (Entry.map Hom.left)
  model := fun [_] => (define t).extend w.model

/-- Evidence for the successive additions made while linking declarations and files. -/
inductive Extension : World → World → Type 1 where
  | id (w : World) : Extension w w
  | add (w : World) (k : Key) (s : Scheme) (t : Body w.frag s)
      (fresh : w.lookup k = none) : Extension w (w.extend k s t)
  | comp {u v w} : Extension u v → Extension v w → Extension u w

def Extension.hom {u v : World} : Extension u v → Hom u.frag v.frag
  | .id _ => Hom.id _
  | .add .. => Hom.left
  | .comp e f => e.hom.comp f.hom

abbrev ClosedBool (F : Fragment) := Term F (Fin.elim0 : Ctx 0 0) .bool

end Silmaril.Logic.Lem.Elaboration
