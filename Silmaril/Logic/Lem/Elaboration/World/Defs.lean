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

/-- The chosen interpretation is shared by all adapters in one development.
In particular, a datatype adapter can require a realization at these carriers. -/
structure Frame where
  frag : Fragment
  data : Hom Data.fragment frag
  lists : Hom Lists.fragment frag
  lookup : Key → Option (Entry frag)
  types : TypeModel
  runtime : @Model types frag

/-- One child judgment, including the locals in scope beneath any binders. -/
structure Premise (F : Fragment) (ps : List String) where
  locals : List String
  ctx : Ctx ps.length locals.length
  node : Surface.ExprNode
  type : Ty ps.length
  term : Term F ctx type

/-- Fix admissible source rules *before* running a checker. Rules are
predicates on actual syntax, scope, symbols and the designated model. -/
structure Rules where
  target : Surface.Target
  /-- Reserve overlapping forms (such as overloaded names) for recursive
  hook dispatch even when a surrounding tree could be inferred in one pass. -/
  reserved : Namespace → Surface.ExprNode → Bool := fun _ _ => false
  expression : (w : Frame) → Namespace → (ps ls : List String) →
    (Γ : Ctx ps.length ls.length) → Surface.ExprNode → (a : Ty ps.length) →
    Term w.frag Γ a → Prop := fun _ _ _ _ _ _ _ _ => False
  step : (w : Frame) → Namespace → (ps ls : List String) →
    (Γ : Ctx ps.length ls.length) → Surface.ExprNode → (a : Ty ps.length) →
    Term w.frag Γ a → List (Premise w.frag ps) → Prop := fun _ _ _ _ _ _ _ _ _ => False
  declaration : Frame → Scope → Surface.Decl → Publication → Frame → Prop :=
    fun _ _ _ _ _ => False

/-- Visibility is file-local. This table contains only canonical identities. -/
structure World where
  frag : Fragment
  data : Hom Data.fragment frag
  lists : Hom Lists.fragment frag
  lookup : Key → Option (Entry frag)
  model : [TypeModel] → Model frag
  types : TypeModel := TypeModel.unit
  runtime : @Model types frag := @model types
  rules : Option Rules := none

def World.frame (w : World) : Frame :=
  ⟨w.frag, w.data, w.lists, w.lookup, w.types, w.runtime⟩

/-- View the designated runtime on the common carriers of an earlier world. -/
def World.runtimeAt (w : World) {D : TypeModel} (h : w.types = D) : @Model D w.frag :=
  h ▸ w.runtime

def World.initial : World where
  frag := Data.fragment.sum Lists.fragment
  data := Hom.left
  lists := Hom.right
  lookup _ := none
  model := fun [_] => Data.model.sum Lists.model

def World.start (r : Rules) (D : TypeModel) : World :=
  {World.initial with types := D, runtime := @World.initial.model D, rules := some r}

def World.extend (w : World) (k : Key) (s : Scheme) (t : Body w.frag s) : World where
  frag := w.frag.sum (single s)
  data := w.data.comp Hom.left
  lists := w.lists.comp Hom.left
  lookup x := if x = k then some ⟨s, .inr .fresh⟩ else (w.lookup x).map (Entry.map Hom.left)
  model := fun [_] => (define t).extend w.model
  types := w.types
  runtime := @Definitions.extend w.types _ _ (define t) w.runtime
  rules := w.rules

/-- A batch of fresh primitives. Its implementation must equal the
reference on *all* symbols and type assignments. The adapter rule must
justify that reference against the source at the selected target. -/
structure Primitives (w : World) where
  frag : Fragment
  names : Key → Option (Entry frag)
  fresh : ∀ k c, names k = some c → w.lookup k = none
  unique : ∀ k l c, names k = some c → names l = some c → k = l
  reference : @Model w.types frag
  implementation : @Model w.types frag
  correct : implementation = reference
  /-- Interpretations at arbitrary carriers for the generic term fold.
  Evaluation of adapted sources uses the designated implementation. -/
  abstractModel : [TypeModel] → Model frag

def World.install (w : World) (p : Primitives w) : World where
  frag := w.frag.sum p.frag
  data := w.data.comp Hom.left
  lists := w.lists.comp Hom.left
  lookup k := match p.names k with
    | some c => some (c.map Hom.right)
    | none => (w.lookup k).map (Entry.map Hom.left)
  model := fun [_] => w.model.sum p.abstractModel
  types := w.types
  runtime := @Model.sum w.types _ _ w.runtime p.implementation
  rules := w.rules

/-- Evidence for the successive additions made while linking declarations and files. -/
inductive Extension : World → World → Type 1 where
  | id (w : World) : Extension w w
  | add (w : World) (k : Key) (s : Scheme) (t : Body w.frag s)
      (fresh : w.lookup k = none) : Extension w (w.extend k s t)
  | install (w : World) (p : Primitives w) (enabled : w.rules.isSome) :
      Extension w (w.install p)
  | comp {u v w} : Extension u v → Extension v w → Extension u w

def Extension.hom {u v : World} : Extension u v → Hom u.frag v.frag
  | .id _ => Hom.id _
  | .add .. | .install .. => Hom.left
  | .comp e f => e.hom.comp f.hom

theorem Extension.rules_eq {w v : World} (f : Extension w v) : v.rules = w.rules := by
  induction f with
  | id | add | install => rfl
  | comp _ _ h g => exact g.trans h

theorem Extension.types_eq {w v : World} (f : Extension w v) : v.types = w.types := by
  induction f with
  | id | add | install => rfl
  | comp _ _ h g => exact g.trans h

/-- A proposal for one declaration, checked against the policy from the
initial world. The linker checks the advertised symbols separately. -/
structure Installation (w : World) (s : Scope) (d : Surface.Decl) (p : Publication) where
  world : World
  extension : Extension w world
  justified : ∃ r, w.rules = some r ∧ r.declaration w.frame s d p world.frame

def Publication.provided (p : Publication) (s : Scope) (before after : World) : Bool :=
  p.values.all fun x =>
    (before.lookup (s.key x)).isNone && match after.lookup (s.key x) with
    | none => false
    | some sym => (s.pending.lookup x).all fun sig => decide (sig.scheme = sym.1)

abbrev ClosedBool (F : Fragment) := Term F (Fin.elim0 : Ctx 0 0) .bool

end Silmaril.Logic.Lem.Elaboration
