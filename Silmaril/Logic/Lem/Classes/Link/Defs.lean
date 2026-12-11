module

public import Silmaril.Logic.Lem.Classes.Source.Defs
public import Silmaril.Logic.Lem.Elaboration.Resolve.Check

/-! # Resolving Lem source for dictionary insertion

The resolver needs canonical keys, schemes and intrinsic syntax symbols.
Execution uses the original world after dictionary insertion.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Link
open Elaboration (Key Namespace World)
open Core

/-- The caller supplies the visible canonical globals, including any
qualified definitions and class methods, at their inference schemes. -/
abbrev Globals (F : Fragment) := Key → Option (Elaboration.Entry (source F))

/-- Reattach the source scheme only at a global of the exact lowered
type. The linker retains the certificate of canonical lookup. -/
def qualified? (w : World) (key : Key) (q : Qualified) :
    Option {c : w.frag.Const q.lower // w.lookup key = some ⟨q.lower, c⟩} :=
  match w.lookup key with
  | none => none
  | some ⟨s, c⟩ =>
    if hs : s = q.lower then some ⟨hs ▸ c, by cases hs; rfl⟩ else none

def tagged {F : Fragment} : Elaboration.Entry (source F) → Bool
  | ⟨_, .plain _⟩ => false
  | _ => true

def recognizes {F : Fragment} (names : Globals F) (ns : Namespace) : Surface.ExprNode → Bool
  | .ident p => ((ns.resolve p.root.span (Elaboration.components p)).toOption.bind
      (fun k => names k.val)).any tagged
  | _ => false

def syntaxRules (w : World) (names : Globals w.frag) : Elaboration.Rules where
  target := (w.rules.map (·.target)).getD .ocaml
  reserved ns node := w.rules.any (fun r => r.reserved ns node) && !recognizes names ns node

def plainModel {F : Fragment} {D : TypeModel} (m : Model F) : Model (source F)
  | _, .plain c, δ => m _ c δ
  | s, _, δ => (s.body.denote δ).point

/-- A syntax-only view for the existing expression resolver. World requires
a model even for syntax operations. Its pointed carriers supply one without
assuming any meaning for a method at an unsatisfied constraint. No program
is evaluated in this view. -/
def view (w : World) (names : Globals w.frag) : World where
  frag := source w.frag
  data := fun _ c => .plain (w.data _ c)
  lists := fun _ c => .plain (w.lists _ c)
  lookup := names
  -- References still resolve lexically and must match the full scheme.
  inferred := w.inferred
  model := fun [_] => plainModel w.model
  types := w.types
  runtime := plainModel w.runtime
  rules := w.rules.map fun _ => syntaxRules w names
  dataLaw h := w.dataLaw (by simpa using h)
  listsLaw h := w.listsLaw (by simpa using h)
  basis r h := by
    letI := w.types
    have hr : syntaxRules w names = r := (Option.map_eq_some_iff.mp h).choose_spec.2
    exact hr ▸ ⟨fun _ c => Empty.elim c, by funext _ c; exact Empty.elim c⟩

/-- Resolve the annotation-free fragment. Annotations and expressions
reserved by another linker adapter are declined by the shared resolver. -/
def resolve (w : World) (names : Globals w.frag) (ns : Namespace) (fuel : Nat)
    (e : Surface.Expr) : Option (Inference.Expr (source w.frag) 0) :=
  (Elaboration.resolveExpr (view w names) ns fuel [] e).map Subtype.val

end Silmaril.Logic.Lem.Classes.Link
