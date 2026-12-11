module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Grouping
public import Silmaril.Logic.Lem.Reconstruction.Shape.Determination
import Silmaril.Proofs.Logic.Lem.Reconstruction.Shape.Annotation
import Silmaril.Proofs.Logic.Lem.Reconstruction.Shape.Typing
import Silmaril.Proofs.Logic.Lem.Reconstruction.Shape.Determination
import Silmaril.Proofs.Logic.Lem.Reconstruction.Shape.Grouping

/-! # Source shape, type erasure, scope and instance search -/

public section
namespace Silmaril.Logic.Lem
open Core Elaboration

theorem Elaboration.Shape.TypeOf.valid {ns ps t a} (h : Elaboration.Shape.TypeOf ns ps t a) :
    TupleShape.Valid a := Reconstruction.Shape.Proofs.valid h

/-- A fixed source annotation determines grouping at a given carrier.
Alias templates may reorder, repeat or drop slots. -/
theorem Elaboration.Shape.TypeOf.unique {ns ps t a b} (h : Elaboration.Shape.TypeOf ns ps t a)
    (j : Elaboration.Shape.TypeOf ns ps t b) (eq : TupleShape.lower a = TupleShape.lower b) :
    a = b := Reconstruction.Shape.Proofs.annotation_unique h j eq

theorem Elaboration.Shape.parts_tuple {n} (ks : List (Ty n)) (wide : 2 ≤ ks.length) :
    Elaboration.Shape.parts (TupleShape.tuple ks) = some ks :=
  Reconstruction.Shape.Proofs.parts_tuple ks wide

namespace Reconstruction.Shape
open Expression (Forms Lookup Tree Located registered)
open Elaboration.Shape (Locals sourceScheme)
variable {F : Fragment} {get : Lookup F} {ns : Namespace} {ps ls : List String}
    {X Y : Forms ps} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode} {a : Ty ps.length}
    {δ : Locals Γ} {k j : TupleShape.Key a} {known : Key → Core.Scheme → Prop}
    {keys : Schemes} {R : Rule X}

/-- Forget keys without changing a source node or requiring a symbol table. -/
theorem Typed.erase (h : Typed known keys ns ps R ls Γ δ e k) :
    Expression.Typed known ns ps X ls Γ e a := Proofs.erase h

theorem Typed.intrinsic (h : Typed known keys ns ps R ls Γ δ e k)
    (symbols : ∀ name s, known name s → registered get name s) :
    ∃ t : Tree get ns ps X ls Γ e a, Tracks keys R t δ k := Proofs.intrinsic symbols h

theorem Tracks.typing {t : Tree get ns ps X ls Γ e a} (h : Tracks keys R t δ k) :
    Typed (registered get) keys ns ps R ls Γ δ e k := Proofs.typed t h

/-- Exact image of forgetting evidence while keeping locations and spelling. -/
theorem typed_iff_source (s : Surface.Expr) :
    Typed (registered get) keys ns ps R ls Γ δ s.val k ↔
      ∃ t : Located get ns ps X ls Γ a, t.source = s ∧ Tracks keys R t.tree δ k := by
  constructor
  · intro h; obtain ⟨t, ht⟩ := h.intrinsic fun _ _ p => p; exact ⟨⟨s, t⟩, rfl, ht⟩
  · rintro ⟨t, rfl, h⟩; exact h.typing

theorem mapForms_iff (t : Tree get ns ps X ls Γ e a) (f : X.Map Y) (r : Rule Y) :
    Tracks keys r (t.mapForms f) δ k ↔ Tracks keys (r.pull f) t δ k := Proofs.mapForms t f r

theorem left_iff (t : Tree get ns ps X ls Γ e a) (r : Rule Y) :
    Tracks keys (R.sum r) (t.mapForms Forms.left) δ k ↔ Tracks keys R t δ k :=
  mapForms_iff t Forms.left (R.sum r)

theorem right_iff (t : Tree get ns ps Y ls Γ e a) (r : Rule Y) :
    Tracks keys (R.sum r) (t.mapForms Forms.right) δ k ↔ Tracks keys r t δ k :=
  mapForms_iff t Forms.right (R.sum r)

/-- Uniqueness at a fixed resolution, including all nested local scopes.
Rigidity by itself implies neither typability nor successful search. -/
theorem Tracks.unique {t : Tree get ns ps X ls Γ e a} (h : Tracks keys R t δ k)
    (g : Tracks keys R t δ j) (u : Rigid t) : k = j := Proofs.rigid t u h g

theorem Typed.tuple_shape {es : List Surface.Expr}
    (h : Typed known keys ns ps ordinary ls Γ δ (.tuple es) k) :
    ∃ xs, xs.length = es.length ∧ 2 ≤ xs.length ∧ k.val = TupleShape.tuple xs :=
  Proofs.tuple_shape h

/-- Discharge the existing reader's grouping obligation on the original
expression. The additional check is lexical, independent of the result. -/
theorem Tracks.grouping {w : World} {t : Tree w.lookup ns ps (Expression.ordinary ps) ls Γ e a}
    (h : Tracks (sourceScheme w ns) ordinary t δ k) (v : VariableBinders t) :
    Elaboration.Shape.Of w ns ps ls Γ δ e k := Proofs.grouping t v h

end Reconstruction.Shape
end Silmaril.Logic.Lem
