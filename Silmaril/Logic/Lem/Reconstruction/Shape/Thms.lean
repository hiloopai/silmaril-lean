module

public import Silmaril.Logic.Lem.Reconstruction.Shape.Grouping
public import Silmaril.Logic.Lem.Reconstruction.Shape.Determination
public import Silmaril.Logic.Lem.Reconstruction.Expression.Weakening
import Silmaril.Proofs.Logic.Lem.Reconstruction.Shape.Renaming
import Silmaril.Proofs.Logic.Lem.Reconstruction.Shape.Collision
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

/-- A full or partial ascription determines the tuple boundaries
at a given Core type, for both parameters and expressions. -/
theorem Ascription.unique {t} (h : Ascription ns ps t k.val) (g : Ascription ns ps t j.val) :
    k = j := Proofs.ascription_unique h g

theorem Ascription.fits {t} (h : Ascription ns ps t k.val) :
    Annotation.Fits ns ps t a := Proofs.fits h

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

/-- A rigid receiver fixes the key of its argument, even when that
argument alone admits several refinements. -/
theorem Tracks.rigid_app_iff {f x : Surface.Expr} {b : Ty ps.length} {d : TupleShape.Key b}
    {fn : Tree get ns ps X ls Γ f.val (.arr b a)} (h : Tracks keys R fn δ (arrow d k))
    (fixed : Rigid fn) (arg : Tree get ns ps X ls Γ x.val b) :
    Tracks keys R (.app fn arg) δ j ↔ j = k ∧ Tracks keys R arg δ d :=
  Proofs.rigid_app_iff h fixed arg

/-- At the receiver's arrow, the callback checks at the exact
extended scope, including in profiles with class calls. -/
theorem Tracks.lambda_iff {p rest x rhs} {b : Ty ps.length} {d : TupleShape.Key b}
    (names : distinct (p :: rest)) (binder : DomainIn ns ps p x b)
    (body : Tree get ns ps X (x :: ls) (Γ.push b) (curry rest rhs).val a) :
    Tracks keys R (.lam names binder body) δ (arrow d k) ↔
      Binder ns ps p d.val ∧ Tracks keys R body (δ.push b (some d)) k :=
  Proofs.lambda_iff names binder body

theorem Typed.tuple_shape {es : List Surface.Expr}
    (h : Typed known keys ns ps ordinary ls Γ δ (.tuple es) k) :
    ∃ xs, xs.length = es.length ∧ 2 ≤ xs.length ∧ k.val = TupleShape.tuple xs :=
  Proofs.tuple_shape h

/-- Discharge the existing reader's grouping obligation on the original
expression. The additional check is lexical, independent of the result. -/
theorem Tracks.grouping {w : World} {t : Tree w.lookup ns ps (Expression.ordinary ps) ls Γ e a}
    (h : Tracks (sourceScheme w ns) ordinary t δ k) (v : VariableBinders t) :
    Elaboration.Shape.Of w ns ps ls Γ δ e k := Proofs.grouping t v h

/-- Transport through the existing capture-free move. Local lookups,
including the clear-carrier fallback, must agree at the moved indices. -/
theorem move_iff (t : Tree get ns ps X ls Γ e a) {S : String → Prop} (plain : t.UsesOnly S)
    (r : Expression.Move ls Γ) (p : t.Plan r) {δ' : Locals r.ctx}
    (slots : ∀ i, ((r.ren i).2 ▸ δ'.get (r.ren i).val) = δ.get i) :
    Tracks keys R (t.move r p) δ' k ↔ Tracks keys R t δ k :=
  Proofs.move t plain r p slots

theorem weaken_iff (t : Tree get ns ps X ls Γ e a) (x : String) (b : Ty ps.length)
    (unused : t.UsesOnly (· ≠ x)) (d : Option (TupleShape.Key b)) :
    Tracks keys R (t.weaken x b unused) (δ.push b d) k ↔ Tracks keys R t δ k :=
  move_iff t unused (Expression.Move.insert ls Γ x b) _ (fun _ => rfl)

/-- Moving one tuple boundary preserves the entire typed Core term.
This holds already for closed, rigid, ordinary expressions. -/
theorem collision (w : World) (ns : Namespace) :
    ∃ (a : Ty 0) (e f : Surface.ExprNode) (x : Tree w.lookup ns [] (Expression.ordinary []) [] Fin.elim0 e a)
      (y : Tree w.lookup ns [] (Expression.ordinary []) [] Fin.elim0 f a) (k j : TupleShape.Key a),
      x.emit Expression.noForms = y.emit Expression.noForms ∧ Rigid x ∧ Rigid y ∧
      Tracks (Elaboration.Shape.sourceScheme w ns) ordinary x (fun i => i.elim0) k ∧
      Tracks (Elaboration.Shape.sourceScheme w ns) ordinary y (fun i => i.elim0) j ∧ k ≠ j :=
  Proofs.collision w ns

/-- Even with the carrier, implementation and enclosing namespace,
a decoder cannot recover the source key from the typed Core term. -/
theorem no_decoder (w : World) (ns : Namespace) :
    ¬ ∃ decode : ∀ a, Term w.frag (Fin.elim0 : Ctx 0 0) a → Ty 0,
      ∀ {e a} (t : Tree w.lookup ns [] (Expression.ordinary []) [] Fin.elim0 e a) (k : TupleShape.Key a),
        Rigid t → Tracks (sourceScheme w ns) ordinary t (fun i => i.elim0) k →
        decode a (t.emit Expression.noForms) = k.val := by
  rintro ⟨decode, h⟩
  obtain ⟨_, _, _, x, y, _, _, eq, rx, ry, hx, hy, ne⟩ := collision w ns
  exact ne (Subtype.ext ((h x _ rx hx).symm.trans ((congrArg (decode _) eq).trans (h y _ ry hy))))

theorem Typed.ite_width {c u v} {xs ys : List Surface.Expr}
    (h : Typed known keys ns ps ordinary ls Γ δ (.ite c ⟨u, .tuple xs⟩ ⟨v, .tuple ys⟩) k) :
    xs.length = ys.length := Proofs.ite_width h

/-- The converse of typing erasure fails even on a closed conditional.
No different choice of specialization or carrier repairs the expression. -/
theorem typing_loses_shape (w : World) (ns : Namespace) :
    ∃ (e : Surface.ExprNode) (a : Ty 0),
      Expression.Typed (registered w.lookup) ns [] (Expression.ordinary []) [] Fin.elim0 e a ∧
      ∀ b (k : TupleShape.Key b), ¬ Typed (registered w.lookup)
        (sourceScheme w ns) ns [] ordinary [] Fin.elim0 (fun i => i.elim0) e k :=
  Proofs.typing_loses_shape w ns

end Reconstruction.Shape
end Silmaril.Logic.Lem
