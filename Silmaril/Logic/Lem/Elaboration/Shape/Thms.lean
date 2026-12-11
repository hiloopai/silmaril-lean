module

public import Silmaril.Logic.Lem.Elaboration.Expression.Check
public import Silmaril.Logic.Lem.Elaboration.Layout.Defs
import Silmaril.Proofs.Logic.Lem.Elaboration.Shape.Source
import Silmaril.Proofs.Logic.Lem.Elaboration.Shape.Lookup
import Silmaril.Proofs.Logic.Lem.Elaboration.Shape.Lists
import Silmaril.Proofs.Logic.Lem.Elaboration.Shape.Expected

/-! # Exact lookup and shadowing of source type keys -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core (Ty Ctx)
variable {n d : Nat} {Γ : Ctx n d}

theorem Shape.recover_iff {a : Ty n} (x : TupleShape.Key a) :
    Shape.recover a = some x ↔ TupleShape.clear a := by
  by_cases h : TupleShape.clear a
  · simp [Shape.recover, h, x.eq_of_clear h]
  · simp [Shape.recover, h]

theorem Shape.Locals.push_zero (δ : Shape.Locals Γ) (a : Ty n) (x : Option (TupleShape.Key a)) :
    δ.push a x 0 = x := rfl

theorem Shape.Locals.push_succ (δ : Shape.Locals Γ) (a : Ty n) (x : Option (TupleShape.Key a)) (i : Fin d) :
    δ.push a x i.succ = δ i := rfl

theorem Shape.Binding.at?_iff (b : Shape.Binding) (s : Core.Scheme) (x : Shape.Scheme s) :
    b.at? s = some x ↔ b = ⟨s, x⟩ :=
  Shape.Proofs.at_iff b s x

/-- This equality includes the order of all type parameter indices and
the key itself. It cannot hold merely by equality after lowering. -/
theorem Namespace.schemeKey_iff (ns : Namespace) (k : Key) (s : Core.Scheme) (x : Shape.Scheme s) :
    ns.schemeKey k s = some x ↔ ns.schemeSlot k = some (some ⟨s, x⟩) :=
  Shape.Proofs.key_iff ns k s x

/-- A recorded inferred key cannot be reinterpreted at a different
scheme or overwritten by a client's signature. Resolution is separate. -/
theorem Shape.sourceScheme_inferred {w : World} {k : Key} {b : Binding}
    (h : w.inferred.lookup k = some b) (ns : Namespace) (s : Core.Scheme) (x : Scheme s) :
    sourceScheme w ns k s = some x ↔ b = ⟨s, x⟩ := by
  simp only [sourceScheme, h, Binding.at?_iff]

/-- Inclusion and qualification preserve the entire abbreviation,
including the key of a grouped symbolic body. -/
theorem Namespace.typeBindingAt_overlay {incoming path entry} (base : Namespace)
    (h : incoming.typeBindingAt path = some entry) : (base.overlay incoming).typeBindingAt path = some entry :=
  Shape.Proofs.overlay_type base h

theorem Namespace.typeBindingAt_qualified {ns m : Namespace} {path} (h : ns.ContainsModule path m)
    (x : String) (xs : Key) : ns.typeBindingAt (path ++ x :: xs) = m.typeBindingAt (x :: xs) := by
  induction h with
  | here => rfl
  | @child _ _ _ _ tail lookup _ ih =>
    cases tail <;> simpa [typeBindingAt, lookup] using ih

theorem Namespace.overlay_slot (before incoming : Namespace) (k : Key) (b : Option Shape.Binding)
    (h : incoming.symbols.schemeKeys.lookup k = some b) :
    (before.overlay incoming).schemeSlot k = some b := by
  simp [overlay, schemeSlot, List.lookup_append, h]

theorem Scope.specify_promisedKey (s : Scope) (x : String) (a : Option String) (sig : Signature)
    (t : Option Surface.Ty) (b : Option Shape.Binding) :
    (s.specify x a sig t b).promisedKey x = b :=
  Shape.Proofs.specified s x a sig t b

/-- Binding without additional evidence masks earlier entries and
preserves only a pending local promise. -/
theorem Scope.bind_slot (s : Scope) (x : String) :
    (s.bind x).exports.schemeSlot (s.key x) = some (s.promisedKey x) ∧
    (s.bind x).visible.schemeSlot (s.key x) = some (s.promisedKey x) := by
  simp [bind, bindKey, publish, Namespace.overlay, Namespace.schemeSlot, Namespace.symbols]

/-- An ordinary val job freezes a key justified by the original signature
in the scope accepted by the corresponding type rule. -/
theorem Action.promised_shape {t s out x ascii src b}
    (h : Action t s (.spec x ascii src) out []) (hk : out.promisedKey x.val = some b) :
    ∃ env sig, (env = s.visible ∨ env = .mk [] [] []) ∧ SpecifiesIn env src sig ∧
      ∃ key : Shape.Scheme sig.scheme, Shape.TypeOf env sig.params src.body.val key.val ∧ b = ⟨sig.scheme, key⟩ :=
  Shape.Proofs.promised h hk

/-- A key exported by an unsigned ordinary job comes from an ascription
of that whole RHS in the incoming namespace. -/
theorem Action.ascribed_shape {t s out d jobs name env rhs b}
    (step : Action t s d out jobs) (job : Job.definition name env none rhs ∈ jobs)
    (slot : out.exports.schemeSlot name = some (some b)) :
    env = s.visible ∧ Shape.Ascribed env rhs.val b :=
  Shape.Proofs.ascribed step job slot

variable {w : World} {ns : Namespace} {ps ls : List String} {ctx : Ctx ps.length ls.length}
  {δ : Shape.Locals ctx} {k : Ty ps.length}

/-- Independently of any successful search, the grouped annotation
lowers to a derivation of its ordinary type. -/
theorem Shape.TypeOf.lowers {t} (h : Shape.TypeOf ns ps t k) :
    TypeIn ns ps t (TupleShape.lower k) :=
  Shape.Proofs.lower h

namespace Shape

/-- For an ambiguous application with a visible binding, recover every
ordinary slot, the lengths and the original specialized template. -/
theorem TypeOf.binding_iff {p ts e} (table : tableType p ts) (found : ns.typeBindingAt (components p) = some e)
    (amb : ¬ TupleShape.clear k) :
    TypeOf ns ps (.app p ts) k ↔
      ∃ args, TypeArgs ns ps ts args ∧ ∃ (ok : Datatype.Source.Arg.Fits args e.params)
        (width : e.params.types.length = (slots ts).length) (ks : Fin e.params.types.length → Ty ps.length),
        ∃ f, e.HasKey f ∧ k = (f.val.erase (sizes e args ok)).subst ks ∧
        (∀ i, TypeOf ns ps ((slots ts).get (i.cast width)).val (ks i)) ∧
        (∀ i, TupleShape.lower (ks i) = actual e args ok i) :=
  Proofs.bound_key table found amb

end Shape

theorem Shape.TypeOf.tuple_iff {ts : List Surface.Ty} (amb : ¬ TupleShape.clear k) :
    Shape.TypeOf ns ps (.tuple ts) k ↔
      2 ≤ ts.length ∧ ∃ ks : Fin ts.length → Ty ps.length,
        k = TupleShape.tuple (List.ofFn ks) ∧ ∀ i, Shape.TypeOf ns ps (ts.get i).val (ks i) :=
  Shape.Proofs.annotation_tuple amb

/-- Even with holes, ambiguous tuples require one key per original component. -/
theorem Shape.Boundaries.tuple_iff {ts : List Surface.Ty} (amb : ¬ TupleShape.clear k) :
    Shape.Boundaries ns ps (.tuple ts) k ↔
      2 ≤ ts.length ∧ ∃ ks : Fin ts.length → Ty ps.length,
        k = TupleShape.tuple (List.ofFn ks) ∧ ∀ i, Shape.Boundaries ns ps (ts.get i).val (ks i) :=
  Shape.Proofs.annotation_tuple amb

theorem Shape.Grouping.tuple_iff {es : List Surface.Expr} (amb : ¬ TupleShape.clear k) :
    Shape.Grouping w ns ps ls ctx δ (.tuple es) k ↔
      2 ≤ es.length ∧ ∃ ks : Fin es.length → Ty ps.length,
        k = TupleShape.tuple (List.ofFn ks) ∧ ∀ i, Shape.Grouping w ns ps ls ctx δ (es.get i).val (ks i) :=
  Shape.Proofs.expression_tuple amb

/-- Even a qualified reference cannot borrow an imported key through
a local binder with the same spelling. -/
theorem Shape.Grouping.local_iff {p : Surface.Path} {i : Fin ls.length}
    (shadow : ls.finIdxOf? p.root.val = some i) (amb : ¬ TupleShape.clear k)
    (last : Datatype.Adapter.Projects.Terminal ns ls (.ident p)) :
    Shape.Grouping w ns ps ls ctx δ (.ident p) k ↔
      p.rest = [] ∧ ∃ x, δ i = some x ∧ k = x.val :=
  Shape.Proofs.local_key shadow amb last

theorem Shape.Grouping.global_iff {p : Surface.Path}
    (free : ls.finIdxOf? p.root.val = none) (amb : ¬ TupleShape.clear k)
    (last : Datatype.Adapter.Projects.Terminal ns ls (.ident p))
    (ordinary : ∀ id, ¬ Datatype.Adapter.IndexedName w ns p id) :
    Shape.Grouping w ns ps ls ctx δ (.ident p) k ↔
      ∃ key entry x σ, ns.Resolves (components p) key ∧ w.lookup key = some entry ∧
        Shape.sourceScheme w ns key entry.1 = some x ∧ (∀ i, TupleShape.Valid (σ i)) ∧ k = x.val.subst σ :=
  Shape.Proofs.global_key free amb last ordinary

/-- The same substitution explains the source grouping and the entire Core instance. -/
theorem Shape.Of.global_instance {p : Surface.Path} {a} {x : TupleShape.Key a}
    (free : ls.finIdxOf? p.root.val = none) (amb : ¬ TupleShape.clear a)
    (last : Datatype.Adapter.Projects.Terminal ns ls (.ident p))
    (ordinary : ∀ id, ¬ Datatype.Adapter.IndexedName w ns p id)
    (h : Shape.Of w ns ps ls ctx δ (.ident p) x) :
    ∃ key entry f τ, ns.Resolves (components p) key ∧ w.lookup key = some entry ∧
      Shape.sourceScheme w ns key entry.1 = some f ∧ (∀ i, TupleShape.Valid (τ i)) ∧
      x.val = f.val.subst τ ∧ a = entry.1.body.subst (fun i => TupleShape.lower (τ i)) :=
  Shape.Proofs.global_instance free amb last ordinary h

/-- On constructs which must justify their own key, successful checking
implies evidence for the exact requested grouping, for any expression hook.
Vectors, indices, slices, calls and ascriptions satisfy the second premise. -/
theorem synthGroup_expected {hook : GroupExpressionHook w} {fuel hint} {e : Surface.Expr}
    {u : Synth w ns ps ls ctx e.val}
    (ok : synthGroup w hook ns ps fuel ls ctx δ e hint (some k) = .ok u)
    (checked : ∀ b, passesGrouping b e.val k = false) :
    TupleShape.Valid k ∧ TupleShape.lower k = u.1 ∧ Shape.Grouping w ns ps ls ctx δ e.val k :=
  Shape.Proofs.expected ok checked

/-- With no expected key, successful checking of two or more
ambiguous elements supplies a common source key for *every* element.
This holds for any composed hook and any proposed carrier. -/
theorem synthGroup_list_agreement {hook : GroupExpressionHook w} {fuel hint span x y xs}
    {a : Ty ps.length} {c : Checked w ns ps ls ctx (.list (x :: y :: xs)) (.list a)}
    (ok : synthGroup w hook ns ps fuel ls ctx δ ⟨span, .list (x :: y :: xs)⟩ hint none = .ok ⟨.list a, c⟩)
    (amb : ¬ TupleShape.clear a) :
    ∃ item : TupleShape.Key a, Shape.Grouping w ns ps ls ctx δ x.val item.val ∧
      ∀ i, Shape.Grouping w ns ps ls ctx δ ((y :: xs).get i).val item.val :=
  Shape.Proofs.listAgreement ok amb

/-- Cons has the grouping of its scoped operator application, also
when a hook supplies the term or the operator is rebound. The witness
has the inferred carrier and agrees with any requested key. -/
theorem synthGroup_cons_agreement {hook : GroupExpressionHook w} {fuel hint span h t group}
    {u : Synth w ns ps ls ctx (.cons h t)}
    (ok : synthGroup w hook ns ps fuel ls ctx δ ⟨span, .cons h t⟩ hint group = .ok u) :
    ∃ key : TupleShape.Key u.1, (∀ g ∈ group, key.val = g) ∧
      Shape.Grouping w ns ps ls ctx δ (operatorApp h ⟨h.span, "::"⟩ t) key.val :=
  Shape.Proofs.consAgreement ok

theorem Shape.Locals.forward_self : δ.forward (ls := ls) ls ctx = δ :=
  Shape.Proofs.forward_self

/-- A callback that pushes one new binder contributes no key for it,
even when both the spelling and the carrier match a prior binder. -/
theorem Shape.Locals.forward_push (x : String) (a : Ty ps.length) :
    δ.forward (ls := ls) (x :: ls) (ctx.push a) = δ.push a none :=
  Shape.Proofs.forward_push x a

/-- An ordinary answer, including a diagnostic, keeps priority over a
later component's keyed answer. -/
theorem Hooks.runExpression_orElse {r D} (a b : Hooks r D) (hr : w.rules = r) (hd : w.types = D)
    (go : Recur w ns ps) (e : Surface.Expr) (hint : Option (Ty ps.length)) :
    (a.orElse b).runExpression w hr hd ns ps go ls ctx δ e hint =
      (a.runExpression w hr hd ns ps go ls ctx δ e hint <|> b.runExpression w hr hd ns ps go ls ctx δ e hint) :=
  Shape.Proofs.priority _ _ _ _

/-- An annotation cannot establish an ambiguous key by itself. -/
theorem Shape.Grouping.typed_iff {e t} (amb : ¬ TupleShape.clear k) :
    Shape.Grouping w ns ps ls ctx δ (.typed e t) k ↔
      Shape.AscribedType ns ps t k ∧ Shape.Grouping w ns ps ls ctx δ e.val k :=
  Shape.Proofs.typed amb

theorem Shape.Grouping.list_iff {e es} (amb : ¬ TupleShape.clear k) :
    Shape.Grouping w ns ps ls ctx δ (.list (e :: es)) (.list k) ↔
      Shape.Grouping w ns ps ls ctx δ e.val k ∧ ∀ i, Shape.Grouping w ns ps ls ctx δ (es.get i).val k :=
  Shape.Proofs.list amb

theorem Hooks.runGroup_orElse {r D} (a b : Hooks r D) (hr : w.rules = r) (hd : w.types = D)
    (go : RecurKeys w ns ps) (e : Surface.Expr) (hint group : Option (Ty ps.length)) :
    (a.orElse b).runGroup w hr hd ns ps go ls ctx δ e hint group =
      (a.runGroup w hr hd ns ps go ls ctx δ e hint group <|> b.runGroup w hr hd ns ps go ls ctx δ e hint group) :=
  Shape.Proofs.groupPriority _ _ _ _ _ _

theorem Hooks.runInstallKeys_orElse {r D} (a b : Hooks r D) (hr : w.rules = r) (hd : w.types = D)
    (s : Scope) (d : Surface.Decl) (p : Publication) (go : (ps : List String) → RecurKeys w s.visible ps) :
    (a.orElse b).runInstallKeys w hr hd s d p go =
      (a.runInstallKeys w hr hd s d p go <|> b.runInstallKeys w hr hd s d p go) :=
  Shape.Proofs.installPriority _ _ _ _ _ _ _

end Silmaril.Logic.Lem.Elaboration
