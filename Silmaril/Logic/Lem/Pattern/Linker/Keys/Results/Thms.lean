module

public import Silmaril.Logic.Lem.Pattern.Linker.Defs
public import Silmaril.Logic.Lem.Elaboration.Shape.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Linker.Keys.Results

/-! # Grouping of original pattern results -/

public section
namespace Silmaril.Logic.Lem.Pattern.Linker.Keys
open Core Elaboration
variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}
  {δ : Shape.Locals Γ} {rows : Expression.Rows} {src : Surface.Expr} {k : Ty ps.length}

section
variable {a b : Ty ps.length}

/-- A demand for a name bound by this row must come from a projection
through that row. A missing hint cannot reveal an older spelling. -/
theorem demand_origin {p g names outer y} {hints : Option (Hints w ns ps p g)}
    (bound : y ∈ names) (h : Shape.Demand.shadow names outer hints y = some k) :
    Projects w ns ps p g y k := by
  rw [Shape.Demand.shadow, ite_eq_left bound, Option.map_eq_some_iff] at h
  obtain ⟨u, _, rfl⟩ := h
  exact u.property

/-- Selection requires a nonempty set of lexical uses agreeing on
exactly one valid grouping at the given carrier. -/
theorem demand_iff (fuel : Nat) (key : TupleShape.Key a) :
    Shape.Demand.domain w ns ps ls δ fuel a rows = some key ↔
      key.val ∈ Shape.Demand.requirements w ns ps ls δ fuel rows ∧
      ∀ u ∈ Shape.Demand.requirements w ns ps ls δ fuel rows, u = key.val :=
  Proofs.agree_iff _ key

/-- At an ambiguous carrier, both routes through the ordinary argument
checker require the grouped arrow to use the key of the nearest local.
This also applies when the result of the call is uniquely grouped. -/
theorem local_argument {hook : GroupExpressionHook w} {fuel f s p} {i : Fin ls.length}
    {fn : Checked w ns ps ls Γ f.val (.arr a b)} {previous arg}
    (amb : ¬ TupleShape.clear a) (bare : p.rest = []) (shadow : ls.finIdxOf? p.root.val = some i)
    (ok : checkArgument fuel (synthGroup w hook ns ps fuel) δ f ⟨s, .ident p⟩ fn previous = .ok arg) :
    ∃ k r, δ i = some k ∧ ¬ TupleShape.clear k.val ∧ TupleShape.lower k.val = a ∧
      Shape.Grouping w ns ps ls Γ δ f.val (.arr k.val r) :=
  Proofs.local_argument amb bare shadow ok

/-- For two bare locals such as a projected function and an outer
parameter, the actual keys in both lexical slots must agree on the
domain. The carrier alone cannot discharge this check. -/
theorem local_call {hook : GroupExpressionHook w} {fuel s t f x} {i j : Fin ls.length}
    {fn : Checked w ns ps ls Γ (.ident ⟨f, []⟩) (.arr a b)} {previous arg}
    (amb : ¬ TupleShape.clear a) (callee : ls.finIdxOf? f.val = some i) (user : ls.finIdxOf? x.val = some j)
    (ok : checkArgument fuel (synthGroup w hook ns ps fuel) δ
      ⟨s, .ident ⟨f, []⟩⟩ ⟨t, .ident ⟨x, []⟩⟩ fn previous = .ok arg) :
    ∃ key dom r, δ i = some key ∧ δ j = some dom ∧ key.val = .arr dom.val r ∧ TupleShape.lower dom.val = a :=
  Proofs.local_call amb callee user ok

end

/-- After any number of later files, every unshadowed spelling that
resolves to this identity has exactly the grouped instances of the
original export. Plain Core equality cannot move a tuple boundary. -/
theorem imported_iff {v : World} (f : Extension w v) {name : Key} {p : Surface.Path}
    {s : Scheme} {c : w.frag.Const s} {g : Shape.Scheme s}
    (found : w.lookup name = some ⟨s, c⟩) (stored : w.inferred.lookup name = some ⟨s, g⟩)
    (free : ls.finIdxOf? p.root.val = none) (path : ns.Resolves (components p) name)
    (amb : ¬TupleShape.clear k) :
    Shape.Grouping v ns ps ls Γ δ (.ident p) k ↔
      ∃ τ : Fin s.arity → Ty ps.length, (∀ i, TupleShape.Valid (τ i)) ∧ k = g.val.subst τ :=
  Proofs.imported_iff f found stored free path amb

/-- A grouped record uses one record type for its update base and
every supplied selector and value, irrespective of source order. -/
theorem record_iff {base fs} (amb : ¬ TupleShape.clear k) :
    Shape.Grouping w ns ps ls Γ δ (.record base fs) k ↔
      ∃ ks, Shape.Supplied w ns ps ls Γ δ base fs k ks :=
  Proofs.record_iff amb

/-- All rows produce one source type. Each sees only its own projections
and the outer locals. This applies even to a shadowed or unreachable arm. -/
theorem match_iff (amb : ¬ TupleShape.clear k) :
    Shape.Grouping w ns ps ls Γ δ (.cases (some src) rows) k ↔ ∃ a ss,
      Shape.Grouping w ns ps ls Γ δ src.val a ∧ Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ a rows ss ∧
      Shape.ArmResults w ns ps rows ss k :=
  Proofs.match_iff amb

/-- A pattern function shares both the domain and the result across its clauses. -/
theorem function_iff {a b : Ty ps.length} (amb : ¬ TupleShape.clear (.arr a b)) :
    Shape.Grouping w ns ps ls Γ δ (.cases none rows) (.arr a b) ↔ ∃ ss,
      Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ a rows ss ∧ Shape.ArmResults w ns ps rows ss b :=
  Proofs.function_iff amb

/-- The initializer precedes the pattern. Only the continuation sees its bindings. -/
theorem let_iff {x e} (amb : ¬ TupleShape.clear k) :
    Shape.Grouping w ns ps ls Γ δ (.letIn x e) k ↔
      Shape.Grouping w ns ps ls Γ δ (.cases (some (Shape.localRow ns x).2) [((Shape.localRow ns x).1, e)]) k :=
  Proofs.let_iff amb

/-- A lambda introduces one original parameter at a time. -/
theorem parameter_iff {p qs e} (amb : ¬ TupleShape.clear k) :
    Shape.Grouping w ns ps ls Γ δ (.lambda (p :: qs) e) k ↔
      Shape.Grouping w ns ps ls Γ δ (.cases none [(p, curry qs e)]) k :=
  Proofs.parameter_iff amb

/-- A binder-free row returning an enclosing local forces that local's
original key, regardless of source order or reachability. -/
theorem local_result {item ss} (hs : Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ item rows ss)
    (hr : Shape.ArmResults w ns ps rows ss k) (amb : ¬ TupleShape.clear k)
    (i : Fin rows.length) {path : Surface.Path} {j : Fin ls.length} {x : TupleShape.Key (Γ j)}
    (blank : Shape.armNames w ns ls (rows.get i).1 = []) (body : (rows.get i).2.val = .ident path)
    (idx : ls.finIdxOf? path.root.val = some j) (known : δ j = some x)
    (last : Datatype.Adapter.Projects.Terminal ns ls (.ident path)) : k = x.val :=
  Proofs.local_result hs hr amb i blank body idx known last

/-- In any row, a result shadowing a local, imported value or module
comes from that row's pattern. A qualified spelling cannot borrow an
older key. This holds regardless of the other binders in the row. -/
theorem shadow_result {item ss} (hs : Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ item rows ss)
    (hr : Shape.ArmResults w ns ps rows ss k) (amb : ¬ TupleShape.clear k)
    (i : Fin rows.length) {path : Surface.Path} (body : (rows.get i).2.val = .ident path)
    (mem : path.root.val ∈ Shape.armNames w ns ls (rows.get i).1)
    (old : ¬ Shape.Fresh ns ls path.root.val)
    (last : Datatype.Adapter.Projects.Terminal ns (ss i).names (.ident path)) :
    path.rest = [] ∧ Projects w ns ps (rows.get i).1 (some item) path.root.val k :=
  Proofs.shadow_result hs hr amb i body mem old last

/-- Delegated local lets require independent grouping at ambiguous
carriers. So do delegated lambdas with an ambiguous final result. -/
theorem signed_hook {hook : GroupExpressionHook w} {fuel e hint}
    {u : Synth w ns ps ls Γ e.val}
    (ok : synthGroup w hook ns ps (fuel+1) ls Γ δ e hint (some k) = .ok u)
    (used : (hook ns ps (synthGroup w hook ns ps fuel) ls Γ δ e hint (some k)).isSome)
    (required : passesGrouping false e.val k = false) (amb : ¬ TupleShape.clear u.1) :
    ∃ key : TupleShape.Key u.1, key.val = k ∧ Shape.Of w ns ps ls Γ δ e.val key :=
  Proofs.signed_hook ok used required amb

/-- No expression hook can bypass the signed grouping check for a
match or a function, even at a uniquely grouped carrier. -/
theorem signed_cases {hook : GroupExpressionHook w} {fuel span input hint}
    {u : Synth w ns ps ls Γ (.cases input rows)}
    (ok : synthGroup w hook ns ps fuel ls Γ δ ⟨span, .cases input rows⟩ hint (some k) = .ok u) :
    TupleShape.Valid k ∧ TupleShape.lower k = u.1 ∧ Shape.Grouping w ns ps ls Γ δ (.cases input rows) k :=
  synthGroup_expected ok (fun _ => rfl)

/-- Successful Pattern checking without a signature still yields a
common source key for a match, pattern function or local let with
an ambiguous result. -/
theorem unsigned_hook {P : Profile} {t : Surface.Target} {D : TypeModel} {r : Rules}
    (i : Component (rulesWith P t D) r D) (hr : w.rules = some r) (hd : w.types = D)
    (ev : P.Evidence w.frame) (go : RecurKeys w ns ps) (e : Surface.Expr) (hint : Option (Ty ps.length))
    {u : Synth w ns ps ls Γ e.val}
    (ok : expressionHookKeys i hr hd ev ns ps go ls Γ δ e hint none = some (.ok u)) :
    HasGrouping δ u :=
  Proofs.unsigned_hook i hr hd ev go e hint ok

/-- An ambiguous match yields an original scrutinee key and one result key across all rows. -/
theorem HasGrouping.match_rows {u : Synth w ns ps ls Γ (.cases (some src) rows)}
    (h : HasGrouping δ u) (amb : ¬ TupleShape.clear u.1) :
    ∃ k : TupleShape.Key u.1, ∃ a ss, Shape.Grouping w ns ps ls Γ δ src.val a ∧
      Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ a rows ss ∧ Shape.ArmResults w ns ps rows ss k.val :=
  Proofs.match_rows h amb

/-- The two keys also lower to the checked domain and codomain of the function. -/
theorem HasGrouping.function_rows {u : Synth w ns ps ls Γ (.cases none rows)} {a b}
    (h : HasGrouping δ u) (arrow : u.1 = .arr a b) (amb : ¬ TupleShape.clear b) :
    ∃ (x : TupleShape.Key a) (y : TupleShape.Key b), ∃ ss,
      Shape.ArmScopes w ns ps ⟨ls, Γ, δ⟩ x.val rows ss ∧ Shape.ArmResults w ns ps rows ss y.val :=
  Proofs.function_rows h arrow amb

/-- Lexical resolution at a canonical field in its containing module
determines one declared scheme. -/
theorem selector_unique {p f g} (hf : ns.HasSelector p f) (hg : ns.HasSelector p g) :
    f = g :=
  Proofs.selector_unique hf hg

/-- A selector for the declared record has exactly one field type at
every valid instance, even when the field ignores some parameters. -/
theorem Selects.instantiated_iff {n} {r : Surface.Path} {c : TypeCtor} {sizes : Fin c.numArity → Nat}
    {body item : Ty c.arity} {f : TupleShape.Key body} {τ : Fin c.arity → Ty n} {b : Ty n}
    (known : ns.HasSelector r ⟨⟨c.arity, body⟩, f⟩)
    (decl : f.val = .arr (.named c sizes Ty.param) item) :
    Selects ns r (.named c sizes τ) b ↔ (∀ i, TupleShape.Valid (τ i)) ∧ b = item.subst τ :=
  Proofs.instance_at (known.at _) decl

/-- At a fixed parent, ordinary and indexed lookup determine one scheme. -/
theorem selectorAt_unique {n p f g} {a : Ty n}
    (hf : ns.HasSelectorAt p a f) (hg : ns.HasSelectorAt p a g) : f = g :=
  Proofs.selectorAt_unique hf hg

/-- Every size assignment and valid grouped parameter substitution
determines exactly the declared field. Phantom sizes need no inference. -/
theorem Selects.indexed_iff {n} {r : Surface.Path} {k : Key} {m : Namespace} {x : Shape.IndexedMember}
    (label : ns.fieldAt (components r) = some k) (scope : ns.ContainsModule (components r).dropLast m)
    (fresh : m.symbols.fieldKeys.lookup k = none) (found : m.symbols.indexedFields.lookup k = some x)
    {item : Numeric.Ty x.parent.arity x.parent.numArity}
    (decl : x.key.val = .arr (.named x.parent NumExpr.var Numeric.Ty.param) item)
    (ν : Numeric.Assignment x.parent.numArity) (τ : Fin x.parent.arity → Ty n) (b : Ty n) :
    Selects ns r (.named x.parent ν τ) b ↔
      (∀ i, TupleShape.Valid (τ i)) ∧ b = (item.erase ν).subst τ :=
  Proofs.indexed_iff label scope fresh found decl ν τ b

/-- Lexical constructor, installed scheme and nominal sizes determine
one binding in either the ordinary or indexed table. -/
theorem ConstructorScheme.unique {n p f g} {a : Ty n}
    (hf : ConstructorScheme w ns p a f) (hg : ConstructorScheme w ns p a g) : f = g :=
  Proofs.constructor_unique hf hg

/-- At an installed constructor with its original symbolic payloads,
there is exactly one ordered list of domains, including their arity. -/
theorem Domains.indexed_iff {n} {r : Surface.Path} {x : Shape.IndexedMember}
    {items : List (Numeric.Ty x.parent.arity x.parent.numArity)}
    (decl : x.key.val = items.foldr Numeric.Ty.arr (.named x.parent NumExpr.var Numeric.Ty.param))
    (ν : Numeric.Assignment x.parent.numArity) (τ : Fin x.parent.arity → Ty n)
    (known : ConstructorScheme w ns r (.named x.parent ν τ) (x.specialize ν)) (ds : List (Ty n)) :
    Domains w ns r (.named x.parent ν τ) ds ↔
      (∀ i, TupleShape.Valid (τ i)) ∧ ds = items.map (fun a => (a.erase ν).subst τ) :=
  Proofs.domains_indexed_iff decl ν τ known ds

end Silmaril.Logic.Lem.Pattern.Linker.Keys
