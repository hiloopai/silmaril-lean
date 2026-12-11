module

public import Silmaril.Logic.Lem.Datatype.Source.Types.Check
public import Silmaril.Logic.Lem.Elaboration.Signature.Partial
public import Silmaril.Logic.Lem.Numeric.Adapter.Position

/-! # Source keys for the binders of an original Lem pattern -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ty Ctx)

/-- A missing scheme key can be recovered only when the entire
unspecialized scheme has unique grouping. -/
def originalScheme (ns : Namespace) (k : Key) (s : Core.Scheme) : Option (Scheme s) :=
  ns.schemeKey k s <|> recover s.body

/-- Layout freezes signed keys. Inferred values acquire their keys at
installation. The latter are authoritative at the exact checked scheme. -/
def sourceScheme (w : World) (ns : Namespace) (k : Key) (s : Core.Scheme) : Option (Scheme s) :=
  match w.inferred.lookup k with
  | some b => b.at? s
  | none => originalScheme ns k s

/-- The immediate components of a source tuple key. -/
def parts {n} : Ty n → Option (List (Ty n))
  | .prod a b => some [a, b]
  | .named c _ ts => if TupleShape.tagged c then some (List.ofFn ts) else none
  | _ => none

/-- A legacy recursive hook may add locals. Preserve a key only for
an unchanged trailing environment and recheck each requested carrier.
New locals never inherit the key of a shadowed spelling. -/
def Locals.forward {n} {ls : List String} {Γ : Ctx n ls.length} (δ : Locals Γ)
    (names : List String) (ctx : Ctx n names.length) : Locals ctx := fun i => do
  let extra := names.length - ls.length
  guard (extra ≤ i.val && names.drop extra == ls)
  if ok : i.val - extra < ls.length then
    let j : Fin ls.length := ⟨i.val - extra, ok⟩
    let k ← δ j
    if h : Γ j = ctx i then return ⟨k.val, k.property.1, k.property.2.trans h⟩ else none
  else none

open Surface in
/-- Include every potential binder, even a bare nullary constructor. -/
def patternNames (src : Surface.Pattern) : List String :=
  match src with
  | ⟨_, .wild⟩ | ⟨_, .lit _⟩ => []
  | ⟨_, .add x _⟩ => [x.val]
  | ⟨_, .app p []⟩ => [p.root.val]
  | ⟨_, .alias p x⟩ => x.val :: patternNames p
  | ⟨_, .typed p _⟩ | ⟨_, .paren p⟩ => patternNames p
  | ⟨_, .cons p q⟩ => patternNames p ++ patternNames q
  | ⟨_, .app _ ps⟩ | ⟨_, .tuple ps⟩ | ⟨_, .list ps⟩
  | ⟨_, .vector ps⟩ | ⟨_, .vectorConcat ps⟩ => ps.flatMap patternNames
  | ⟨_, .record fs⟩ => fs.flatMap fun f => patternNames f.2
termination_by sizeOf src
decreasing_by
  all_goals first
    | decreasing_tactic
    | have := List.sizeOf_lt_of_mem ‹f ∈ fs›; cases f; simp_all; omega

end Silmaril.Logic.Lem.Elaboration.Shape

namespace Silmaril.Logic.Lem.Pattern.Linker.Keys

open Core (Ty Ctx)
open Elaboration

variable {n : Nat}

/-- Consume exactly one arrow per written parameter or constructor
argument. A product-valued domain keeps its own grouping. -/
def arrows {n : Nat} : Nat → Ty n → Option (List (Ty n) × Ty n)
  | 0, b => some ([], b)
  | k+1, .arr a b => (arrows k b).map fun (xs, r) => (a :: xs, r)
  | _, _ => none

/-- An indexed constructor must be the installed family with the
advertised symbolic type. Sizes come only from its nominal result. -/
inductive ConstructorScheme (w : World) (ns : Namespace) (p : Surface.Path) (out : Ty n) :
    Shape.Binding → Prop where
  | ordinary {k entry f} : ns.constructorAt (components p) = some k → w.lookup k = some entry →
      Shape.originalScheme ns k entry.1 = some f → ConstructorScheme w ns p out ⟨entry.1, f⟩
  | indexed {k m b g f} : ns.constructorAt (components p) = some k → w.lookup k = none →
      ns.ContainsModule (components p).dropLast m → m.symbols.indexedConstructors.lookup k = some b →
      w.familyAt k = some g → g.profile = ⟨b.parent.arity, b.parent.numArity, ⟨[], b.body⟩⟩ →
      b.At out f → ConstructorScheme w ns p out f

def constructorScheme (w : World) (ns : Namespace) (p : Surface.Path) (out : Ty n) :
    Option {b // ConstructorScheme w ns p out b} :=
  match hk : ns.constructorAt (components p) with
  | none => none
  | some k =>
    match he : w.lookup k with
    | some entry =>
      match hf : Shape.originalScheme ns k entry.1 with
      | none => none
      | some f => some ⟨⟨entry.1, f⟩, .ordinary hk he hf⟩
    | none => do
      let ⟨m, hm⟩ ← ns.moduleAt (components p).dropLast
      match hb : m.symbols.indexedConstructors.lookup k, hg : w.familyAt k with
      | some b, some g =>
        if ok : g.profile = ⟨b.parent.arity, b.parent.numArity, ⟨[], b.body⟩⟩ then
          let ⟨f, h⟩ ← b.read out
          return ⟨f, .indexed hk he hm hb hg ok h⟩
        else none
      | _, _ => none

/-- The canonical constructor and its installed scheme agree on one
specialization at every occurrence of each type parameter. -/
def Domains (w : World) (ns : Namespace) (p : Surface.Path) (out : Ty n)
    (ds : List (Ty n)) : Prop :=
  ∃ f, ConstructorScheme w ns p out f ∧ ∃ τ : Fin f.scheme.arity → Ty n,
    (∀ i, TupleShape.Valid (τ i)) ∧ f.key.val.subst τ = ds.foldr Ty.arr out

/-- Read the scheme backwards. All parameters must be visible in the
result. Recheck the entire curried type in the language of source keys. -/
def domains (w : World) (ns : Namespace) (p : Surface.Path) (out : Ty n) (count : Nat) :
    Option {ds // ds.length = count ∧ Domains w ns p out ds} := do
  let ⟨f, hf⟩ ← constructorScheme w ns p out
  let (ds, b) ← arrows count f.key.val
  let τ ← (arguments ⟨f.scheme.arity, b⟩ out p.root.span).toOption
  let ts := ds.map (Ty.subst τ.val)
  if ok : ts.length = count ∧
      (∀ i, TupleShape.Valid (τ.val i)) ∧ f.key.val.subst τ.val = ts.foldr Ty.arr out then
    return ⟨ts, ok.1, f, hf, τ.val, ok.2⟩
  else none

/-- Resolve a record label in the field namespace. One grouped
substitution must explain the entire selector, including its nominal
domain. The typed pattern resolver checks the field and its carrier. -/
def Selects (ns : Namespace) (p : Surface.Path) (a b : Ty n) : Prop :=
  ∃ f, ns.HasSelectorAt p a f ∧ ∃ τ : Fin f.scheme.arity → Ty n,
    (∀ i, TupleShape.Valid (τ i)) ∧ f.key.val.subst τ = .arr a b

def selector (ns : Namespace) (p : Surface.Path) (a : Ty n) : Option {b // Selects ns p a b} := do
  let ⟨f, hf⟩ ← ns.fieldBindingAt p a
  let .arr dom cod := f.key.val | none
  let τ ← (arguments ⟨_, dom⟩ a p.root.span).toOption
  let b := cod.subst τ.val
  if ok : (∀ i, TupleShape.Valid (τ.val i)) ∧ f.key.val.subst τ.val = .arr a b then
    return ⟨b, f, hf, τ.val, ok⟩
  else none

def element : Option (Ty n) → Option (Ty n)
  | some (.list a) => some a
  | _ => none

/-- Vector segments keep the original element key. With at most one
unwritten width, the remaining length determines that segment. The
reader and the typed resolver both check the total width. -/
def segmentWidths (ns : Namespace) (ps : List String) (fuel width : Nat) (qs : List Surface.Pattern) :
    Option (Fin qs.length → Nat) := do
  let ws := qs.map (known fuel)
  guard (ws.count none ≤ 1)
  let rest := width - (ws.filterMap id).sum
  return fun i => (ws.get (i.cast (List.length_map ..).symm)).getD rest
where
  known : Nat → Surface.Pattern → Option Nat
    | _+1, ⟨_, .vector xs⟩ => some xs.length
    | f+1, ⟨_, .typed _ ty⟩ => do
      let k ← Shape.typeKeys ns ps f ty
      return (← Numeric.Adapter.vectorParts k.val).2
    | f+1, ⟨_, .paren q⟩ | f+1, ⟨_, .alias q _⟩ => known f q
    | _, _ => none

/-- A path through one original pattern. Tuple positions count source
components. The tail of a cons has the grouping of the entire list. -/
inductive Projects (w : World) (ns : Namespace) (ps : List String) :
    Surface.Pattern → Option (Ty ps.length) → String → Ty ps.length → Prop where
  | name {s x k} : Projects w ns ps ⟨s, .app ⟨x, []⟩ []⟩ (some k) x.val k
  | argument {s path q qs a ts x k} (i : Fin (q :: qs).length) :
      ts.length = (q :: qs).length → Domains w ns path a ts →
      Projects w ns ps ((q :: qs).get i) ts[i.val]? x k →
      Projects w ns ps ⟨s, .app path (q :: qs)⟩ (some a) x k
  | field {s fs a b x k} (i : Fin fs.length) : Selects ns (fs.get i).1 a b →
      Projects w ns ps (fs.get i).2 (some b) x k →
      Projects w ns ps ⟨s, .record fs⟩ (some a) x k
  | alias {s p x k} : Projects w ns ps ⟨s, .alias p x⟩ (some k) x.val k
  | inner {s p x g y k} : Projects w ns ps p g y k → Projects w ns ps ⟨s, .alias p x⟩ g y k
  | paren {s p g y k} : Projects w ns ps p g y k → Projects w ns ps ⟨s, .paren p⟩ g y k
  | typed {s p t g y k} : Projects w ns ps p g y k → Projects w ns ps ⟨s, .typed p t⟩ g y k
  | written {s p t u y k} : Shape.TypeOf ns ps t.val u →
      Projects w ns ps p (some u) y k → Projects w ns ps ⟨s, .typed p t⟩ none y k
  | tuple {s qs g y k} (i : Fin qs.length) :
      (∀ xs ∈ g.bind Shape.parts, xs.length = qs.length) →
      Projects w ns ps (qs.get i) ((g.bind Shape.parts).bind (·[i.val]?)) y k →
      Projects w ns ps ⟨s, .tuple qs⟩ g y k
  | item {s qs g y k} (i : Fin qs.length) :
      Projects w ns ps (qs.get i) (element g) y k → Projects w ns ps ⟨s, .list qs⟩ g y k
  | vector {s qs a b x k} (i : Fin qs.length) : a = Numeric.Vector.vec b qs.length →
      Projects w ns ps (qs.get i) (some b) x k → Projects w ns ps ⟨s, .vector qs⟩ (some a) x k
  | segment {s qs a b x k} (ws : Fin qs.length → Nat) (i : Fin qs.length) :
      a = Numeric.Vector.vec b (List.ofFn ws).sum →
      Projects w ns ps (qs.get i) (some (Numeric.Vector.vec b (ws i))) x k →
      Projects w ns ps ⟨s, .vectorConcat qs⟩ (some a) x k
  | head {s p q g y k} : Projects w ns ps p (element g) y k → Projects w ns ps ⟨s, .cons p q⟩ g y k
  | tail {s p q g y k} : Projects w ns ps q g y k → Projects w ns ps ⟨s, .cons p q⟩ g y k

variable {w : World} {ns : Namespace} {ps : List String} {p : Surface.Pattern} {g : Option (Ty ps.length)}

abbrev Hints (w : World) (ns : Namespace) (ps : List String) (p : Surface.Pattern) (g : Option (Ty ps.length)) :=
  (x : String) → Option {k // Projects w ns ps p g x k}

def Hints.lift {q h} (ks : Hints w ns ps p g)
    (up : ∀ {x k}, Projects w ns ps p g x k → Projects w ns ps q h x k) : Hints w ns ps q h :=
  fun x => (ks x).map fun k => ⟨k.val, up k.property⟩

/-- A typed resolver can inspect a payload even if no grouping
scheme exists, for example at a particular length. -/
abbrev Payloads (n : Nat) := Surface.Pattern → Ty n → Option (List (Surface.Pattern × Ty n))

/-- Extract grouping before lowering erases it. Each returned key has a
source path. Erased payloads can validate children only when their
grouping is unique. They cannot supply a projection witness. -/
def readUsing (inspectClear : Bool) (w : World) (ns : Namespace) (ps : List String)
    (isBinder : Surface.Name → Bool) (payloads : Payloads ps.length) :
    Nat → (p : Surface.Pattern) → (g : Option (Ty ps.length)) → Check (Hints w ns ps p g)
  | 0, p, _ => reject p.span "pattern key depth exhausted"
  | fuel+1, ⟨s, node⟩, g =>
    let go := readUsing inspectClear w ns ps isBinder payloads fuel
    let checkPayloads := fun (a : Ty ps.length) => do
      let some children := payloads ⟨s, node⟩ (TupleShape.lower a)
        | reject s "missing payload types for pattern grouping"
      for (pat, ty) in children do
        let some k := Shape.recover ty | reject pat.span "unknown source grouping for pattern payload"
        let _ ← go pat (some k.val)
      return ()
    match node, g with
    | .app ⟨x, []⟩ [], some k =>
      return fun y => if h : x.val = y ∧ isBinder x then some ⟨k, h.1 ▸ .name⟩ else none
    | .app path (q :: qs), some k => do
      let some ts := domains w ns path k (q :: qs).length
        | if TupleShape.clear (TupleShape.lower k) &&
              ((ns.constructorAt (components path)).bind w.lookup).all (TupleShape.clear ·.1.body)
            then do
              checkPayloads k
              return fun _ => none
          else reject s "unknown source grouping for constructor arguments"
      -- A clear nominal head can hide a grouped field. Skip only
      -- clear, immediate binders after specialization. Nested rows
      -- must reach their own constructor or record declaration.
      if !inspectClear && ts.val.all TupleShape.clear &&
          (q :: qs).all (fun t => t.val matches .wild | .app _ []) then
        return fun _ => none
      let ks ← Datatype.Source.collect fun i : Fin (q :: qs).length => go ((q :: qs).get i) ts.val[i.val]?
      return fun x => (List.finRange (q :: qs).length).findSome? fun i =>
        (ks i).lift (.argument i ts.property.1 ts.property.2) x
    | .record fs, some a => do
      let ks ← Datatype.Source.collect (A := fun _ : Fin fs.length => Hints w ns ps ⟨s, .record fs⟩ (some a)) fun i => do
        let f := fs.get i
        let some b := selector ns f.1 a
          | reject f.1.root.span "unknown source grouping for record field"
        let sub ← go f.2 (some b.val)
        return sub.lift (.field i b.property)
      return fun x => (List.finRange fs.length).findSome? fun i => ks i x
    | .alias p x, some k => do
      let sub ← go p (some k)
      return fun y => if h : x.val = y then some ⟨k, h ▸ .alias⟩ else sub.lift .inner y
    | .alias p _, none => return (← go p none).lift .inner
    | .paren p, g => return (← go p g).lift .paren
    | .typed p ty, some k => do
      let depth := ty.span.stop.offset + 1
      if let some written := Shape.typeKeys ns ps depth ty then
        if written.val ≠ k then reject s "conflicting tuple grouping on pattern annotation"
      else if let some u := PartialDomain.template? ns ps depth ty then
        let some written := u.key? depth (TupleShape.lower k)
          | reject s "unknown tuple grouping on partial pattern annotation"
        if written.val.val ≠ k then reject s "conflicting tuple grouping on partial pattern annotation"
      return (← go p (some k)).lift .typed
    | .typed p ty, none => do
      match Shape.typeKeys ns ps (ty.span.stop.offset + 1) ty with
      | none => return (← go p none).lift .typed
      | some w => return (← go p (some w.val)).lift (.written w.property)
    | .tuple qs, g => do
      let parts := g.bind Shape.parts
      if ok : ∀ xs ∈ parts, xs.length = qs.length then
        let ks ← Datatype.Source.collect fun i : Fin qs.length => go (qs.get i) (parts.bind (·[i.val]?))
        return fun x => (List.finRange qs.length).findSome? fun i => (ks i).lift (.tuple i ok) x
      else reject s "conflicting tuple grouping on pattern input"
    | .list qs, g => do
      let ks ← Datatype.Source.collect fun i : Fin qs.length => go (qs.get i) (element g)
      return fun x => (List.finRange qs.length).findSome? fun i => (ks i).lift (.item i) x
    | .vector qs, some k => do
      let some (b, _) := Numeric.Adapter.vectorParts k | return fun _ => none
      if eq : k = Numeric.Vector.vec b qs.length then
        let ks ← Datatype.Source.collect fun i : Fin qs.length => go (qs.get i) (some b)
        return fun x => (List.finRange qs.length).findSome? fun i => (ks i).lift (.vector i eq) x
      else reject s "vector length mismatch"
    | .vectorConcat qs, some k => do
      let some (b, n) := Numeric.Adapter.vectorParts k | return fun _ => none
      let some ws := segmentWidths ns ps fuel n qs
        | reject s "unknown grouping for vector segments"
      if eq : k = Numeric.Vector.vec b (List.ofFn ws).sum then
        let ks ← Datatype.Source.collect fun i : Fin qs.length => go (qs.get i) (some (Numeric.Vector.vec b (ws i)))
        return fun x => (List.finRange qs.length).findSome? fun i => (ks i).lift (.segment ws i eq) x
      else reject s "vector segments do not fill the input"
    | .cons p q, g => do
      let h ← go p (element g)
      let t ← go q g
      return fun x => t.lift .tail x <|> h.lift .head x
    | _, _ => return fun _ => none

/-- Standalone grouping cannot inspect an erased payload. -/
def readWith (inspectClear : Bool) (w : World) (ns : Namespace) (ps : List String)
    (isBinder : Surface.Name → Bool) :=
  readUsing inspectClear w ns ps isBinder (fun _ _ => none)

/-- The term checker has the carrier of every local. The standalone
arm reader also projects clear fields to type shadowing binders. -/
def read := readWith false

variable {ls : List String} {Γ : Ctx ps.length ls.length}

/-- Only new slots receive projected keys. Check the actual carrier of
each slot and reuse the linker's suffix and shadowing discipline. -/
def Hints.at (ks : Hints w ns ps p g) (x : String) (a : Ty ps.length) :
    Option {k : TupleShape.Key a // Projects w ns ps p g x k.val} := do
  let v ← ks x
  Shape.pack a v.val v.property

def Hints.extend (ks : Hints w ns ps p g) (δ : Shape.Locals Γ)
    (xs : List String) (ctx : Ctx ps.length xs.length) : Shape.Locals ctx := fun i =>
  if i.val < xs.length - ls.length then (ks.at (xs.get i) (ctx i)).map Subtype.val
  else δ.forward (ls := ls) xs ctx i

end Silmaril.Logic.Lem.Pattern.Linker.Keys
