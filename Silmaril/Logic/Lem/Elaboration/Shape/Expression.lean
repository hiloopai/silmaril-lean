module

public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Indexed.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Paths
public import Silmaril.Logic.Lem.Datatype.Source.Types.Check
public import Silmaril.Logic.Lem.Elaboration.Shape.Demand
public import Silmaril.Logic.Lem.Elaboration.Code.Claims
public import Silmaril.Logic.Lem.Elaboration.Shape.Result
public import Silmaril.Logic.Lem.Elaboration.Shape.Family
public import Silmaril.Logic.Lem.Numeric.Adapter.Position
public import Silmaril.Logic.Lem.Elaboration.Resolve.Check
public import Silmaril.Logic.Lem.Sugar.Sets.Head
public import Silmaril.Logic.Lem.Sugar.Adapter.Constraints

/-! # Evidence of source grouping at a checked expression type -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration.Shape
open Core (Ctx Ty)
open Numeric.Adapter (vectorParts closedSize ClosedSize)
open Numeric.Vector (vec)

/-- The payload must occur in the action type. All occurrences must
agree before lowering, even under a transparent alias. -/
def Payload {n} (ns : Namespace) (m : Surface.Path) (whole item : Ty n) : Prop :=
  ∃ md t, ns.ContainsModule (components m) md ∧ TypeOf md ["a"] unaryT.val t ∧
    argumentAt 0 t whole = some item ∧ t.subst (fun _ => item) = whole

def payload {n} (ns : Namespace) (m : Surface.Path) (whole : Ty n) :
    Option {k // Payload ns m whole k} := do
  let ⟨md, hm⟩ ← ns.moduleAt (components m)
  let ⟨t, ht⟩ ← typeKeys md ["a"] 2 unaryT
  match atKey : argumentAt 0 t whole with
  | none => none
  | some k =>
    if all : t.subst (fun _ => k) = whole then return ⟨k, md, t, hm, ht, atKey, all⟩ else none

/-- A scope for reading grouping, independent of the term checker. -/
structure DoScope (n : Nat) where
  names : List String
  ctx : Ctx n names.length
  keys : Locals ctx

def DoScope.push {n} (s : DoScope n) (x : String) (k : Ty n) (h : TupleShape.Valid k) : DoScope n :=
  ⟨x :: s.names, s.ctx.push (TupleShape.lower k), s.keys.push _ (some ⟨k, h, rfl⟩)⟩

/-- Omitting an unknown slot must not uncover an older key. -/
def Fresh (ns : Namespace) (ls : List String) (x : String) : Prop :=
  x ∉ ls ∧ (ns.values.lookup x).isNone ∧ (ns.modules.lookup x).isNone

instance {ns ls x} : Decidable (Fresh ns ls x) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

open Pattern.Linker in
/-- Each new key has a path through the original pattern, starting
at the element of the preceding collection or the payload of an action. -/
inductive Projected (w : World) (ns : Namespace) (ps : List String) (p : Surface.Pattern) (item : Ty ps.length) :
    List String → DoScope ps.length → DoScope ps.length → Prop where
  | nil {s} : Projected w ns ps p item [] s s
  | cons {x xs s v k} (h : TupleShape.Valid k) : Keys.Projects w ns ps p (some item) x k →
      Projected w ns ps p item xs (s.push x k h) v → Projected w ns ps p item (x :: xs) s v
  | fresh {x xs s v} : Fresh ns s.names x → Projected w ns ps p item xs s v →
      Projected w ns ps p item (x :: xs) s v

def project {w ns ps p item} (keys : Pattern.Linker.Keys.Hints w ns ps p (some item)) :
    (xs : List String) → (s : DoScope ps.length) → Option {v // Projected w ns ps p item xs s v}
  | [], s => some ⟨s, .nil⟩
  | x :: xs, s =>
    match keys x with
    | none =>
      if h : Fresh ns s.names x then (project keys xs s).map fun v => ⟨v.val, .fresh h v.property⟩ else none
    | some k =>
      if h : TupleShape.Valid k.val then
        (project keys xs (s.push x k.val h)).map fun v => ⟨v.val, .cons h k.property v.property⟩
      else none

/-- One independently projected scope per original arm, all starting
from the same outer locals and input grouping. -/
def ArmScopes (w : World) (ns : Namespace) (ps : List String)
    (outer : DoScope ps.length) (item : Ty ps.length) (rows : List (Surface.Pattern × Surface.Expr))
    (scopes : Fin rows.length → DoScope ps.length) : Prop :=
  0 < rows.length ∧ TupleShape.Valid item ∧ ∀ i,
    let p := (rows.get i).1
    Projected w ns ps p item (armNames w ns outer.names p) outer (scopes i)

def collection {n} (isList : Bool) (a : Ty n) : Ty n :=
  if isList then .list a else Sugar.Sets.ty a

def restriction (isList : Bool) (p : Surface.Pattern) (e : Surface.Expr) : Surface.Binder Surface.Expr :=
  if isList then .list p e else .set p e

/-- Close implicit names exactly once, in the scope outside the comprehension. -/
def domains (ns : Namespace) (ls : List String) (isList : Bool) (e : Surface.Expr)
    (bs : List (Surface.Binder Surface.Expr)) :=
  if isList then bs else Sugar.Source.setBinders ns ls e bs

/-- A qualified declaration can supply a written key. In its absence
the unspecialized plain scheme must admit exactly one key. -/
def QualifiedKey (ns : Namespace) (k : Key) (s : Core.Scheme) (x : Scheme s) : Prop :=
  ns.schemeKey k s = some x ∨ ns.schemeBinding k = none ∧ ∀ y : Scheme s, y = x

def qualifiedKey (ns : Namespace) (k : Key) (s : Core.Scheme) :
    Option {x // QualifiedKey ns k s x} :=
  match h : ns.schemeKey k s with
  | some x => some ⟨x, .inl h⟩
  | none =>
    if missing : ns.schemeBinding k = none then
      if clear : TupleShape.clear s.body then
        some ⟨TupleShape.ofClear _ clear, .inr ⟨missing, fun y => y.eq_of_clear clear⟩⟩
      else none
    else none

/-- The application uses a registered source scheme that is a
suffix of the installed scheme at the same parameter indices. The
term checker separately selects and supplies the hidden arguments. -/
structure QualifiedFit {n : Nat} (w : World) (ns : Namespace) (ls : List String)
    (e : Surface.ExprNode) (ds : List (Ty n)) (b : Ty n) where
  path : Surface.Path
  named : NameAt e path
  name : Key
  free : ls.finIdxOf? path.root.val = none
  resolves : ns.Resolves (components path) name
  entry : Entry w.frag
  found : w.lookup name = some entry
  plain : Core.Scheme
  hidden : List (Ty plain.arity)
  registered : ((w.claimSignatures ns).lookup name).map Sigma.fst = some plain
  installed : hidden ≠ [] ∧ entry.1 = ⟨plain.arity, hidden.foldr Ty.arr plain.body⟩
  key : Scheme plain
  declared : QualifiedKey ns name plain key
  args : Fin plain.arity → Ty n
  fit : Specialization key args ds b none

def hiddenArgs {n} (wanted : Ty n) : Ty n → List (Ty n)
  | .arr a r => if wanted = .arr a r then [] else a :: hiddenArgs wanted r
  | _ => []

def qualifiedFit {n} (w : World) (ns : Namespace) (ls : List String)
    (e : Surface.ExprNode) (ds : List (Ty n)) (b : Ty n) : Option (QualifiedFit w ns ls e ds b) := do
  let ⟨p, hp⟩ ← nameAt e
  if free : ls.finIdxOf? p.root.val = none then do
    let ⟨k, hk⟩ ← (ns.resolve p.root.span (components p)).toOption
    match found : w.lookup k with
    | none => none
    | some entry =>
      match reg : ((w.claimSignatures ns).lookup k).map Sigma.fst with
      | none => none
      | some s =>
        if arity : entry.1.arity = s.arity then do
          let hidden := hiddenArgs s.body (arity ▸ entry.1.body)
          if h : hidden ≠ [] ∧ entry.1 = ⟨s.arity, hidden.foldr Ty.arr s.body⟩ then
            let ⟨x, declared⟩ ← qualifiedKey ns k s
            let ⟨σ, _⟩ ← (arguments s ((ds.map TupleShape.lower).foldr Ty.arr b) p.root.span).toOption
            let fit ← specialize x σ ds b none
            return ⟨p, hp, k, free, hk, entry, found, s, hidden, reg, h, x, declared, σ, fit⟩
          else none
        else none
  else none

mutual

/-- This records grouping at an independently checked carrier.
Local binders shadow canonical keys. All occurrences of a scheme
parameter share one valid source key. -/
inductive Grouping (w : World) (ns : Namespace) (ps : List String) :
    (ls : List String) → (Γ : Ctx ps.length ls.length) → Locals Γ → Surface.ExprNode → Ty ps.length → Prop where
  | clear {ls Γ δ e a} : TupleShape.clear a → Grouping w ns ps ls Γ δ e a
  | localKey {ls : List String} {Γ : Ctx ps.length ls.length} {δ : Locals Γ} {p i x} :
      ls.finIdxOf? p.root.val = some i → p.rest = [] → δ i = some x →
      Grouping w ns ps ls Γ δ (.ident p) x.val
  | globalKey {ls : List String} {Γ : Ctx ps.length ls.length} {δ : Locals Γ} {p k entry x}
      (σ : Fin entry.1.arity → Ty ps.length) :
      ls.finIdxOf? p.root.val = none → ns.Resolves (components p) k →
      w.lookup k = some entry → sourceScheme w ns k entry.1 = some x →
      (∀ i, TupleShape.Valid (σ i)) → Grouping w ns ps ls Γ δ (.ident p) (x.val.subst σ)
  | indexedKey {ls Γ δ p k a} : ls.finIdxOf? p.root.val = none →
      Datatype.Adapter.IndexedName w ns p k →
      Pattern.Linker.Keys.Domains w ns p (Datatype.Adapter.resultType a) (Datatype.Adapter.argumentTypes a) →
      Grouping w ns ps ls Γ δ (.ident p) a
  | valuePath {ls Γ δ p next a} : Datatype.Adapter.Projects ns ls (.ident p) next →
      Grouping w ns ps ls Γ δ next a → Grouping w ns ps ls Γ δ (.ident p) a
  | fieldPath {ls Γ δ e p next a} : Datatype.Adapter.Projects ns ls (.field e p) next →
      Grouping w ns ps ls Γ δ next a → Grouping w ns ps ls Γ δ (.field e p) a
  | field {ls Γ δ e p a b} : Datatype.Adapter.Projects.Terminal ns ls (.field e p) →
      Grouping w ns ps ls Γ δ e.val a → Pattern.Linker.Keys.Selects ns p a b →
      Grouping w ns ps ls Γ δ (.field e p) b
  | paren {ls Γ δ e a} : Grouping w ns ps ls Γ δ e.val a → Grouping w ns ps ls Γ δ (.paren e) a
  | block {ls Γ δ e a} : Grouping w ns ps ls Γ δ e.val a → Grouping w ns ps ls Γ δ (.block e) a
  | typed {ls Γ δ e t a} : TypeOf ns ps t.val a → Grouping w ns ps ls Γ δ e.val a →
      Grouping w ns ps ls Γ δ (.typed e t) a
  | record {ls Γ δ a} {base : Option Surface.Expr} {fs : List (Surface.Path × Surface.Expr)}
      (ks : Fin fs.length → Ty ps.length) :
      (∀ e ∈ base, Grouping w ns ps ls Γ δ e.val a) →
      (∀ i, Pattern.Linker.Keys.Selects ns (fs.get i).1 a (ks i)) →
      (∀ i, Grouping w ns ps ls Γ δ (fs.get i).2.val (ks i)) →
      Grouping w ns ps ls Γ δ (.record base fs) a
  | nil {ls Γ δ a} : TupleShape.Valid a → Grouping w ns ps ls Γ δ (.list []) (.list a)
  | list {ls Γ δ e a} {es : List Surface.Expr} : Grouping w ns ps ls Γ δ e.val a →
      (∀ i, Grouping w ns ps ls Γ δ (es.get i).val a) → Grouping w ns ps ls Γ δ (.list (e :: es)) (.list a)
  | set {ls Γ δ es a} : Grouping w ns ps ls Γ δ (.list es) (.list a) →
      Grouping w ns ps ls Γ δ (.set es) (Sugar.Sets.ty a)
  | comprehension {ls Γ δ isList elem bs pred a} {s : DoScope ps.length} :
      DomainScope w ns ps (domains ns ls isList elem bs) ⟨ls, Γ, δ⟩ s →
      Grouping w ns ps s.names s.ctx s.keys elem.val a →
      Grouping w ns ps ls Γ δ (.comprehension isList elem bs pred) (collection isList a)
  | tuple {ls Γ δ} {es : List Surface.Expr} (ks : Fin es.length → Ty ps.length) :
      2 ≤ es.length → (∀ i, Grouping w ns ps ls Γ δ (es.get i).val (ks i)) →
      Grouping w ns ps ls Γ δ (.tuple es) (TupleShape.tuple (List.ofFn ks))
  | app {ls Γ δ f x a b} : Grouping w ns ps ls Γ δ f.val (.arr a b) → Grouping w ns ps ls Γ δ x.val a →
      Grouping w ns ps ls Γ δ (.app f x) b
  | qualifiedApp {ls Γ δ} {f x d ds b} (u : QualifiedFit w ns ls f.val (d :: ds) b) :
      Grouping w ns ps ls Γ δ x.val d →
      Grouping w ns ps ls Γ δ (.app f x) (ds.foldr Ty.arr u.fit.result.val)
  | familyApp {ls Γ δ} {f x d ds b} (u : FamilyFit w ns ls f.val (d :: ds) b) :
      Grouping w ns ps ls Γ δ x.val d →
      Grouping w ns ps ls Γ δ (.app f x) (ds.foldr Ty.arr u.fit.result.val)
  | emptyVector {ls Γ δ} {a} : TupleShape.Valid a → Grouping w ns ps ls Γ δ (.vector []) (vec a 0)
  | vector {ls Γ δ} {xs : List Surface.Expr} {a} : 0 < xs.length →
      (∀ i, Grouping w ns ps ls Γ δ (xs.get i).val a) →
      Grouping w ns ps ls Γ δ (.vector xs) (vec a xs.length)
  | index {ls Γ δ} {x first a n lo} : Grouping w ns ps ls Γ δ x.val (vec a n) →
      ClosedSize first lo → lo < n → Grouping w ns ps ls Γ δ (.access x first none) a
  | slice {ls Γ δ} {x first last a n lo hi} : Grouping w ns ps ls Γ δ x.val (vec a n) →
      ClosedSize first lo → ClosedSize last hi → lo ≤ hi → hi ≤ n →
      Grouping w ns ps ls Γ δ (.access x first (some last)) (vec a (hi-lo))
  | cons {ls Γ δ h t a} : Grouping w ns ps ls Γ δ (operatorApp h ⟨h.span, "::"⟩ t) a →
      Grouping w ns ps ls Γ δ (.cons h t) a
  | binop {ls Γ δ l op r a} : Grouping w ns ps ls Γ δ (operatorApp l op r) a →
      Grouping w ns ps ls Γ δ (.binop l op r) a
  | ite {ls Γ δ c t f a} : Grouping w ns ps ls Γ δ t.val a → Grouping w ns ps ls Γ δ f.val a →
      Grouping w ns ps ls Γ δ (.ite c t f) a
  | matchRows {ls Γ δ src rows k b} {ss : Fin rows.length → DoScope ps.length} :
      Grouping w ns ps ls Γ δ src.val k → ArmScopes w ns ps ⟨ls, Γ, δ⟩ k rows ss →
      (∀ i, Grouping w ns ps (ss i).names (ss i).ctx (ss i).keys (rows.get i).2.val b) →
      Grouping w ns ps ls Γ δ (.cases (some src) rows) b
  | functionRows {ls Γ δ rows k b} {ss : Fin rows.length → DoScope ps.length} :
      ArmScopes w ns ps ⟨ls, Γ, δ⟩ k rows ss →
      (∀ i, Grouping w ns ps (ss i).names (ss i).ctx (ss i).keys (rows.get i).2.val b) →
      Grouping w ns ps ls Γ δ (.cases none rows) (.arr k b)
  | binding {ls Γ δ x e b} :
      Grouping w ns ps ls Γ δ (.cases (some (localRow ns x).2) [((localRow ns x).1, e)]) b →
      Grouping w ns ps ls Γ δ (.letIn x e) b
  | parameter {ls Γ δ p qs e b} :
      Grouping w ns ps ls Γ δ (.cases none [(p, curry qs e)]) b →
      Grouping w ns ps ls Γ δ (.lambda (p :: qs) e) b
  | doDone {ls Γ δ m r a} : Grouping w ns ps ls Γ δ r.val a → Grouping w ns ps ls Γ δ (.doBlock m [] r) a
  | doFresh {ls : List String} {Γ : Ctx ps.length ls.length} {δ : Locals Γ} {m p e bs r a} :
      (∀ x ∈ patternNames p, Fresh ns ls x) → Grouping w ns ps ls Γ δ (.doBlock m bs r) a →
      Grouping w ns ps ls Γ δ (.doBlock m ((p,e) :: bs) r) a
  | doBind {ls Γ δ m p e bs r whole item a} {s : DoScope ps.length} :
      Grouping w ns ps ls Γ δ e.val whole → Payload ns m whole item →
      Projected w ns ps p item (patternNames p) ⟨ls, Γ, δ⟩ s →
      Grouping w ns ps s.names s.ctx s.keys (.doBlock m bs r) a →
      Grouping w ns ps ls Γ δ (.doBlock m ((p,e) :: bs) r) a

/-- Each restriction projects from its own collection in the preceding
scope. An unrestricted name without a key must hide no earlier binding. -/
inductive DomainScope (w : World) (ns : Namespace) (ps : List String) :
    List (Surface.Binder Surface.Expr) → DoScope ps.length → DoScope ps.length → Prop where
  | nil {s} : DomainScope w ns ps [] s s
  | name {x bs s t} : Fresh ns s.names x.val → DomainScope w ns ps bs s t →
      DomainScope w ns ps (.name x :: bs) s t
  | bind {isList p e a bs s v t} :
      Grouping w ns ps s.names s.ctx s.keys e.val (collection isList a) →
      Projected w ns ps p a (patternNames p) s v → DomainScope w ns ps bs v t →
      DomainScope w ns ps (restriction isList p e :: bs) s t

end

variable {w : World} {ns : Namespace} {ps ls : List String} {Γ : Ctx ps.length ls.length}

/-- The operator retains its lexical identity and may have been rebound. -/
theorem Grouping.cons_iff {δ h t a} :
    Grouping w ns ps ls Γ δ (.cons h t) a ↔
      Grouping w ns ps ls Γ δ (operatorApp h ⟨h.span, "::"⟩ t) a := by
  refine ⟨?_, .cons⟩
  intro v
  cases v with | clear c => exact .clear c | cons k => exact k

/-- Even an unselected branch has the grouping of the whole conditional. -/
theorem Grouping.ite_iff {δ c t f k} :
    Grouping w ns ps ls Γ δ (.ite c t f) k ↔
      Grouping w ns ps ls Γ δ t.val k ∧ Grouping w ns ps ls Γ δ f.val k := by
  refine ⟨?_, fun h => .ite h.1 h.2⟩
  intro h
  cases h with | clear v => exact ⟨.clear v, .clear v⟩ | ite x y => exact ⟨x, y⟩

/-- Ambiguous result grouping comes from the original element in the
scope of all preceding restrictions, including implicit set binders. -/
theorem Grouping.comprehension_element {δ isList elem bs pred k} (ambiguous : ¬TupleShape.clear k)
    (h : Grouping w ns ps ls Γ δ (.comprehension isList elem bs pred) k) :
    ∃ s a, k = collection isList a ∧ DomainScope w ns ps (domains ns ls isList elem bs) ⟨ls, Γ, δ⟩ s ∧
      Grouping w ns ps s.names s.ctx s.keys elem.val a := by
  cases h with
  | clear c => exact (ambiguous c).elim
  | comprehension inputs item => exact ⟨_, _, rfl, inputs, item⟩

/-- An ambiguous result needs evidence at the original final expression. -/
theorem Grouping.do_nil {δ m e a} (ambiguous : ¬TupleShape.clear a)
    (h : Grouping w ns ps ls Γ δ (.doBlock m [] e) a) : Grouping w ns ps ls Γ δ e.val a := by
  cases h with
  | clear c => exact (ambiguous c).elim
  | doDone he => exact he

/-- At each step, either none of the potential binders can expose an
older key, or the new scope is justified by this very action and pattern. -/
theorem Grouping.do_cons {δ m p e bs r a} (ambiguous : ¬TupleShape.clear a)
    (h : Grouping w ns ps ls Γ δ (.doBlock m ((p,e) :: bs) r) a) :
    ((∀ x ∈ patternNames p, Fresh ns ls x) ∧ Grouping w ns ps ls Γ δ (.doBlock m bs r) a) ∨
    ∃ whole item s, Grouping w ns ps ls Γ δ e.val whole ∧ Payload ns m whole item ∧
      Projected w ns ps p item (patternNames p) ⟨ls, Γ, δ⟩ s ∧
      Grouping w ns ps s.names s.ctx s.keys (.doBlock m bs r) a := by
  cases h with
  | clear c => exact (ambiguous c).elim
  | doFresh free next => exact .inl ⟨free, next⟩
  | doBind hw hk hs next => exact .inr ⟨_, _, _, hw, hk, hs, next⟩

def Of (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length) :
    Judgment Γ := fun δ e _ x => Grouping w ns ps ls Γ δ e x.val

/-- Split only as many products as the original source arity requires.
The last component may itself be a tuple. -/
def split {n} : Nat → Ty n → Option (List (Ty n))
  | 1, a => some [a]
  | k+2, .prod a b => (split (k+1) b).map (a :: ·)
  | _, _ => none

def reference (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) (p : Surface.Path) (a : Ty ps.length) (hint : Option (TupleShape.Key a) := none) :
    Option {x : TupleShape.Key a // Of w ns ps ls Γ δ (.ident p) x} :=
  match hl : ls.finIdxOf? p.root.val with
  | some i =>
    if hp : p.rest = [] then
      match h : δ i with
      | some x => pack a x.val (Grouping.localKey hl hp h)
      | none => none
    else none
  | none => do
    let ⟨k, hk⟩ ← (ns.resolve p.root.span (components p)).toOption
    match found : w.lookup k with
    | none => do
      if h : ns.constructorAt (components p) = some k then
        let out ← hint.map (fun v => Datatype.Adapter.resultType v.val) <|>
          (recover (Datatype.Adapter.resultType a)).map Subtype.val
        let .named head sizes args := out | none
        let out := Ty.named head sizes args
        let ds ← Pattern.Linker.Keys.domains w ns p out (Datatype.Adapter.argumentTypes a).length
        let key := ds.val.foldr Ty.arr out
        pack a key (Grouping.indexedKey hl ⟨hk, h, found⟩ (by
          simpa [key, out, Datatype.Adapter.argumentTypes_foldr, Datatype.Adapter.resultType_foldr,
            Datatype.Adapter.argumentTypes, Datatype.Adapter.resultType] using ds.property.2))
      else none
    | some c =>
      match hx : sourceScheme w ns k c.1 with
      | none => none
      | some x => do
        let ⟨σ, _⟩ ← (arguments c.1 a p.root.span).toOption
        if known : ∀ i, TupleShape.clear (σ i) then
          pack a (x.val.subst σ) (Grouping.globalKey σ hl hk found hx
            (fun i => (TupleShape.ofClear _ (known i)).property.1))
        else do
          let target ← hint
          let fit ← specialize x σ [] a (some target)
          let τ := fun i => (fit.args i).val
          pack a (x.val.subst τ) (Grouping.globalKey τ hl hk found hx (fun i => (fit.args i).property.1))

/-- Propose a carrier from the visible names, including record
selectors. The reader checks the original expression at this type. -/
def headType (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length) :
    Nat → Surface.ExprNode → Option (Ty ps.length)
  | 0, _ => none
  | fuel+1, .ident p => do
    if let some next := Datatype.Adapter.project ns ls (.ident p) then
      return ← headType w ns ps ls Γ fuel next.val
    if let some i := ls.finIdxOf? p.root.val then
      guard p.rest.isEmpty
      return Γ i
    let ⟨k, _⟩ ← (ns.resolve p.root.span (components p)).toOption
    let ⟨⟨0, a⟩, _⟩ ← w.lookup k | none
    return a.subst Fin.elim0
  | fuel+1, .field e p => do
    if let some next := Datatype.Adapter.project ns ls (.field e p) then
      return ← headType w ns ps ls Γ fuel next.val
    let a ← headType w ns ps ls Γ fuel e.val <|> parameterHint w ns fuel ls Γ e
    let ⟨f, _⟩ ← ns.fieldBindingAt p a
    let .arr dom cod := f.scheme.body | none
    let σ ← (arguments ⟨_, dom⟩ a e.span).toOption
    return cod.subst σ.val
  | fuel+1, .record (some e) _ =>
    headType w ns ps ls Γ fuel e.val <|> parameterHint w ns fuel ls Γ e
  | fuel+1, .record none fs => do
    let (path, _) ← fs.head?
    let ⟨f, _⟩ ← ns.fieldBinding path
    let .arr dom _ := f.scheme.body | none
    let candidates := if f.scheme.arity == 0 then [] else fs.filterMap fun (p, rhs) => do
      let ⟨g, _⟩ ← ns.fieldBinding p
      let .arr _ cod := g.scheme.body | none
      let t ← headType w ns ps ls Γ fuel rhs.val <|> parameterHint w ns fuel ls Γ rhs
      if same : f.scheme.arity = g.scheme.arity then
        return fun (i : Fin f.scheme.arity) => argumentAt (i.cast same) cod t
      else none
    let σ ← (gather fun i : Fin f.scheme.arity => (candidates.findSome? (· i)).elim
      (reject path.root.span "unknown record parameter") Except.ok).toOption
    return dom.subst (rigidArgs σ)
  | fuel+1, .typed _ t => (lowerTypeIn ns ps fuel t).toOption.map Subtype.val
  | fuel+1, .paren t | fuel+1, .block t => headType w ns ps ls Γ fuel t.val
  | fuel+1, .vector (x :: xs) => do
    let a ← headType w ns ps ls Γ fuel x.val <|> parameterHint w ns fuel ls Γ x
    return vec a (1 + xs.length)
  | fuel+1, .access x first last => do
    let (a, _) ← vectorParts (← headType w ns ps ls Γ fuel x.val)
    match last with
    | none => return a
    | some hi => return vec a ((← (closedSize hi).toOption).val - (← (closedSize first).toOption).val)
  | fuel+1, .app f _ => do
    let .arr _ b ← headType w ns ps ls Γ fuel f.val | none
    return b
  | _, _ => none

/-- Collect original operands from right to left. Specialization solves
the *entire* arrow, checking repeated slots against both grouped operands
and the Core instance. There is no result key hint for an application. -/
def spine (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) (child : (t : Surface.ExprNode) → (a : Ty ps.length) →
      Option {x : TupleShape.Key a // Of w ns ps ls Γ δ t x}) (b : Ty ps.length) :
    Nat → (e : Surface.ExprNode) → (ds : List (Ty ps.length)) →
    Option {x : TupleShape.Key b // Grouping w ns ps ls Γ δ e (ds.foldr Ty.arr x.val)}
  | 0, _, _ => none
  | fuel+1, e, ds =>
    let go := spine w ns ps ls Γ δ child b fuel
    match e with
    | .paren t => (go t.val ds).map fun x => ⟨x.val, .paren x.property⟩
    | .block t => (go t.val ds).map fun x => ⟨x.val, .block x.property⟩
    | .app f arg => do
      let a ← headType w ns ps ls Γ fuel arg.val <|> parameterHint w ns fuel ls Γ arg <|> do
        -- An earlier higher-order operand may specialize only after a
        -- later one. Only the carrier is proposed by erased inference.
        let fn ← resolveExpr w.signatures ns fuel ls f
        argumentType Γ fn.val ((ds.map TupleShape.lower).foldr Ty.arr b)
      let ⟨k, h⟩ ← child arg.val a
      if let some u := familyFit w ns ls f.val (k.val :: ds) b then
        return ⟨u.fit.result, .familyApp u h⟩
      if let some ⟨out, ho⟩ := go f.val (k.val :: ds) then
        return ⟨out, .app ho h⟩
      let u ← qualifiedFit w ns ls f.val (k.val :: ds) b
      return ⟨u.fit.result, .qualifiedApp u h⟩
    | .ident p =>
      if free : ls.finIdxOf? p.root.val = none then do
        let ⟨name, resolved⟩ ← (ns.resolve p.root.span (components p)).toOption
        match found : w.lookup name with
        | none => none
        | some v =>
          match hk : sourceScheme w ns name v.1 with
          | none => none
          | some f => do
            let ty := (ds.map TupleShape.lower).foldr Ty.arr b
            let ⟨σ, _⟩ ← (arguments v.1 ty p.root.span).toOption
            let fit ← specialize f σ ds b none
            have h := Grouping.globalKey (ps := ps) (Γ := Γ) (δ := δ)
              (fun i => (fit.args i).val) free resolved found hk (fun i => (fit.args i).property.1)
            return ⟨fit.result, fit.fits.1 ▸ h⟩
      else none
    | _ => none

/-- Only a width proposal. The recursive key and the bounds below
are checked against the original operand and the requested carrier. -/
def vectorWidth (w : World) (ns : Namespace) (ps ls : List String) (Γ : Core.Ctx ps.length ls.length) :
    Nat → Surface.ExprNode → Option Nat
  | 0, _ => none
  | _+1, .vector xs => some xs.length
  | k+1, .paren x | k+1, .block x => vectorWidth w ns ps ls Γ k x.val
  | _+1, .access _ l (some h) => do return (← (closedSize h).toOption).val - (← (closedSize l).toOption).val
  | k+1, e => do return (← vectorParts (← headType w ns ps ls Γ k e)).2

def keyAt {n} (a k : Ty n) : Option (TupleShape.Key a) :=
  if h : TupleShape.Valid k ∧ TupleShape.lower k = a then some ⟨k, h⟩ else none

/-- Skip already applied arrows to propose an instance from later
operands. This is only a template. Every skipped operand still owes
a grouping derivation in the original scope. -/
def residual (w : World) (ns : Namespace) (ls : List String) :
    Nat → Surface.ExprNode → Option Core.Scheme
  | 0, _ => none
  | fuel+1, .paren e | fuel+1, .block e => residual w ns ls fuel e.val
  | fuel+1, .app f _ => do
    let ⟨n, .arr _ b⟩ ← residual w ns ls fuel f.val | none
    return ⟨n, b⟩
  | _+1, .ident p => do
    guard (ls.finIdxOf? p.root.val).isNone
    let ⟨k, _⟩ ← (ns.resolve p.root.span (components p)).toOption
    let c ← w.lookup k
    let g ← sourceScheme w ns k c.1
    return ⟨c.1.arity, g.val⟩
  | _, _ => none

def arrowProposal {n} (w : World) (ns : Namespace) (ls : List String) (fuel : Nat)
    (f : Surface.ExprNode) (arg result : Option (Ty n)) : Option (Ty n × Ty n) := do
  let some ⟨m, .arr a b⟩ := residual w ns ls fuel f
    | result.bind (Datatype.Adapter.indexedArrow w ns ls f)
  let pick := fun i : Fin m => arg.bind (argumentAt i a) <|> result.bind (argumentAt i b)
  if h : ∀ i, (pick i).isSome then
    let τ := rigidArgs fun i => (pick i).get (h i)
    return (a.subst τ, b.subst τ)
  else none

def itemKey {n} {c : Ty n} (a : Ty n) (x : TupleShape.Key c) : Option (TupleShape.Key a) := do
  let .list item := x.val | none
  keyAt a item

/-- Check the whole constructor, including its identity for a nominal set. -/
def collectionItem {n} (isList : Bool) (whole : Ty n) :
    Option {a // whole = collection isList a} := do
  let a ← argumentAt 0 (collection isList (.param 0 : Ty 1)) whole
  if same : whole = collection isList a then return ⟨a, same⟩ else none

def projectInput (w : World) (ns : Namespace) (ps : List String) (fuel : Nat)
    (s : DoScope ps.length) (p : Surface.Pattern) (k : Ty ps.length) :
    Option {v // Projected w ns ps p k (patternNames p) s v} := do
  let binder := fun (x : Surface.Name) => s.names.contains x.val || (ns.constructorAt [x.val]).isNone
  let ks ← (Pattern.Linker.Keys.read w ns ps binder fuel p (some k)).toOption
  project ks (patternNames p) s

/-- A carrier proposal only. The reader must establish grouping for
the entire domain, including every literal element and both branches. -/
def domainType (w : World) (ns : Namespace) (ps : List String) (s : DoScope ps.length) :
    Nat → Surface.Expr → Option (Ty ps.length)
  | 0, _ => none
  | fuel+1, e =>
    let go := domainType w ns ps s fuel
    match e.val with
    | .paren x | .block x => go x
    | .list xs => (xs.findSome? go).map Ty.list
    | .set xs => (xs.findSome? go).map Sugar.Sets.ty
    | .ite _ t f => go t <|> go f
    | .comprehension .. | .doBlock .. => Sugar.Adapter.carrierHint w ns ps s.names s.ctx (fuel+1) e
    | _ => headType w ns ps s.names s.ctx fuel e.val <|> parameterHint w ns fuel s.names s.ctx e

def readDomains (w : World) (ns : Namespace) (ps : List String) (fuel : Nat)
    (child : (s : DoScope ps.length) → (e : Surface.ExprNode) → (a : Ty ps.length) →
      Option {x : TupleShape.Key a // Of w ns ps s.names s.ctx s.keys e x}) :
    (bs : List (Surface.Binder Surface.Expr)) → (s : DoScope ps.length) →
      Option {t // DomainScope w ns ps bs s t}
  | [], s => some ⟨s, .nil⟩
  | b :: bs, s =>
    let next := readDomains w ns ps fuel child bs
    let bind := fun (isList : Bool) (p : Surface.Pattern) (e : Surface.Expr) =>
      (show Option {t // DomainScope w ns ps (restriction isList p e :: bs) s t} from do
        let whole ← domainType w ns ps s fuel e
        let ⟨key, hk⟩ ← child s e.val whole
        let ⟨item, eq⟩ ← collectionItem isList key.val
        let ⟨v, hv⟩ ← projectInput w ns ps fuel s p item
        let ⟨t, ht⟩ ← next v
        return ⟨t, .bind (eq ▸ hk) hv ht⟩)
    match b with
    | .name x =>
      if free : Fresh ns s.names x.val then (next s).map fun t => ⟨t.val, .name free t.property⟩ else none
    | .list p e => bind true p e
    | .set p e => bind false p e

/-- An erased action type can determine an overloaded operand's *type*.
Read the key from that operand and specialize the original function.
Neither the operand nor the result takes a grouping hint from the block. -/
def doValue (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) (child : (e : Surface.ExprNode) → (a : Ty ps.length) →
      Option {k : TupleShape.Key a // Of w ns ps ls Γ δ e k}) (a : Ty ps.length) :
    Nat → (e : Surface.ExprNode) → Option {k : TupleShape.Key a // Of w ns ps ls Γ δ e k}
  | 0, _ => none
  | fuel+1, e =>
    let go := doValue w ns ps ls Γ δ child a fuel
    match e with
    | .paren t => (go t.val).map fun x => ⟨x.val, .paren x.property⟩
    | .block t => (go t.val).map fun x => ⟨x.val, .block x.property⟩
    | .typed t ty => child (.typed t ty) a <|> do
      let ⟨k, hk⟩ ← annotation ns ps fuel ty a
      let ⟨x, hx⟩ ← go t.val
      if eq : x = k then return ⟨k, .typed hk (eq ▸ hx)⟩ else none
    | .ite c t f => child (.ite c t f) a <|> do
      let ⟨x, h⟩ ← go t.val
      let ⟨y, g⟩ ← go f.val
      if eq : y = x then return ⟨x, .ite h (eq ▸ g)⟩ else none
    | .app f arg => child (.app f arg) a <|> do
      let u ← resolveExpr w.signatures ns fuel ls f
      let b ← argumentType Γ u.val a
      let ⟨k, hk⟩ ← child arg.val b
      let ⟨v, hv⟩ ← spine w ns ps ls Γ δ child a fuel f.val [k.val]
      return ⟨v, .app hv hk⟩
    | node => child node a

/-- An unsigned function can get its input grouping from a written
annotation or from destructuring syntax. A bare name cannot choose
between a flat tuple and a nested pair. Recheck every row at the key. -/
def armDomain (ns : Namespace) (ps : List String) :
    Nat → (a : Ty ps.length) → Surface.Pattern → Option (TupleShape.Key a)
  | 0, _, _ => none
  | fuel+1, a, p =>
    recover a <|> match p.val with
    | .typed _ t => (annotation ns ps fuel t a).map Subtype.val
    | .paren q | .alias q _ => armDomain ns ps fuel a q
    | .tuple qs => do
      let ts ← split qs.length a
      let ks ← (ts.zip qs).mapM fun (t, q) => (armDomain ns ps fuel t q).map Subtype.val
      keyAt a (TupleShape.tuple ks)
    | .list qs => do
      let .list b := a | none
      let k ← qs.findSome? (armDomain ns ps fuel b)
      keyAt a (.list k.val)
    | .vector qs => do
      let (b, _) ← vectorParts a
      let k ← qs.findSome? (armDomain ns ps fuel b)
      keyAt a (vec k.val qs.length)
    | .cons h t =>
      (do
        let .list b := a | none
        let k ← armDomain ns ps fuel b h
        keyAt a (.list k.val)) <|> armDomain ns ps fuel a t
    | _ => none

/-- Only a fresh parameter can get a domain proposal from a match
on that same spelling in its body. The rows still check at this key. -/
def matchedDomain (ns : Namespace) (ps : List String) (fuel : Nat) (a : Ty ps.length)
    (p : Surface.Pattern) (rhs : Surface.Expr) : Option (TupleShape.Key a) := do
  let (x, none) ← simple p | none
  guard (ns.constructorAt [x.val]).isNone
  let (src, rows) ← Pattern.Linker.matchBody? rhs
  let .ident ⟨y, []⟩ := src.val | none
  guard (x.val == y.val)
  rows.findSome? fun row => armDomain ns ps fuel a row.1

/-- Propose the carrier of a nested scrutinee or initializer. A
binder-free arm can offer its result type in the current scope. The
grouping reader must still justify the entire expression at that type. -/
def armCarrier (w : World) (ns : Namespace) (ps : List String) :
    Nat → (ls : List String) → Ctx ps.length ls.length → Surface.Expr → Option (Ty ps.length)
  | 0, _, _, _ => none
  | fuel+1, ls, ctx, e =>
    headType w ns ps ls ctx (fuel+1) e.val <|> parameterHint w ns (fuel+1) ls ctx e <|>
    match e.val with
    | .paren x | .block x => armCarrier w ns ps fuel ls ctx x
    | .app .. =>
      -- Qualified applications have implicit dictionary operands. Solve
      -- at the plain signatures in this scope. Only a closed carrier
      -- crosses this boundary. The reader checks grouping in `w`.
      parameterHint (w.claimSignatures ns) ns (fuel+1) ls ctx e
    | .cases (some _) rows => rows.findSome? fun (p, rhs) => do
      guard (armNames w ns ls p).isEmpty
      armCarrier w ns ps fuel ls ctx rhs
    | .lambda (p :: qs) rhs => do
      let (x, ann) ← simple p
      -- Recover only a determined carrier. The grouping reader below
      -- must independently justify every domain and the original result.
      let some ty := ann | inferredMono ctx (← matrixHint w ns ls (fuel+1) e)
      let a ← (lowerTypeIn ns ps fuel ty).toOption
      let body := curry qs rhs
      let b ← armCarrier w ns ps fuel (x.val :: ls) (ctx.push a.val) body <|> do
        inferredMono (ctx.push a.val) (← matrixHint w ns (x.val :: ls) fuel body)
      return .arr a.val b
    | _ => none

/-- Independent grouping at each body, including unreachable ones. -/
def ArmResults (w : World) (ns : Namespace) (ps : List String)
    (rows : List (Surface.Pattern × Surface.Expr)) (ss : Fin rows.length → DoScope ps.length)
    (k : Ty ps.length) : Prop :=
  ∀ i, Grouping w ns ps (ss i).names (ss i).ctx (ss i).keys (rows.get i).2.val k

/-- Use a hint, or let any body propose the shared result. Check every
body against it, even the proposing one. A later row can type an empty list. -/
def readArms (w : World) (ns : Namespace) (ps : List String) (s : DoScope ps.length)
    (fuel : Nat) {a : Ty ps.length} (k : TupleShape.Key a)
    (rows : List (Surface.Pattern × Surface.Expr)) (b : Ty ps.length) (hint : Option (TupleShape.Key b))
    (readBody : (v : DoScope ps.length) → (e : Surface.ExprNode) → Option (TupleShape.Key b) →
      Option {x : TupleShape.Key b // Of w ns ps v.names v.ctx v.keys e x}) :
    Option {x : TupleShape.Key b // ∃ ss, ArmScopes w ns ps s k.val rows ss ∧
      ArmResults w ns ps rows ss x.val} :=
  if ne : 0 < rows.length then do
    let arms ← (gather (α := fun i : Fin rows.length =>
        {v // Projected w ns ps (rows.get i).1 k.val (armNames w ns s.names (rows.get i).1) s v}) fun i => do
      let p := (rows.get i).1
      let keys ← Pattern.Linker.Keys.readWith true w ns ps (armBinder w ns s.names) fuel p (some k.val)
      let some v := project keys (armNames w ns s.names p) s | reject p.span "unknown arm scope"
      return v).toOption
    let ss := fun i => (arms i).val
    let body := fun i => readBody (ss i) (rows.get i).2.val
    let key ← hint <|> (List.finRange rows.length).findSome? fun i => (body i none).map Subtype.val
    let results ← (gather (α := fun i : Fin rows.length =>
        PLift (Of w ns ps (ss i).names (ss i).ctx (ss i).keys (rows.get i).2.val key)) fun i => do
      let some x := body i (some key) | reject (rows.get i).2.span "unknown match result grouping"
      if eq : x.val = key then return ⟨eq ▸ x.property⟩
      else reject (rows.get i).2.span "conflicting match result grouping").toOption
    return ⟨key, ss, ⟨ne, k.property.1, fun i => (arms i).property⟩, fun i => (results i).down⟩
  else none

/-- Each supplied value must instantiate its own declared selector at
one common record key. An update keeps the key of the preceding value. -/
def Supplied (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) (base : Option Surface.Expr) (fs : List (Surface.Path × Surface.Expr))
    (a : Ty ps.length) (ks : Fin fs.length → Ty ps.length) : Prop :=
  (∀ e ∈ base, Grouping w ns ps ls Γ δ e.val a) ∧
  ∀ i, Pattern.Linker.Keys.Selects ns (fs.get i).1 a (ks i) ∧
    Grouping w ns ps ls Γ δ (fs.get i).2.val (ks i)

/-- A field may determine an otherwise ambiguous parameter of the
record. All selectors and values are checked again at the proposal. -/
def recordCandidate {n} (ns : Namespace) (fs : List (Surface.Path × Surface.Expr)) (a : Ty n)
    (child : Surface.ExprNode → Ty n → Option (Ty n)) : Option (TupleShape.Key a) := do
  let .named c sz ts := a | none
  let inputs := fs.filterMap fun (p, e) => do
    let ⟨f, _⟩ ← ns.fieldBindingAt p a
    let .arr src dst := f.key.val | none
    let σ ← (arguments ⟨_, TupleShape.lower src⟩ a p.root.span).toOption
    let value ← child e.val ((TupleShape.lower dst).subst σ.val)
    if h : c.arity = f.scheme.arity then
      return fun (i : Fin c.arity) => argumentAt (i.cast h) dst value
    else none
  let params ← (gather fun i : Fin c.arity =>
    ((recover (ts i)).map Subtype.val <|> inputs.findSome? (· i)).elim
      (reject default "unknown grouping of record parameter") Except.ok).toOption
  keyAt a (.named c sz (rigidArgs params))

/-- Also used when the record head is clear but a fixed field is
ambiguous. A clear result alone cannot justify a supplied value. -/
def readRecord (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) (base : Option Surface.Expr) (fs : List (Surface.Path × Surface.Expr))
    (a : Ty ps.length) (hint : Option (TupleShape.Key a))
    (child : (t : Surface.ExprNode) → (b : Ty ps.length) → Option (TupleShape.Key b) →
      Option {x : TupleShape.Key b // Of w ns ps ls Γ δ t x}) :
    Option {v : TupleShape.Key a × (Fin fs.length → Ty ps.length) //
      Supplied w ns ps ls Γ δ base fs v.1.val v.2} := do
  let k ← hint <|> recover a <|> (base.bind fun e => (child e.val a none).map Subtype.val) <|>
    recordCandidate ns fs a fun t b => (child t b none).map fun x => x.val.val
  let check := fun (e : Surface.Expr) (key : Ty ps.length) => do
    let lower := TupleShape.lower key
    let candidate ← keyAt lower key
    let x ← child e.val lower (some candidate)
    if eq : x.val.val = key then
      some (⟨eq ▸ x.property⟩ : PLift (Grouping w ns ps ls Γ δ e.val key))
    else none
  let original ← (show Option (PLift (∀ e ∈ base, Grouping w ns ps ls Γ δ e.val k.val)) from
    match base with
    | none => some ⟨by simp⟩
    | some e => (check e k.val).map fun h => ⟨by simpa using h.down⟩)
  -- Looking up the last assignment must traverse each preceding slot at most once.
  let xs ← (Datatype.Source.collect (A := fun i : Fin fs.length =>
      {b // Pattern.Linker.Keys.Selects ns (fs.get i).1 k.val b ∧
        Grouping w ns ps ls Γ δ (fs.get i).2.val b}) fun i => do
    let f := fs.get i
    let some b := Pattern.Linker.Keys.selector ns f.1 k.val | reject f.1.root.span "unknown field grouping"
    let some v := check f.2 b.val | reject f.2.span "conflicting field grouping"
    return ⟨b.val, b.property, v.down⟩).toOption
  return ⟨(k, fun i => (xs i).val), original.down, fun i => (xs i).property⟩

def readExpected (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) : Nat → (e : Surface.ExprNode) → (a : Ty ps.length) → Option (TupleShape.Key a) →
    Option {x : TupleShape.Key a // Of w ns ps ls Γ δ e x}
  | 0, _, _, _ => none
  | fuel+1, e, a, hint =>
    if h : TupleShape.clear a then some ⟨TupleShape.ofClear a h, .clear h⟩ else
    let recur := readExpected w ns ps ls Γ δ fuel
    let go := fun t b => recur t b none
    match e with
    | .ident p =>
      match Datatype.Adapter.project ns ls (.ident p) with
      | some next => (recur next.val a hint).map fun x => ⟨x.val, .valuePath next.property x.property⟩
      | none => reference w ns ps ls Γ δ p a hint
    | .field e p =>
      match last : Datatype.Adapter.project ns ls (.field e p) with
      | some next => (recur next.val a hint).map fun x => ⟨x.val, .fieldPath next.property x.property⟩
      | none => do
        let t ← armCarrier w ns ps fuel ls Γ e
        let ⟨base, hb⟩ ← go e.val t
        let ⟨b, h⟩ ← Pattern.Linker.Keys.selector ns p base.val
        pack a b (Grouping.field (Datatype.Adapter.Projects.terminal last) hb h)
    | .paren t => (recur t.val a hint).map fun x => ⟨x.val, .paren x.property⟩
    | .block t => (recur t.val a hint).map fun x => ⟨x.val, .block x.property⟩
    | .typed e t => do
      let ⟨k, hk⟩ ← annotation ns ps fuel t a
      let ⟨x, hx⟩ ← recur e.val a (some k)
      if eq : x = k then return ⟨k, .typed hk (eq ▸ hx)⟩ else none
    | .record base fs => do
      let v ← readRecord w ns ps ls Γ δ base fs a hint recur
      return ⟨v.val.1, .record v.val.2 v.property.1 (fun i => (v.property.2 i).1) (fun i => (v.property.2 i).2)⟩
    | .vector [] => do
      let (b, _) ← vectorParts (← hint).val
      if valid : TupleShape.Valid b then pack a _ (Grouping.emptyVector valid) else none
    | .vector (x :: xs) => do
      let (b, _) ← vectorParts a
      let ⟨v, hv⟩ ← go x.val b
      let ks ← (gather (α := fun i : Fin xs.length => PLift (Of w ns ps ls Γ δ (xs.get i).val v))
        fun i => do
          let some t := go (xs.get i).val b | reject default "unknown vector element grouping"
          if eq : t.val = v then return ⟨eq ▸ t.property⟩
          else reject default "conflicting vector element grouping").toOption
      pack a _ (Grouping.vector (xs := x :: xs) (by simp) (Fin.cases hv fun i => (ks i).down))
    | .access x first last => do
      let n ← vectorWidth w ns ps ls Γ fuel x.val
      let b ← if last.isSome then (vectorParts a).map Prod.fst else some a
      let y ← go x.val (vec b n)
      let (elem, _) ← vectorParts y.val.val
      let ⟨lo, hl⟩ ← (closedSize first).toOption
      if same : y.val.val = vec elem n then
        have seen : Grouping w ns ps ls Γ δ x.val y.val.val := y.property
        have hy := same ▸ seen
        match (dependent := true) last with
        | none => if ok : lo < n then pack a _ (Grouping.index hy hl ok) else none
        | some last => do
          let ⟨hi, hh⟩ ← (closedSize last).toOption
          if ok : lo ≤ hi ∧ hi ≤ n then pack a _ (Grouping.slice hy hl hh ok.1 ok.2) else none
      else none
    | .list [] => do
      let .list b := a | none
      let item ← hint.bind (itemKey b)
      pack a _ (Grouping.nil item.property.1)
    | .list (h :: ts) => do
      let .list b := a | none
      let candidate := hint.bind (itemKey b)
      let ⟨x, hx⟩ ← recur h.val b candidate <|> do
        let item ← ts.findSome? fun t => (go t.val b).map Subtype.val
        recur h.val b (some item)
      let rest ← (gather (α := fun i : Fin ts.length => PLift (Of w ns ps ls Γ δ (ts.get i).val x))
        fun i => do
          let some y := recur (ts.get i).val b (some x) | reject default "unknown list element grouping"
          if eq : y.val = x then return ⟨eq ▸ y.property⟩
          else reject default "conflicting list element grouping").toOption
      pack a _ (Grouping.list hx fun i => (rest i).down)
    | .set es => do
      let ⟨b, _⟩ ← collectionItem false a
      let candidate := hint.bind fun k => do
        let ⟨item, _⟩ ← collectionItem false k.val
        keyAt (.list b) (.list item)
      let ⟨x, hx⟩ ← recur (.list es) (.list b) candidate
      let ⟨item, eq⟩ ← collectionItem true x.val
      have eq : x.val = .list item := eq
      pack a _ (Grouping.set (a := item) (eq ▸ hx))
    | .comprehension isList elem bs pred => do
      let ⟨b, _⟩ ← collectionItem isList a
      let child := fun (s : DoScope ps.length) => readExpected w ns ps s.names s.ctx s.keys fuel
      let ⟨s, hs⟩ ← readDomains w ns ps fuel (fun v e t => child v e t none)
        (domains ns ls isList elem bs) ⟨ls, Γ, δ⟩
      let candidate := hint.bind fun k => do
        let ⟨item, _⟩ ← collectionItem isList k.val
        keyAt b item
      let ⟨x, hx⟩ ← child s elem.val b candidate
      pack a _ (Grouping.comprehension (pred := pred) hs hx)
    | .tuple es =>
      if width : 2 ≤ es.length then do
        let ts ← split es.length a
        let slots := hint.bind fun k => parts k.val
        let xs ← (gather (α := fun i : Fin es.length => {y // Grouping w ns ps ls Γ δ (es.get i).val y})
          fun i => do
            let some b := ts[i.val]? | reject default "tuple arity mismatch"
            let item := slots.bind fun ks =>
              if ks.length == es.length then ks[i.val]?.bind (keyAt b) else none
            let some x := recur (es.get i).val b item | reject default "unknown tuple grouping"
            return ⟨x.val.val, x.property⟩).toOption
        let ks := fun i => (xs i).val
        pack a _ (Grouping.tuple ks width fun i => (xs i).property)
      else none
    | .app f arg => do
      if let some v := hint then
        if let some (u, _) := arrowProposal w ns ls fuel f.val none (some v.val) then
          let dom := TupleShape.lower u
          if let some fn := recur f.val (.arr dom a) (keyAt _ (.arr u v.val)) then
            if let some x := recur arg.val dom (keyAt dom u) then
              if fit : fn.val.val = .arr x.val.val v.val then
                have h : Grouping w ns ps ls Γ δ f.val fn.val.val := fn.property
                return ⟨v, .app (fit ▸ h) x.property⟩
      let some ty := headType w ns ps ls Γ fuel f.val
        | spine w ns ps ls Γ δ go a (fuel+1) (.app f arg) []
      let x ← go f.val ty
      have h : Grouping w ns ps ls Γ δ f.val x.val.val := x.property
      match key : x.val.val with
      | .arr u v => do
        let t ← go arg.val (TupleShape.lower u)
        have ht : Grouping w ns ps ls Γ δ arg.val t.val.val := t.property
        if agree : t.val.val = u then pack a v (Grouping.app (key ▸ h) (agree ▸ ht)) else none
      | _ => none
    | .cons h t => do
      -- Either operand might be empty. The scoped application must
      -- justify the candidate, including if the operator was rebound.
      let candidate := hint <|> do
        let .list b := a | none
        if let some k := go h.val b then return ← keyAt a (.list k.val.val)
        return (← go t.val a).val
      let k ← recur (operatorApp h ⟨h.span, "::"⟩ t) a candidate
      return ⟨k.val, .cons k.property⟩
    | .binop l op r => (go (operatorApp l op r) a).map fun x => ⟨x.val, .binop x.property⟩
    | .ite _ t f => do
      -- Either branch can specialize an empty collection in the other.
      -- Each result still needs a derivation at the same key.
      let (x, y) ← match recur t.val a hint with
        | some x => do pure (x, ← recur f.val a (some x.val))
        | none => do
          guard hint.isNone
          let y ← go f.val a
          pure (← recur t.val a (some y.val), y)
      if eq : y.val = x.val then return ⟨x.val, .ite x.property (eq ▸ y.property)⟩ else none
    | .cases (some src) rows => do
      let b ← armCarrier w ns ps fuel ls Γ src
      let item ← go src.val b
      let result ← readArms w ns ps ⟨ls, Γ, δ⟩ fuel item.val rows a hint
        fun s e => readExpected w ns ps s.names s.ctx s.keys fuel e a
      return ⟨result.val, by
        obtain ⟨ss, hs, hr⟩ := result.property
        exact Grouping.matchRows item.property hs hr⟩
    | .cases none rows => do
      let .arr b r := a | none
      let given := hint.bind fun x =>
        match x.val with | .arr u v => some (u, v) | _ => none
      let item ← given.bind (fun x => keyAt b x.1) <|> recover b <|>
        (rows.findSome? fun (p, rhs) => armDomain ns ps fuel b p <|> matchedDomain ns ps fuel b p rhs) <|>
        Demand.domain w ns ps ls δ fuel b rows
      let result ← readArms w ns ps ⟨ls, Γ, δ⟩ fuel item rows r (given.bind fun x => keyAt r x.2)
        fun s e => readExpected w ns ps s.names s.ctx s.keys fuel e r
      pack a (.arr item.val result.val.val) (by
        obtain ⟨ss, hs, hr⟩ := result.property
        exact Grouping.functionRows hs hr)
    | .letIn b rhs =>
      let row := localRow ns b
      (recur (.cases (some row.2) [(row.1, rhs)]) a hint).map fun k => ⟨k.val, .binding k.property⟩
    | .lambda (p :: qs) rhs =>
      (recur (.cases none [(p, curry qs rhs)]) a hint).map fun k => ⟨k.val, .parameter k.property⟩
    | .doBlock _ [] result =>
      -- The ordinary reader can specialize a polymorphic value or an
      -- empty list. Either route must supply evidence for the last node.
      let out := doValue w ns ps ls Γ δ go a fuel result.val <|>
        hint.bind fun k => recur result.val a (some k)
      out.map fun v => ⟨v.val, .doDone v.property⟩
    | .doBlock m ((p,e) :: bs) r =>
      let action : Option {z : Ty ps.length × Ty ps.length //
          Grouping w ns ps ls Γ δ e.val z.1 ∧ Payload ns m z.1 z.2} := do
        let b ← domainType w ns ps ⟨ls, Γ, δ⟩ fuel e <|> parameterHint w ns fuel ls Γ e <|> do
          let .app f arg := e.val | none
          let x ← headType w ns ps ls Γ fuel arg.val
          let u ← resolveExpr w.signatures ns fuel ls f
          appliedType Γ u.val x none
        let v ← doValue w ns ps ls Γ δ go b fuel e.val
        let k ← payload ns m v.val.val
        pure ⟨(v.val.val, k.val), v.property, k.property⟩
      match action with
      | none =>
        if free : ∀ x ∈ patternNames p, Fresh ns ls x then
          (recur (.doBlock m bs r) a hint).map fun v => ⟨v.val, .doFresh free v.property⟩
        else none
      | some ⟨(_, k), hv, hk⟩ => do
        let ⟨s, hs⟩ ← projectInput w ns ps fuel ⟨ls, Γ, δ⟩ p k
        let ⟨t, ht⟩ ← readExpected w ns ps s.names s.ctx s.keys fuel (.doBlock m bs r) a hint
        return ⟨t, .doBind hv hk hs ht⟩
    | _ => none
termination_by structural fuel => fuel

def readNode (w : World) (ns : Namespace) (ps ls : List String) (Γ : Ctx ps.length ls.length)
    (δ : Locals Γ) (fuel : Nat) (e : Surface.ExprNode) (a : Ty ps.length) :=
  readExpected w ns ps ls Γ δ fuel e a none

def read (fuel : Nat) : Reader w ns ps ls Γ (Of w ns ps ls Γ) :=
  fun δ e a _ => readNode w ns ps ls Γ δ fuel e a

/-- Grouping of the next argument of a checked function. -/
def operand {f a b} (fuel : Nat) (δ : Locals Γ) (fn : Checked w ns ps ls Γ f (.arr a b)) :
    Option (Ty ps.length) := do
  guard (!TupleShape.clear a)
  let k ← fn.shape (read fuel) δ
  let .arr u _ := k.val.val | none
  return u

/-- A polymorphic parameter may itself be an ambiguous tuple. Read
the operand first, then specialize the *original* grouped arrow. -/
def atOperand {f x a b} (fuel : Nat) (δ : Locals Γ)
    (_fn : Checked w ns ps ls Γ f (.arr a b)) (arg : Checked w ns ps ls Γ x a) :
    Option {v : TupleShape.Key b // ∃ u : TupleShape.Key a,
      Of w ns ps ls Γ δ x u ∧ Grouping w ns ps ls Γ δ f (.arr u.val v.val)} := do
  let ⟨u, hu⟩ ← arg.shape (read fuel) δ
  let child := readNode w ns ps ls Γ δ fuel
  if let some ⟨v, hv⟩ := spine w ns ps ls Γ δ child b fuel f [u.val] then
    return ⟨v, u, hu, hv⟩
  let v ← recover b
  let k ← keyAt (.arr a b) (.arr u.val v.val)
  let ⟨actual, hf⟩ ← readExpected w ns ps ls Γ δ fuel f (.arr a b) (some k)
  if eq : actual.val = .arr u.val v.val then
    have h : Grouping w ns ps ls Γ δ f actual.val := hf
    return ⟨v, u, hu, eq ▸ h⟩
  else none

/-- A parameter can carry grouping from its own annotation or the
enclosing arrow. Conflicting written groupings are an error. -/
def domainKey (ns : Namespace) (ps : List String) (fuel : Nat) (p : Surface.Pattern)
    (a : Ty ps.length) (expected : Option (Ty ps.length)) : Check (Option (TupleShape.Key a)) := do
  let ann := (simple p).bind Prod.snd
  let written := ann.bind fun t => (annotation ns ps fuel t a).map Subtype.val
  let given := expected.bind (keyAt a)
  if !TupleShape.clear a && ann.isSome && written.isNone then
    reject p.span "unknown tuple grouping on parameter"
  if let some k := written then
    if given.any (fun x => decide (k.val ≠ x.val)) then reject p.span "conflicting tuple grouping on parameter"
  return written <|> given

end Silmaril.Logic.Lem.Elaboration.Shape
