module

public import Silmaril.Logic.Lem.Reconstruction.Language.PatternMethods
public import Silmaril.Logic.Lem.Numeric.Source.Partial
public import Silmaril.Logic.Lem.Pattern.Source.Defs

/-! # Pattern binders before choosing carriers or computing coverage -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns
open Core Elaboration
open Pattern (Locals)
open Numeric.Vector (vec)
open Library

abbrev params (ps : List String) (sizes : List (String × Nat)) : Numeric.Source.Params :=
  ⟨ps, sizes.map Prod.fst⟩

def assignment (sizes : List (String × Nat)) : Numeric.Assignment (sizes.map Prod.fst).length :=
  fun i => (sizes.get (i.cast (List.length_map ..))).2

/-- Fixed names, including lengths, survive an ascription with holes. -/
def Annotation (ns : Namespace) (ps : List String) (sizes : List (String × Nat))
    (ty : Surface.Ty) (a : Ty ps.length) : Prop :=
  Elaboration.Annotation.Fits ns ps ty a ∨
    ∃ b, Numeric.Source.Ascribed ns (params ps sizes) ty b ∧ b.erase (assignment sizes) = a

variable {n : Nat}

/-- The value used for matching is independent of the spelling. -/
inductive Literal : Ty n → Type
  | bool (v : Bool) : Literal .bool
  | num (k : Scalar.Number) (v : Nat) : Literal k.ty
  | unit : Literal Scalar.unit
  | bit (v : Bool) : Literal Scalar.bit
  | char (v : UInt8) : Literal Scalar.char
  | str (bytes : List UInt8) : Literal Scalar.string

inductive Spells : Surface.Literal → {a : Ty n} → Literal a → Prop
  | bool (v) : Spells (.bool v) (.bool v)
  | num (k s v) : Spells (.num s v) (.num k v)
  | unit : Spells .unit .unit
  | bit (v) : Spells (.bit v) (.bit v)
  | char (s v) : v < 256 → Spells (.char s v) (.char v.toUInt8)
  | str (s v) : Spells (.str s v) (.str (Surface.Literal.stringBytes v))

inductive Signed
  | int | integer

def Signed.ty : Signed → Ty n
  | .int => Scalar.int
  | .integer => Scalar.integer

/-- A primitive observation records the canonical key or exact position. -/
inductive Part : Ty n → Ty n → Type
  | literal {a} (v : Literal a) : Part a a
  | number {notes ns a} (f : Number.Methods notes ns a) (v : Nat) : Part a a
  | atLeast {notes ns a} (f : Number.Methods notes ns a) (v : Nat) : Part a .bool
  | difference {notes ns a} (f : Number.Methods notes ns a) (v : Nat) : Part a a
  | offset (v : Nat) : Part .nat .nat
  | naturalOffset (v : Nat) : Part Scalar.natural Scalar.natural
  | guard (k : Signed) (v : Nat) : Part k.ty .bool
  | subtract (k : Signed) (v : Nat) : Part k.ty k.ty
  | constant (k : Key) (a) : Part a a
  | ctor (k : Key) (a b) : Part a b
  | field (k : Key) (a b) : Part a b
  | fst (a b) : Part (.prod a b) a
  | snd (a b) : Part (.prod a b) b
  | nil (a) : Part (.list a) (.list a)
  | cons (a) : Part (.list a) (.prod a (.list a))
  | index (a w) (i : Fin w) : Part (vec a w) a
  | slice (a w start count) (h : start + count ≤ w) : Part (vec a w) (vec a count)

/-- Like `Pattern.Pat`, but records source projections in place of tests,
selectors and proofs that they implement the projections. -/
inductive Tree : Ty n → Type
  | wild {a} : Tree a
  | bind {a} (x : String) : Tree a
  | via {a b} (part : Part a b) (pat : Tree b) : Tree a
  | both {a} (p q : Tree a) : Tree a

namespace Tree
variable {a b : Ty n}

def scope : {a : Ty n} → Tree a → Locals n → Locals n
  | _, .wild, l => l
  | a, .bind x, l => (x, a) :: l
  | _, .via _ p, l => p.scope l
  | _, .both p q, l => q.scope (p.scope l)

def pair (p : Tree a) (q : Tree b) : Tree (.prod a b) :=
  .both (.via (.fst a b) p) (.via (.snd a b) q)

def cons (p : Tree a) (q : Tree (.list a)) : Tree (.list a) :=
  .via (.cons a) (pair p q)

/-- At zero the guarded numeric resolver binds even a negative input. -/
def guarded (k : Signed) (v : Nat) (x : String) : Tree (k.ty : Ty n) :=
  if v = 0 then .bind x else
    .both (.via (.guard k v) (.via (.literal (.bool true)) .wild)) (.via (.subtract k v) (.bind x))

def shifted {notes ns} (f : Number.Methods notes ns a) (v : Nat) (x : String) : Tree a :=
  if v = 0 then .bind x else
    .both (.via (.atLeast f v) (.via (.literal (.bool true)) .wild)) (.via (.difference f v) (.bind x))

def packed : {k : Nat} → (ts : Ctx n (k+1)) → (∀ i, Tree (ts i)) → Tree (Pattern.Expression.packed ts)
  | 0, _, pats => pats 0
  | _+1, ts, pats => pair (pats 0) (packed (Fin.tail ts) (Fin.tail pats))

def fields {m} (ks : Fin m → Key) (ts : Ctx n m) (pats : ∀ i, Tree (ts i)) : Tree a :=
  (List.ofFn fun i => via (.field (ks i) a (ts i)) (pats i)).foldr both .wild

def vector {w} (pats : Fin w → Tree a) : Tree (vec a w) :=
  (List.ofFn fun i => via (.index a w i) (pats i)).foldr both .wild

end Tree

/-- Specialize a *preceding* constructor. The saturated result must be
nominal, so a polymorphic arrow cannot be mistaken for a nullary head. -/
def Constructor (ns : Namespace) (values : List (Key × Scheme)) (p : Surface.Path) (k : Key)
    (args : List (Ty n)) (a : Ty n) : Prop :=
  ns.constructorAt (components p) = some k ∧ (∃ c ws ts, a = .named c ws ts) ∧
  ∃ scheme : Scheme,
    (values.lookup k = some scheme ∨ values.lookup k = none ∧
      ∃ m b f, ns.ContainsModule (components p).dropLast m ∧
        m.symbols.indexedConstructors.lookup k = some b ∧ b.At a f ∧ f.scheme = scheme) ∧
    ∃ τ, scheme.body.subst τ = args.foldr Ty.arr a

def Selector (ns : Namespace) (p : Surface.Path) (k : Key) (a b : Ty n) : Prop :=
  ns.fieldAt (components p) = some k ∧
  ∃ f, ns.HasSelectorAt p a f ∧ ∃ τ, f.scheme.body.subst τ = .arr a b

/-- A local shadows a bare constructor. An unapplied non-nullary head
can introduce a binder. Failure to specialize a nullary head cannot. -/
def Binder (ns : Namespace) (values : List (Key × Scheme)) (outer : List String) (x : Surface.Name) : Prop :=
  x.val ∈ outer ∨ ns.constructorAt [x.val] = none ∨
    ∃ (k : Key) (a b : Ty 0) (args : List (Ty 0)), Constructor ns values ⟨x, []⟩ k (b :: args) a

section
variable (notes : Notes)

/-- Read the same outer scope at each sibling. Only the continuation
receives the accumulated bindings. -/
inductive ReadsAt (ns : Namespace) (values : List (Key × Scheme)) (ps : List String)
    (sizes : List (String × Nat)) (outer : List String) :
    Surface.Pattern → {a : Ty ps.length} → Tree a → Prop
  | wild {s a} : ReadsAt ns values ps sizes outer ⟨s, .wild⟩ (.wild (a := a))
  | bind {s x a} : Binder ns values outer x → ReadsAt ns values ps sizes outer ⟨s, .app ⟨x, []⟩ []⟩ (.bind (a := a) x.val)
  | paren {s p a} {t : Tree a} : ReadsAt ns values ps sizes outer p t → ReadsAt ns values ps sizes outer ⟨s, .paren p⟩ t
  | typed {s p ty a} {t : Tree a} : Annotation ns ps sizes ty a → Pattern.Resolver.agreesOnTuples p ty →
      ReadsAt ns values ps sizes outer p t → ReadsAt ns values ps sizes outer ⟨s, .typed p ty⟩ t
  | alias {s p x a} {t : Tree a} : ReadsAt ns values ps sizes outer p t →
      ReadsAt ns values ps sizes outer ⟨s, .alias p x⟩ (.both t (.bind x.val))
  | number {s raw v a} (f : Number.Methods notes ns a) :
      ReadsAt ns values ps sizes outer ⟨s, .lit (.num raw v)⟩ (.via (.number f v) .wild)
  | shifted {s x v a} (f : Number.Methods notes ns a) :
      ReadsAt ns values ps sizes outer ⟨s, .add x v⟩ (.shifted f v x.val)
  | offset {s x v} : ReadsAt ns values ps sizes outer ⟨s, .add x v⟩ (.via (.offset v) (.bind x.val))
  | naturalOffset {s x v} :
      ReadsAt ns values ps sizes outer ⟨s, .add x v⟩ (.via (.naturalOffset v) (.bind x.val))
  | signedOffset {s x v} (k : Signed) : ReadsAt ns values ps sizes outer ⟨s, .add x v⟩ (.guarded k v x.val)
  | literal {s x a} {v : Literal a} : Spells x v → ReadsAt ns values ps sizes outer ⟨s, .lit x⟩ (.via (.literal v) .wild)
  | constant {s p k a} : (p.rest = [] → p.root.val ∉ outer) → Constructor ns values p k [] a →
      ReadsAt ns values ps sizes outer ⟨s, .app p []⟩ (.via (.constant k a) .wild)
  | ctor {s p k a u us} (ts : Ctx ps.length (us.length+1)) (pats : ∀ i, Tree (ts i)) :
      (p.rest = [] → p.root.val ∉ outer) → Constructor ns values p k (List.ofFn ts) a →
      (∀ i, ReadsAt ns values ps sizes outer ((u :: us).get i) (pats i)) →
      ReadsAt ns values ps sizes outer ⟨s, .app p (u :: us)⟩ (.via (.ctor k a _) (.packed ts pats))
  | tuple {s u us} (ts : Ctx ps.length (us.length+1)) (pats : ∀ i, Tree (ts i)) : us ≠ [] →
      (∀ i, ReadsAt ns values ps sizes outer ((u :: us).get i) (pats i)) →
      ReadsAt ns values ps sizes outer ⟨s, .tuple (u :: us)⟩ (.packed ts pats)
  | cons {s u v a} {h : Tree a} {t : Tree (.list a)} :
      ReadsAt ns values ps sizes outer u h → ReadsAt ns values ps sizes outer v t →
      ReadsAt ns values ps sizes outer ⟨s, .cons u v⟩ (.cons h t)
  | list {s us a} (pats : Fin us.length → Tree a) :
      (∀ i, ReadsAt ns values ps sizes outer (us.get i) (pats i)) →
      ReadsAt ns values ps sizes outer ⟨s, .list us⟩ ((List.ofFn pats).foldr Tree.cons (.via (.nil a) .wild))
  | record {s fs a} (ks : Fin fs.length → Key) (ts : Ctx ps.length fs.length) (pats : ∀ i, Tree (ts i)) :
      fs ≠ [] → (List.ofFn ks).Nodup → (∀ i, Selector ns (fs.get i).1 (ks i) a (ts i)) →
      (∀ i, ReadsAt ns values ps sizes outer (fs.get i).2 (pats i)) →
      ReadsAt ns values ps sizes outer ⟨s, .record fs⟩ (.fields (a := a) ks ts pats)
  | vector {s us a} (pats : Fin us.length → Tree a) :
      (∀ i, ReadsAt ns values ps sizes outer (us.get i) (pats i)) →
      ReadsAt ns values ps sizes outer ⟨s, .vector us⟩ (.vector pats)
  | segments {s us a w} (starts : Fin (us.length+1) → Nat) (ws : Fin us.length → Nat)
      (fits : ∀ i, starts i.castSucc + ws i ≤ w) (pats : ∀ i, Tree (vec a (ws i))) :
      starts 0 = 0 → (∀ i, starts i.castSucc + ws i = starts i.succ) → starts (Fin.last _) = w →
      (∀ i, ReadsAt ns values ps sizes outer (us.get i) (pats i)) →
      ReadsAt ns values ps sizes outer ⟨s, .vectorConcat us⟩
        ((List.ofFn fun i => Tree.via (.slice a w _ _ (fits i)) (pats i)).foldr Tree.both .wild)

end

/-- Use only preceding registrations. A standalone pattern has none
unless its caller supplies a class inventory. -/
abbrev Reads (ns : Namespace) (values : List (Key × Scheme)) (ps : List String)
    (sizes : List (String × Nat)) (outer : List String) (p : Surface.Pattern) {a : Ty ps.length}
    (t : Tree a) (notes : Notes := []) : Prop := ReadsAt notes ns values ps sizes outer p t

namespace Reads
export ReadsAt (wild bind paren typed «alias» number shifted offset naturalOffset signedOffset literal
  constant ctor tuple cons list record vector segments)
end Reads

structure Binds (ns : Namespace) (ps : List String) (sizes : List (String × Nat))
    (p : Surface.Pattern) (a : Ty ps.length) (bound : Locals ps.length) (outer : List String := [])
    (values : List (Key × Scheme) := []) (notes : Notes := []) where
  tree : Tree a
  reads : Reads ns values ps sizes outer p tree notes
  scope (l) : tree.scope l = bound ++ l
  linear : (bound.map Prod.fst).Nodup

variable {ns : Namespace} {ps outer : List String} {sizes : List (String × Nat)} {s : Surface.Span}
  {values : List (Key × Scheme)} {notes : Notes}

def Binds.wild {a} : Binds ns ps sizes ⟨s, .wild⟩ a [] outer values notes :=
  ⟨.wild, .wild, fun _ => rfl, .nil⟩

def Binds.name {a x} (h : Binder ns values outer x) :
    Binds ns ps sizes ⟨s, .app ⟨x, []⟩ []⟩ a [(x.val, a)] outer values notes :=
  ⟨.bind x.val, .bind h, fun _ => rfl, by simp⟩

open Pattern.Expression (Rows packed)
open Pattern.Source (atScope)

structure Arms (ns : Namespace) (ps : List String) (sizes : List (String × Nat))
    (l : Locals ps.length) (a : Ty ps.length) (rows : Rows) (values : List (Key × Scheme) := []) (notes : Notes := []) where
  bound : Fin rows.length → Locals ps.length
  pat (i) : Binds ns ps sizes (rows.get i).1 a (bound i) (l.map Prod.fst) values notes
  arities : Pattern.TupleArity.Consistent rows.arities
  nonempty : rows ≠ []

abbrev Arms.sites {l a rows} (A : Arms ns ps sizes l a rows values notes) (r : Ty ps.length) (i : Fin rows.length) :=
  atScope (A.bound i ++ l) (rows.get i).2 r

def localBinding (ns : Namespace) (b : Surface.Binding Surface.Expr) :=
  Pattern.Expression.localBindingWith (fun id => (ns.constructorAt (components id)).isSome) b

inductive Input (ns : Namespace) : Surface.ExprNode → Surface.Expr → Rows → Prop
  | cases (u rows) : Input ns (.cases (some u) rows) u rows
  | letIn (b e) : Input ns (.letIn b e) (localBinding ns b).2 [((localBinding ns b).1, e)]

inductive Form (ns : Namespace) (ps : List String) (sizes : List (String × Nat))
    (values : List (Key × Scheme) := []) (notes : Notes := []) : Expression.Forms ps
  | input {ls Γ e src rows l a r} (s : Pattern.Linker.SameScope l ls Γ)
      (h : Input ns e src rows) (A : Arms ns ps sizes l a rows values notes) :
      Form ns ps sizes values notes ⟨ls, Γ, e, r⟩ (Fin.cons (atScope l src a) (A.sites r))
  | function {ls Γ e k rows l r} (s : Pattern.Linker.SameScope l ls Γ) (ts : Ctx ps.length (k+1))
      (h : Pattern.Linker.Parameters e (k+1) rows) (A : Arms ns ps sizes l (packed ts) rows values notes) :
      Form ns ps sizes values notes ⟨ls, Γ, e, Ty.arrows ts r⟩ (A.sites r)

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns
