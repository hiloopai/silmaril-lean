module

public import Silmaril.Logic.Lem.Reconstruction.Language.Pattern

/-! # First-match interpretation of source patterns -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Patterns
open Core Library
open Elaboration (Key Namespace)
open Pattern (Locals)
open Numeric.Vector (vec)

variable {D : TypeModel} {n : Nat}

/-- The interpreting algebra supplies introductions and projections, not
arbitrary pattern tests. Only observations occurring in the tree need laws. -/
structure Ops (δ : TyEnv n) where
  unit : @Val _ D δ Scalar.unit
  bit : Bool → Val δ Scalar.bit
  char : UInt8 → Val δ Scalar.char
  string : List UInt8 → Val δ Scalar.string
  numeral : Nat → Val δ Scalar.numeral
  factories : @Model D Number.names := fun s _ δ => (s.body.denote δ).point
  natural : Nat → Val δ Scalar.natural
  int : Int → Val δ Scalar.int
  integer : Int → Val δ Scalar.integer
  constant : Key → (a : Ty n) → Val δ a
  make : Key → (a b : Ty n) → Val δ b → Val δ a
  field : Key → (a b : Ty n) → Val δ a → Val δ b
  vector : (a : Ty n) → (w : Nat) → (Fin w → Val δ a) → Val δ (vec a w)
  get : (a : Ty n) → (w : Nat) → Val δ (vec a w) → Fin w → Val δ a

variable {δ : TyEnv n} (ops : @Ops D n δ)

def Ops.slice (a : Ty n) (w start count : Nat) (fits : start + count ≤ w) (x : Val δ (vec a w)) :
    Val δ (vec a count) :=
  ops.vector a count (fun i => ops.get a w x (Pattern.sliceIndex start count fits i))

def Signed.value : (k : Signed) → Int → Val δ k.ty
  | .int => ops.int
  | .integer => ops.integer

def Literal.value : {a : Ty n} → Literal a → Val δ a
  | _, .bool b => b
  | _, .num .nat v => v
  | _, .num .natural v => ops.natural v
  | _, .num .int v => ops.int v
  | _, .num .integer v => ops.integer v
  | _, .unit => ops.unit
  | _, .bit v => ops.bit v
  | _, .char v => ops.char v
  | _, .str bs => ops.string bs

def Number.Methods.threshold {notes ns} {a : Ty n} (u : Number.Methods notes ns a)
    (v : Nat) : Val δ a :=
  u.convert.value ops.factories δ (ops.numeral v)

def Part.rel : {a b : Ty n} → Part a b → Val δ a → Val δ b → Prop
  | _, _, .literal v, x, y => x = v.value ops ∧ x = y
  | _, _, .number f k, x, y => x = f.threshold ops k ∧ x = y
  | _, _, .atLeast f k, x, y => f.le.value ops.factories δ (f.threshold ops k) x = y
  | _, _, .difference f k, x, y => f.sub.value ops.factories δ x (f.threshold ops k) = y
  | _, _, .offset k, x, y => x = Nat.add y k
  | _, _, .naturalOffset k, x, y => ∃ i, x = ops.natural (i+k) ∧ y = ops.natural i
  | _, _, .guard k v, x, y => ∃ i, x = k.value ops i ∧ y = decide ((v : Int) ≤ i)
  | _, _, .subtract k v, x, y => ∃ i, x = k.value ops i ∧ y = k.value ops (i-v)
  | _, _, .constant k a, x, y => x = ops.constant k a ∧ x = y
  | _, _, .ctor k a b, x, y => x = ops.make k a b y
  | _, _, .field k a b, x, y => ops.field k a b x = y
  | _, _, .fst .., x, y => x.1 = y
  | _, _, .snd .., x, y => x.2 = y
  | _, _, .nil _, x, y => x = [] ∧ x = y
  | _, _, .cons _, x, y => x = y.1 :: y.2
  | _, _, .index a w i, x, y => ops.get a w x i = y
  | _, _, .slice a w i k h, x, y => ops.slice a w i k h x = y

/-- Conjunction threads the bindings from left to right. -/
def Tree.Matches : {a : Ty n} → (p : Tree a) → Val δ a →
    (l : Locals n) → Env δ l.ctx → Env δ (p.scope l).ctx → Prop
  | _, .wild, _, _, ρ, σ => ρ = σ
  | _, .bind _, x, _, ρ, σ => ρ.push x = σ
  | _, .via part p, x, l, ρ, σ => ∃ y, part.rel ops x y ∧ p.Matches y l ρ σ
  | _, .both p q, x, l, ρ, σ =>
    ∃ τ, p.Matches x l ρ τ ∧ q.Matches x (p.scope l) τ σ

/-- An introduction may have no inverse. On a realized pattern a
successful match has a unique environment. -/
noncomputable def Tree.match? {a : Ty n} (p : Tree a) (x : Val δ a) (l : Locals n) (ρ : Env δ l.ctx) :
    Option (Env δ (p.scope l).ctx) :=
  open Classical in
  match p with
  | .wild => some ρ
  | .bind _ => some (ρ.push x)
  | t => if h : ∃ σ, t.Matches ops x l ρ σ then some h.choose else none

variable {ns : Namespace} {ps outer : List String} {sizes : List (String × Nat)}
  {values : List (Key × Scheme)} {notes : Notes} {p : Surface.Pattern} {a r : Ty ps.length} {l bound : Locals ps.length} {rows : Pattern.Expression.Rows}

noncomputable def Binds.match? (b : Binds ns ps sizes p a bound outer values notes) {δ : TyEnv ps.length}
    (ops : @Ops D _ δ) (x : Val δ a) (l : Locals ps.length) (ρ : Env δ l.ctx) :
    Option (Env δ (bound ++ l).ctx) :=
  b.scope l ▸ b.tree.match? ops x l ρ

open Pattern.Linker (scope)
open Pattern.Source (toScope)

variable {δ : TyEnv ps.length} (A : Arms ns ps sizes l a rows values notes)

def Arms.Priority (ops : @Ops D _ δ) (ρ : Env δ l.ctx) (x : Val δ a)
    (i : Fin rows.length) (σ : Env δ (A.bound i ++ l).ctx) : Prop :=
  (A.pat i).match? ops x l ρ = some σ ∧ ∀ j < i, ¬ ∃ τ, (A.pat j).match? ops x l ρ = some τ

noncomputable def Arms.select (ops : @Ops D _ δ) (rhs : ∀ i, (A.sites r i).Value δ)
    (ρ : Env δ l.ctx) (x : Val δ a) (miss : Val δ r) : Val δ r :=
  open Classical in
  if h : ∃ i σ, A.Priority ops ρ x i σ then
    rhs h.choose (toScope (scope _).property δ h.choose_spec.choose)
  else miss

noncomputable def meaning (ops : @Ops D _ δ) : Expression.Handler (Form ns ps sizes values notes) (Expression.Site.Value δ)
  | _, _, _, .input (r := r) s _ arms, children, ρ =>
    let env := s.env δ ρ
    let x := children 0 (toScope (scope _).property δ env)
    arms.select ops (fun i => children i.succ) env x (r.denote δ).point
  | _, _, _, .function (r := r) s ts _ arms, children, ρ =>
    Curried.curry δ ts r fun xs =>
      arms.select ops children (s.env δ ρ) (Pattern.Expression.pack δ ts xs) (r.denote δ).point

end Silmaril.Logic.Lem.Reconstruction.Language.Patterns
