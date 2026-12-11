module

public import Silmaril.SSA.Sail.Defs

/-!
# Sail source typing for nonempty vectors

The March 2017 manual (§§4.1–4.4, 4.6) distinguishes numeric, order and
type arguments. Here each has its own grammar. Only numeric parameters vary.
See [the source guide](../../../../docs/projects/systems/sail/sail-source.md) for the
version boundary, constraints and relation to the pure LambdaSSA dialect.
-/

@[expose] public section

namespace Silmaril.Sail.Source

open Silmaril.Sail.BitVec (Width)

variable {k : Nat}

/-- Assignment to the numeric parameters, separate from the term context.
The manual's kind `Nat` includes signed arithmetic (§4.2.3, footnote 14). -/
abbrev Valuation (k : Nat) := Fin k → Int

/-- Well-scoped expressions of numeric kind. Term variables cannot occur here. -/
inductive NExp (k : Nat) where
  | lit (n : Int)
  | var (i : Fin k)
  | add (a b : NExp k)
  | sub (a b : NExp k)
  | mul (a b : NExp k)

def NExp.eval (ρ : Valuation k) : NExp k → Int
  | .lit n => n
  | .var i => ρ i
  | .add a b => a.eval ρ + b.eval ρ
  | .sub a b => a.eval ρ - b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Numeric assumptions of §4.2.4. Reverse the arguments of `le` for ≥. -/
inductive Constraint (k : Nat) where
  | eq (a b : NExp k)
  | le (a b : NExp k)
  | member (i : Fin k) (values : List Int)

def Constraint.Holds (ρ : Valuation k) : Constraint k → Prop
  | .eq a b => a.eval ρ = b.eval ρ
  | .le a b => a.eval ρ ≤ b.eval ρ
  | .member i values => ρ i ∈ values

instance (ρ : Valuation k) (c : Constraint k) : Decidable (c.Holds ρ) :=
  match c with
  | .eq _ _ => inferInstanceAs (Decidable (_ = _))
  | .le _ _ => inferInstanceAs (Decidable (_ ≤ _))
  | .member _ _ => inferInstanceAs (Decidable (_ ∈ _))

/-- Universal obligation. Checking a single assignment cannot discharge it. -/
def Entails (cs : List (Constraint k)) (P : Valuation k → Prop) : Prop :=
  ∀ ρ, (∀ c ∈ cs, c.Holds ρ) → P ρ

inductive Dir where
  | inc
  | dec
  deriving DecidableEq, Repr

/-- Source labels progress from `start` in direction `dir`. -/
structure Shape where
  start : Int
  width : Width
  dir : Dir
  deriving DecidableEq, Repr

def Shape.canonical (d : Dir) (w : Width) : Shape :=
  ⟨if d = .inc then 0 else (w.val : Int) - 1, w, d⟩

/-- Signed distance from the first element, in traversal order. -/
def Shape.offset (s : Shape) (i : Int) : Int :=
  match s.dir with
  | .inc => i - s.start
  | .dec => s.start - i

abbrev Shape.Contains (s : Shape) (i : Int) : Prop :=
  0 ≤ s.offset i ∧ s.offset i < (s.width.val : Int)

abbrev Shape.SliceOK (s : Shape) (i j : Int) : Prop :=
  s.Contains i ∧ s.offset i ≤ s.offset j ∧ s.Contains j

/-- Inclusive subrange preserving its first label. Requires `SliceOK` in typing. -/
def Shape.slice (s : Shape) (i j : Int) : Shape :=
  ⟨i, ⟨(s.offset j - s.offset i).toNat + 1, Nat.succ_pos _⟩, s.dir⟩

/-- Concatenation reindexes both inputs. Typing requires a common direction. -/
def Shape.concat (s t : Shape) : Shape :=
  .canonical s.dir ⟨s.width.val + t.width.val, Nat.add_pos_left s.width.property _⟩

/-- Resolved monotypes. `atom n` is the singleton integer type. -/
inductive Ty where
  | bit
  | bool
  | atom (n : Int)
  | vector (shape : Shape) (elem : Ty)
  deriving DecidableEq, Repr

def Ty.bits (d : Dir) (w : Width) : Ty :=
  .vector (.canonical d w) .bit

/-- Source type annotations, including arbitrary vector starts and nested types. -/
inductive TyExpr (k : Nat) where
  | bit
  | bool
  | atom (n : NExp k)
  | vector (start len : NExp k) (dir : Dir) (elem : TyExpr k)

def TyExpr.bits (d : Dir) (len : NExp k) : TyExpr k :=
  .vector (if d = .inc then .lit 0 else .sub len (.lit 1)) len d .bit

/-- Untyped term syntax with de Bruijn indices. Index operands are terms. -/
inductive Expr (k : Nat) where
  | var (i : Nat)
  | bit (b : Bool)
  | bool (b : Bool)
  | int (n : Int)
  | sizeof (n : NExp k)
  | singleton (d : Dir) (x : Expr k)
  | index (v i : Expr k)
  | slice (v i j : Expr k)
  | concat (x y : Expr k)
  | ascribe (x : Expr k) (t : TyExpr k)

/-! ## Declarative judgments -/

/-- Interpretation of source annotations. The integer length must equal a
positive width, even in nested element types. -/
inductive Resolves (ρ : Valuation k) : TyExpr k → Ty → Prop where
  | bit : Resolves ρ .bit .bit
  | bool : Resolves ρ .bool .bool
  | atom (n) : Resolves ρ (.atom n) (.atom (n.eval ρ))
  | vector {a t} (b n : NExp k) (d : Dir) (w : Width) :
      n.eval ρ = (w.val : Int) → Resolves ρ a t →
      Resolves ρ (.vector b n d a) (.vector ⟨b.eval ρ, w, d⟩ t)

/-- Exact typing at an assignment. No coercions or deferred side conditions. -/
inductive HasType (ρ : Valuation k) (Γ : List Ty) : Expr k → Ty → Prop where
  | var {i t} : DeBruijn.At Γ i t → HasType ρ Γ (.var i) t
  | bit (b) : HasType ρ Γ (.bit b) .bit
  | bool (b) : HasType ρ Γ (.bool b) .bool
  | int (n) : HasType ρ Γ (.int n) (.atom n)
  | sizeof (n) : HasType ρ Γ (.sizeof n) (.atom (n.eval ρ))
  | singleton {x t} (d) : HasType ρ Γ x t →
      HasType ρ Γ (.singleton d x) (.vector (.canonical d ⟨1, Nat.zero_lt_one⟩) t)
  | index {v i s t a} : HasType ρ Γ v (.vector s t) → HasType ρ Γ i (.atom a) →
      s.Contains a → HasType ρ Γ (.index v i) t
  | slice {v i j s t a b} : HasType ρ Γ v (.vector s t) →
      HasType ρ Γ i (.atom a) → HasType ρ Γ j (.atom b) → s.SliceOK a b →
      HasType ρ Γ (.slice v i j) (.vector (s.slice a b) t)
  | concat {x y s r t} : HasType ρ Γ x (.vector s t) → HasType ρ Γ y (.vector r t) →
      s.dir = r.dir → HasType ρ Γ (.concat x y) (.vector (s.concat r) t)
  | ascribe {x a t} : HasType ρ Γ x t → Resolves ρ a t → HasType ρ Γ (.ascribe x a) t

/-- Interpret every declared local, including unused ones. -/
inductive ResolvesCtx (ρ : Valuation k) : List (TyExpr k) → List Ty → Prop where
  | nil : ResolvesCtx ρ [] []
  | cons {a t Δ Γ} : Resolves ρ a t → ResolvesCtx ρ Δ Γ → ResolvesCtx ρ (a :: Δ) (t :: Γ)

/-- Both context and result annotations must be well-formed at this assignment. -/
def ChecksAt (ρ : Valuation k) (Δ : List (TyExpr k)) (e : Expr k) (a : TyExpr k) : Prop :=
  ∃ Γ t, ResolvesCtx ρ Δ Γ ∧ HasType ρ Γ e t ∧ Resolves ρ a t

/-- A proof obligation over all admissible instantiations. -/
def HasTypeUnder (cs : List (Constraint k)) (Δ : List (TyExpr k))
    (e : Expr k) (a : TyExpr k) : Prop :=
  Entails cs fun ρ => ChecksAt ρ Δ e a

/-! ## Decision at a supplied assignment -/

/-- Reject nonpositive widths. Subtraction in the input is signed. -/
def resolve (ρ : Valuation k) : TyExpr k → Option Ty
  | .bit => some .bit
  | .bool => some .bool
  | .atom n => some (.atom (n.eval ρ))
  | .vector b n d a =>
    let m := (n.eval ρ).toNat
    if h : 0 < m then
      (resolve ρ a).map (.vector ⟨b.eval ρ, ⟨m, h⟩, d⟩)
    else none

/-- Synthesize the unique resolved type, or reject. -/
def infer (ρ : Valuation k) (Γ : List Ty) : Expr k → Option Ty
  | .var i => Γ[i]?
  | .bit _ => some .bit
  | .bool _ => some .bool
  | .int n => some (.atom n)
  | .sizeof n => some (.atom (n.eval ρ))
  | .singleton d x => (infer ρ Γ x).map (.vector (.canonical d ⟨1, Nat.zero_lt_one⟩))
  | .index v i =>
    match infer ρ Γ v, infer ρ Γ i with
    | some (.vector s t), some (.atom a) => if s.Contains a then some t else none
    | _, _ => none
  | .slice v i j =>
    match infer ρ Γ v, infer ρ Γ i, infer ρ Γ j with
    | some (.vector s t), some (.atom a), some (.atom b) =>
      if s.SliceOK a b then some (.vector (s.slice a b) t) else none
    | _, _, _ => none
  | .concat x y =>
    match infer ρ Γ x, infer ρ Γ y with
    | some (.vector s t), some (.vector r u) =>
      if s.dir = r.dir ∧ t = u then some (.vector (s.concat r) t) else none
    | _, _ => none
  | .ascribe x a =>
    match infer ρ Γ x with
    | some t => if resolve ρ a = some t then some t else none
    | none => none

/-- Check against an expected source type. Two failures never count as equality. -/
def check (ρ : Valuation k) (Δ : List (TyExpr k)) (e : Expr k) (a : TyExpr k) : Bool :=
  match Δ.mapM (resolve ρ), resolve ρ a with
  | some Γ, some t => decide (infer ρ Γ e = some t)
  | _, _ => false

/-- Exhaust the instantiations of a single parameter restricted to a finite set. -/
def checkMembers (values : List Int) (Δ : List (TyExpr 1)) (e : Expr 1) (a : TyExpr 1) : Bool :=
  values.all fun n => check (fun _ => n) Δ e a

/-! ## Intrinsic syntax -/

/-- The constructors enforce operand sorts, width equations and bounds.
Ascriptions retain their source annotation for erasure. -/
inductive Typed (ρ : Valuation k) (Γ : List Ty) : Ty → Type where
  | var {t} (i : Nat) (h : DeBruijn.At Γ i t) : Typed ρ Γ t
  | bit (b : Bool) : Typed ρ Γ .bit
  | bool (b : Bool) : Typed ρ Γ .bool
  | int (n : Int) : Typed ρ Γ (.atom n)
  | sizeof (n : NExp k) : Typed ρ Γ (.atom (n.eval ρ))
  | singleton {t} (d : Dir) (x : Typed ρ Γ t) :
      Typed ρ Γ (.vector (.canonical d ⟨1, Nat.zero_lt_one⟩) t)
  | index {s t a} (v : Typed ρ Γ (.vector s t)) (i : Typed ρ Γ (.atom a))
      (h : s.Contains a) : Typed ρ Γ t
  | slice {s t a b} (v : Typed ρ Γ (.vector s t))
      (i : Typed ρ Γ (.atom a)) (j : Typed ρ Γ (.atom b)) (h : s.SliceOK a b) :
      Typed ρ Γ (.vector (s.slice a b) t)
  | concat {s r t} (x : Typed ρ Γ (.vector s t)) (y : Typed ρ Γ (.vector r t))
      (h : s.dir = r.dir) : Typed ρ Γ (.vector (s.concat r) t)
  | ascribe {t} (x : Typed ρ Γ t) (a : TyExpr k) (h : Resolves ρ a t) : Typed ρ Γ t

variable {ρ : Valuation k} {Γ : List Ty} {t u : Ty}

/-- Transport across equality of resolved types without a source coercion. -/
def Typed.cast (x : Typed ρ Γ t) (h : t = u) : Typed ρ Γ u := h ▸ x

def Typed.erase {t : Ty} : Typed ρ Γ t → Expr k
  | .var i _ => .var i
  | .bit b => .bit b
  | .bool b => .bool b
  | .int n => .int n
  | .sizeof n => .sizeof n
  | .singleton d x => .singleton d x.erase
  | .index v i _ => .index v.erase i.erase
  | .slice v i j _ => .slice v.erase i.erase j.erase
  | .concat x y _ => .concat x.erase y.erase
  | .ascribe x a _ => .ascribe x.erase a

end Silmaril.Sail.Source
