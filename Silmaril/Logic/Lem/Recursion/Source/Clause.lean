module

public import Silmaril.Logic.Lem.Elaboration.Layout.Defs
public import Silmaril.Logic.Lem.Recursion.Demand.Thms
public import Silmaril.Logic.Lem.Recursion.Thms

/-! # A recursive declaration at a Lem linker scope

The declarations share a namespace. Ordinary expression elaboration sees
their types before the implementation of any of the functions is installed.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion.Source

open Core
open Elaboration (Scope World Entry)

abbrev Binding := Surface.Binding Surface.Expr

def name (b : Binding) : String :=
  match b.head with
  | .function x _ => x.val
  | .value _ => ""

def index (s : Scope) (xs : List String) (key : Elaboration.Key) : Option (Fin xs.length) :=
  (List.finRange xs.length).find? fun i => s.key (xs.get i) == key

/-- Each fresh name has a preceding arrow signature in the group's
ordered parameter scope. The index check also excludes duplicate identities. -/
structure Member (w : World) (s : Scope) (xs : List String) (i : Fin xs.length) (ps : List String := []) where
  dom : Ty ps.length
  cod : Ty ps.length
  spec : s.pending.lookup (xs.get i) = some ⟨ps, .arr dom cod⟩
  fresh : w.lookup (s.key (xs.get i)) = none
  unbound : xs.get i ∉ s.defined ∧ xs.get i ∉ s.aliases
  slot : index s xs (s.key (xs.get i)) = some i
  visible : s.visible.values.lookup (xs.get i) = some (s.key (xs.get i))

structure Header (w : World) (s : Scope) (bs : List Binding) (ps : List String := []) where
  names : List String
  nonempty : names ≠ []
  covers : ∀ b ∈ bs, name b ∈ names
  member : ∀ i, Member w s names i ps

variable {ps : List String} {w : World} {s : Scope} {bs : List Binding}

namespace Header

variable (h : Header w s bs ps)

def sig : Signature ps.length h.names.length := ⟨fun i => (h.member i).dom, fun i => (h.member i).cod⟩

def bindings (i : Fin h.names.length) : List Binding :=
  bs.filter fun b => name b == h.names.get i

def symbol (i : Fin h.names.length) : Entry h.sig.fragment :=
  ⟨h.sig.scheme i, .fn i⟩

def entry (i : Fin h.names.length) : Entry (w.frag.sum h.sig.fragment) :=
  (h.symbol i).map Hom.right

def lookup (key : Elaboration.Key) : Option (Entry h.sig.fragment) :=
  (index s h.names key).map h.symbol

/-- Retain reservations during rank-one inference, but authorize no
external expression rules on a provisional recursive table. -/
def restricted (r : Elaboration.Rules) : Elaboration.Rules :=
  {target := r.target, reserved := r.reserved}

/-- Used only to typecheck expressions. Group values are replaced
after termination checking. -/
def provisional (w : World) (G : Fragment)
    (lookup : Elaboration.Key → Option (Entry (w.frag.sum G))) : World where
  frag := w.frag.sum G
  data := w.data.comp Hom.left
  lists := w.lists.comp Hom.left
  lookup := lookup
  model := fun [_] => w.model.sum (fun ty _ δ => (ty.body.denote δ).point)
  types := w.types
  runtime := @Model.sum w.types _ _ w.runtime (fun ty _ δ => (@Ty.denote _ w.types δ ty.body).point)
  rules := w.rules.map restricted
  dataLaw on := w.dataLaw (by simpa using on)
  listsLaw on := w.listsLaw (by simpa using on)
  basis r hr := by
    have eq : r.basis w.types = Elaboration.Basis.empty w.types := by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
      rfl
    rw [eq]
    let _ := w.types
    exact ⟨fun _ c => Empty.elim c, by funext _ c; exact Empty.elim c⟩

def declarations : World :=
  provisional w h.sig.fragment fun key => match h.lookup key with
    | some c => some (c.map Hom.right)
    | none => (w.lookup key).map (Entry.map Hom.left)

end Header

/-- Exhaustive splits or one whole-input variable for a helper. -/
inductive Pattern {n : Nat} : Ty n → Type where
  | bind {a : Ty n} (name : String) : Pattern a
  | zero : Pattern .nat
  | succ (x : String) : Pattern .nat
  | nil {a : Ty n} : Pattern (.list a)
  | cons {a : Ty n} (head tail : String) : Pattern (.list a)

namespace Pattern

inductive Reads (ns : Elaboration.Namespace) : {a : Ty ps.length} → Surface.PatternNode → Pattern a → Prop where
  | bind {p : Surface.Pattern} {x a} : Elaboration.DomainIn ns ps p x a → Reads ns p.val (.bind (a := a) x)
  | zero (text) : Reads ns (.lit (.num text 0)) .zero
  | succ (x) : Reads ns (.add x 1) (.succ x.val)
  | nil {a : Ty ps.length} : Reads ns (.list []) (.nil (a := a))
  | cons {a : Ty ps.length} {h t x y} : Elaboration.simple h = some (x, none) →
      Elaboration.simple t = some (y, none) → x.val ≠ y.val →
      Reads ns (.cons h t) (.cons (a := a) x.val y.val)
  | paren {a : Ty ps.length} {r : Pattern a} {p} : Reads ns p.val r → Reads ns (.paren p) r
  | typed {a : Ty ps.length} {r : Pattern a} {p ty} : Elaboration.TypeIn ns ps ty.val a →
      Reads ns p.val r → Reads ns (.typed p ty) r

variable {n : Nat} {a : Ty n}

def locals : Pattern a → List String
  | .zero | .nil => []
  | .bind x | .succ x => [x]
  | .cons x y => [y, x]

def ctx (p : Pattern a) : Ctx n p.locals.length :=
  match p with
  | .zero | .nil => Fin.elim0
  | .bind _ => one a
  | .succ _ => one .nat
  | .cons (a := t) .. => (one t).push (.list t)

def term (p : Pattern a) : Term builtins p.ctx a :=
  match p with
  | .bind _ => show Term builtins (one a) a from .var 0
  | .zero => (Data.numeral 0).map Hom.left
  | .succ _ => show Term builtins (one .nat) .nat from .app (Data.succ.map Hom.left) (.var 0)
  | .nil => (Lists.nil _).map Hom.right
  | .cons (a := t) .. =>
      show Term builtins ((one t).push (.list t)) (.list t) from
        .app (.app ((Lists.cons t).map Hom.right) (.var 1)) (.var 0)

def Head {a : Ty ps.length} (ns : Elaboration.Namespace) (b : Binding) (p : Pattern a) : Prop :=
  ∃ x arg, b.head = .function x [arg] ∧ Reads ns arg.val p

end Pattern

structure Expression (h : Header w s bs ps) (ls : List String) (Γ : Ctx ps.length ls.length)
    (e : Surface.ExprNode) (b : Ty ps.length) where
  rhs : Elaboration.Checked h.declarations s.visible ps ls Γ e b
  body : Body w.frag h.sig Γ b
  demand : Demand w.data h.sig rhs.term body

variable {a b : Ty ps.length}

/-- The original annotated RHS has a derivation in the ordinary linker.
The recursive body is a certified reification of exactly that Core term. -/
structure Row (h : Header w s bs ps) (src : Binding) (p : Pattern a) (b : Ty ps.length) where
  head : p.Head s.visible src
  binders : ∀ x ∈ p.locals, s.visible.constructorAt [x] = none
  rhs : Elaboration.Checked h.declarations s.visible ps p.locals p.ctx
    (Elaboration.annotate src.annotation src.body).val b
  body : Body w.frag h.sig p.ctx b
  demand : Demand w.data h.sig rhs.term body

def Row.clause {h : Header w s bs ps} {src : Binding} {p : Pattern a} (r : Row h src p b) :
    Clause w.frag h.sig a b :=
  ⟨_, p.ctx, p.term, r.body⟩

def Corresponds (h : Header w s bs ps) (src : Binding) (c : Clause w.frag h.sig a b) : Prop :=
  ∃ (p : Pattern a) (r : Row h src p b), r.clause = c

end Silmaril.Logic.Lem.Recursion.Source
