module

public import Silmaril.Logic.Lem.Classes.Grouping.Defs
public import Silmaril.Logic.Lem.Surface.Defs

/-! # Witnesses of source grouping at an overloaded argument -/

@[expose] public section
namespace Silmaril.Logic.Lem.Classes.Grouping
open Core

variable {n : Nat}

mutual

/-- A search key and its Core carrier. A flat tuple consumes exactly
its own number of components. The final component may itself be a tuple. -/
inductive Marks : Surface.ExprNode → Ty n → Ty n → Prop where
  | clear {e a} : Grouping.clear a → Marks e a a
  | paren {e a b} : ¬Grouping.clear a → Marks e.val a b → Marks (.paren e) a b
  | block {e a b} : ¬Grouping.clear a → Marks e.val a b → Marks (.block e) a b
  | tuple {x y es a bs} : ¬Grouping.clear a → Pieces (x :: y :: es) a bs → Marks (.tuple (x :: y :: es)) a (Grouping.tuple bs)
  | list {x xs a b} : ¬Grouping.clear (.list a) → (∀ e ∈ x :: xs, Marks e.val a b) → Marks (.list (x :: xs)) (.list a) (.list b)

inductive Pieces : List Surface.Expr → Ty n → List (Ty n) → Prop where
  | last {e a b} : Marks e.val a b → Pieces [e] a [b]
  | more {e f es a b t ts} : Marks e.val a b → Pieces (f :: es) t ts → Pieces (e :: f :: es) (.prod a t) (b :: ts)

end

abbrev Reader (n : Nat) := (e : Surface.ExprNode) → (a : Ty n) → Option {b // Marks e a b}

def pieces (go : Reader n) : (es : List Surface.Expr) → (a : Ty n) → Option {bs // Pieces es a bs}
  | [e], a => do
    let ⟨b, hb⟩ ← go e.val a
    return ⟨[b], .last hb⟩
  | e :: f :: es, .prod a t => do
    let ⟨b, hb⟩ ← go e.val a
    let ⟨bs, hs⟩ ← pieces go (f :: es) t
    return ⟨b :: bs, .more hb hs⟩
  | _, _ => none

def agree (go : Reader n) (a b : Ty n) :
    (es : List Surface.Expr) → Option (PLift (∀ e ∈ es, Marks e.val a b))
  | [] => some ⟨by simp⟩
  | x :: xs => do
    let ⟨c, hc⟩ ← go x.val a
    if h : c = b then
      let ⟨rest⟩ ← agree go a b xs
      return ⟨List.forall_mem_cons.mpr ⟨h ▸ hc, rest⟩⟩
    else none

def read : Nat → Reader n
  | 0, _, _ => none
  | k+1, e, a =>
    if clearA : clear a then some ⟨a, .clear clearA⟩
    else match e, a with
      | .paren e, a => (read k e.val a).map fun b => ⟨b.val, .paren clearA b.property⟩
      | .block e, a => (read k e.val a).map fun b => ⟨b.val, .block clearA b.property⟩
      | .tuple (x :: y :: es), a => do
        let bs ← pieces (read k) (x :: y :: es) a
        return ⟨tuple bs.val, .tuple clearA bs.property⟩
      | .list (x :: xs), .list a => do
        let ⟨b, h⟩ ← read k x.val a
        let ⟨ok⟩ ← agree (read k) a b xs
        return ⟨.list b, .list clearA (List.forall_mem_cons.mpr ⟨h, ok⟩)⟩
      | _, _ => none

/-- The argument positions at which the declared domain is exactly
the constrained parameter. Never use a coincidentally equal Core type. -/
def positions {m} (i : Fin m) (s : Ty m) (args : List Surface.Expr) : List Surface.Expr :=
  go s args []
where
  /-- A use under another constructor or in a remaining domain
  could contradict an earlier witness. Discard all witnesses then. -/
  go : Ty m → List Surface.Expr → List Surface.Expr → List Surface.Expr
    | .arr a b, x :: xs, acc =>
      if a = .param i then go b xs (x :: acc)
      else if i.val ∈ parameters ⟨m, a⟩ then [] else go b xs acc
    | .arr a b, [], acc => if i.val ∈ parameters ⟨m, a⟩ then [] else go b [] acc
    | _, _, acc => acc.reverse

def Observed (es : List Surface.Expr) (a b : Ty n) : Prop :=
  (clear a ∧ a = b) ∨ (¬clear a ∧ es ≠ [] ∧ ∀ e ∈ es, Marks e.val a b)

def observe (fuel : Nat) (es : List Surface.Expr) (a : Ty n) : Option {b // Observed es a b} :=
  if h : clear a then some ⟨a, .inl ⟨h, rfl⟩⟩
  else match es with
    | [] => none
    | e :: xs => do
      let ⟨b, hb⟩ ← read fuel e.val a
      let ⟨rest⟩ ← agree (read fuel) a b xs
      return ⟨b, .inr ⟨h, by simp, List.forall_mem_cons.mpr ⟨hb, rest⟩⟩⟩

end Silmaril.Logic.Lem.Classes.Grouping
