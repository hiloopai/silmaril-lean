module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Defs
public import Silmaril.Logic.Lem.Datatype.Indexed.Defs

/-! # Assignments along positive recursive edges -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
open Core
variable {H : Header}

abbrev At (H : Header) := Sizes H.lengths × TyEnv H.params

/-- At a member the only possible indexed label is a child, with
external type arguments and symbolic widths. -/
abbrev Edge (i : H.Index) := Indexed.Label H.head (H.head i) (.member i)

def Edge.next (D : TypeModel) (q : At H) {i : H.Index} : Edge i → At H
  | .child _ ws ts => (Indexed.Label.child (heads := H.head) (p := H.head i) i ws ts).context D q

def Route : Field H → Type
  | .atom _ => Unit
  | .member i => Edge i
  | .prod x y => Route x × Route y
  | .list x => Route x

def symbolic : {s : Field H} → Code s → Route s → Template H.params H.lengths
  | _, .atom d, _ => d.val
  | _, .member _, e => e.template
  | _, .prod a b, e => .prod (symbolic a e.1) (symbolic b e.2)
  | _, .list a, e => .list (symbolic a e)
  | _, .power d a, e => .arr d.val (symbolic a e.2)

def type (ν : Sizes H.lengths) {s : Field H} (a : Code s) (e : Route s) := (symbolic a e).erase ν

abbrev indexed : Description :=
  ⟨fun _ s => Code s × Route s, fun ν _ f => type ν f.1 f.2⟩

/-- For a power, the two components are the input carrier here and
the context of the result. The recipe alone does not distinguish a power from a product. -/
def Context : Field H → Type 1
  | .atom _ => HOL.Pointed
  | .member _ => At H
  | .prod x y => Context x × Context y
  | .list x => Context x

def context (D : TypeModel) (q : At H) : (s : Field H) → Route s → Context s
  | .atom d, _ => @Ty.denote _ D q.2 (d.val.erase q.1)
  | .member _, e => e.next D q
  | .prod x y, e => (context D q x e.1, context D q y e.2)
  | .list x, e => context D q x e

variable {G : Group H} (L : Labels G indexed)

def templates : List (List (List (Σ n : Nat, Σ m : Nat, Template n m))) :=
  List.ofFn fun i => List.ofFn fun c => List.ofFn fun j => ⟨_, _, symbolic (L.slot i c j).1 (L.slot i c j).2⟩

/-- Only the pointed external meanings enter the tree. -/
abbrev Contexts (G : Group H) :=
  (i : H.Index) → (c : G.Tag i) → (j : G.Slot i c) → At H → Context (G.field i c j)

def contexts (D : TypeModel) : Contexts G :=
  fun i c j q => context D q _ (L.slot i c j).2

variable (E : Contexts G)

/-- Large indices are needed for arbitrary pointed type assignments.
Each individual fiber will have a small representation. -/
inductive Tree (L : Labels G indexed) (E : Contexts G) :
    {s : Field H} → Code s → Context s → Type 1
  | atom (a : H.Atom) {v : HOL.Pointed} (x : v.carrier) : Tree L E (.atom a) v
  | node (i : H.Index) {q : At H} (c : G.Tag i)
      (xs : (j : G.Slot i c) → Tree L E (L.slot i c j).1 (E i c j q)) : Tree L E (.member i) q
  | pair {s t} {a : Code s} {b : Code t} {u : Context s} {v : Context t}
      (x : Tree L E a u) (y : Tree L E b v) : Tree L E (.prod a b) (u, v)
  | many {s} {a : Code s} {v : Context s} (n : Nat) (xs : Fin n → Tree L E a v) : Tree L E (.list a) v
  | power (d : H.Atom) {s} {a : Code s} {u : HOL.Pointed} {v : Context s}
      (xs : u.carrier → Tree L E a v) : Tree L E (.power d a) (u, v)

/-- Finite depth, with every branch retained, possibly infinitely many. -/
def Level : Nat → {s : Field H} → Code s → Context s → Type
  | 0, _, _, _ => Unit
  | _+1, _, .atom _, u => u.carrier
  | k+1, _, .member i, q => Σ c : G.Tag i, (j : G.Slot i c) → Level k (L.slot i c j).1 (E i c j q)
  | k+1, _, .prod a b, v => Level k a v.1 × Level k b v.2
  | k+1, _, .list a, v => Σ n, Fin n → Level k a v
  | k+1, _, .power _ a, v => v.1.carrier → Level k a v.2

variable {L E}

def Tree.cut : (k : Nat) → {s : Field H} → {a : Code s} → {u : Context s} → Tree L E a u → Level L E k a u
  | 0, _, _, _, _ => ()
  | _+1, _, _, _, .atom _ x => x
  | k+1, _, _, _, .node _ c xs => ⟨c, fun j => (xs j).cut k⟩
  | k+1, _, _, _, .pair x y => (x.cut k, y.cut k)
  | k+1, _, _, _, .many n xs => ⟨n, fun j => (xs j).cut k⟩
  | k+1, _, _, _, .power _ xs => fun j => (xs j).cut k

def Tree.levels {s : Field H} {a : Code s} {u : Context s} (x : Tree L E a u) := fun k => x.cut k

/-- Only sequences arising from well-founded trees are admitted. -/
def Value (L : Labels G indexed) (E : Contexts G) {s : Field H} (a : Code s) (u : Context s) : Type :=
  Set.range (Tree.levels (L := L) (E := E) (a := a) (u := u))

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
