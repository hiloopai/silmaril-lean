module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Defs
public import Silmaril.Logic.Lem.Datatype.Indexed.Defs

/-! # Assignments along positive recursive edges -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
open Core
variable {H : Header}

abbrev At (H : Header) := Sizes H.lengths × TyEnv H.params

variable {P : Profiles} {o : P.Owner}

/-- The edge is written at the parent's profile and supplies the
entire substitution for the child. -/
abbrev EdgeAt (P : Profiles) (o : P.Owner) (i : H.Index) :=
  Indexed.Label (P.head H) ((P.localHeader H o).head i) (.member i)

abbrev Edge (i : H.Index) := EdgeAt .common () i

def EdgeAt.next (D : TypeModel) (q : At (P.localHeader H o)) {i : H.Index} :
    EdgeAt P o i → P.instanceAt H i
  | .child _ ws ts => (Indexed.Label.child (heads := P.head H) (p := (P.localHeader H o).head i) i ws ts).context D q

abbrev Edge.next (D : TypeModel) (q : At H) {i : H.Index} (e : Edge i) : At H :=
  EdgeAt.next D q e

/-- Common profiles store external templates in the recipe. For
different arities the recipe uses a placeholder and the route retains the template. -/
abbrev External (H : Header) : (P : Profiles) → P.Owner → Type
  | .common, _ => Unit
  | .named xs, o => ((Profiles.named xs).localHeader H o).Atom

def external (d : H.Atom) : {P : Profiles} → {o : P.Owner} → External H P o → (P.localHeader H o).Atom
  | .common, _, _ => d
  | .named _, _, t => t

def RouteAt (P : Profiles) (o : P.Owner) : Field H → Type
  | .atom _ => External H P o
  | .member i => EdgeAt P o i
  | .prod x y => RouteAt P o x × RouteAt P o y
  | .list x => RouteAt P o x

abbrev Route := RouteAt (H := H) .common ()

def symbolic : {s : Field H} → Code s → RouteAt P o s →
    Template (P.localHeader H o).params (P.localHeader H o).lengths
  | _, .atom d, e => (external d e).val
  | _, .member _, e => e.template
  | _, .prod a b, e => .prod (symbolic a e.1) (symbolic b e.2)
  | _, .list a, e => .list (symbolic a e)
  | _, .power d a, e => .arr (external d e.1).val (symbolic a e.2)

def type (ν : Sizes (P.localHeader H o).lengths) {s : Field H} (a : Code s) (e : RouteAt P o s) :=
  (symbolic a e).erase ν

abbrev described (P : Profiles) : Description P :=
  ⟨fun _ o s => Code s × RouteAt P o s, fun ν _ f => type ν f.1 f.2,
    fun {_ _ _} f => symbolic f.1 f.2, fun _ _ => rfl, fun _ => true⟩

abbrev indexed := described .common

/-- For a power the first component is the domain at the parent,
and the second component carries the contexts of all result positions. -/
def ContextAt (P : Profiles) : Field H → Type 1
  | .atom _ => HOL.Pointed
  | .member i => P.instanceAt H i
  | .prod x y => ContextAt P x × ContextAt P y
  | .list x => ContextAt P x

abbrev Context := ContextAt (H := H) .common

def context (D : TypeModel) (q : At (P.localHeader H o)) : (s : Field H) → RouteAt P o s → ContextAt P s
  | .atom d, e => @Ty.denote _ D q.2 ((external d e).val.erase q.1)
  | .member _, e => e.next D q
  | .prod x y, e => (context D q x e.1, context D q y e.2)
  | .list x, e => context D q x e

variable {G : Group H} (L : Labels G (described P))

def templates : List (List (List (Σ n : Nat, Σ m : Nat, Template n m))) :=
  List.ofFn fun i => List.ofFn fun c => List.ofFn fun j => ⟨_, _, symbolic (L.slot i c j).1 (L.slot i c j).2⟩

abbrev Contexts (G : Group H) (P : Profiles := .common) :=
  (i : H.Index) → (c : G.Tag i) → (j : G.Slot i c) → P.instanceAt H i → ContextAt P (G.field i c j)

def contexts (D : TypeModel) : Contexts G P := fun i c j q => context D q _ (L.slot i c j).2

variable (E : Contexts G P)

/-- Large indices are needed for arbitrary pointed type assignments.
Each individual fiber will have a small representation. -/
inductive Tree (L : Labels G (described P)) (E : Contexts G P) :
    {s : Field H} → Code s → ContextAt P s → Type 1
  | atom (a : H.Atom) {v : HOL.Pointed} (x : v.carrier) : Tree L E (.atom a) v
  | node (i : H.Index) {q : P.instanceAt H i} (c : G.Tag i)
      (xs : (j : G.Slot i c) → Tree L E (L.slot i c j).1 (E i c j q)) : Tree L E (.member i) q
  | pair {s t} {a : Code s} {b : Code t} {u : ContextAt P s} {v : ContextAt P t}
      (x : Tree L E a u) (y : Tree L E b v) : Tree L E (.prod a b) (u, v)
  | many {s} {a : Code s} {v : ContextAt P s} (n : Nat) (xs : Fin n → Tree L E a v) : Tree L E (.list a) v
  | power (d : H.Atom) {s} {a : Code s} {u : HOL.Pointed} {v : ContextAt P s}
      (xs : u.carrier → Tree L E a v) : Tree L E (.power d a) (u, v)

/-- Finite depth, with every branch retained, possibly infinitely many. -/
def Level : Nat → {s : Field H} → Code s → ContextAt P s → Type
  | 0, _, _, _ => Unit
  | _+1, _, .atom _, u => u.carrier
  | k+1, _, .member i, q => Σ c : G.Tag i, (j : G.Slot i c) → Level k (L.slot i c j).1 (E i c j q)
  | k+1, _, .prod a b, v => Level k a v.1 × Level k b v.2
  | k+1, _, .list a, v => Σ n, Fin n → Level k a v
  | k+1, _, .power _ a, v => v.1.carrier → Level k a v.2

variable {L E}

def Tree.cut : (k : Nat) → {s : Field H} → {a : Code s} → {u : ContextAt P s} → Tree L E a u → Level L E k a u
  | 0, _, _, _, _ => ()
  | _+1, _, _, _, .atom _ x => x
  | k+1, _, _, _, .node _ c xs => ⟨c, fun j => (xs j).cut k⟩
  | k+1, _, _, _, .pair x y => (x.cut k, y.cut k)
  | k+1, _, _, _, .many n xs => ⟨n, fun j => (xs j).cut k⟩
  | k+1, _, _, _, .power _ xs => fun j => (xs j).cut k

def Tree.levels {s : Field H} {a : Code s} {u : ContextAt P s} (x : Tree L E a u) := fun k => x.cut k

/-- Only sequences arising from well-founded trees are admitted. -/
def Value (L : Labels G (described P)) (E : Contexts G P) {s : Field H} (a : Code s) (u : ContextAt P s) : Type :=
  Set.range (Tree.levels (L := L) (E := E) (a := a) (u := u))

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
