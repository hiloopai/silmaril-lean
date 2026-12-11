module

public import Silmaril.Logic.Lem.Datatype.Indexed.Input
public import Silmaril.Logic.Lem.Datatype.Positive.Thms

/-! # Parameter-changing edges of a simultaneous datatype

The regular group's layout indexes the slots. Labels also identify
earlier nominal wrappers and the arguments of each recursive edge.
Recursive heads cannot occur inside these arguments.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed
open Core

variable {H : Header}

abbrev Instance (c : TypeCtor) := Sizes c.numArity × TyEnv c.arity
abbrev External (H : Header) (c : TypeCtor) :=
  {t : Template c.arity c.numArity // t.Uses H.old}

/-- The skeleton carries no external data. Its atom is a placeholder. -/
inductive Label (heads : H.Index → TypeCtor) (p : TypeCtor) : Field H → Type
  | atom (t : External H p) : Label heads p (.atom ⟨.bool, trivial⟩)
  | child (i : H.Index) (ws : Fin (heads i).numArity → NumExpr p.numArity)
      (ts : Fin (heads i).arity → External H p) : Label heads p (.member i)
  | prod {a b} (x : Label heads p a) (y : Label heads p b) : Label heads p (.prod a b)
  | list {a} (x : Label heads p a) : Label heads p (.list a)
  | power {a} (d : Input) (x : Label heads p a) : Label heads p (.list a)
  | wrap {a} (w : Positive.Wrapper) (safe : w.head :: w.header.old ⊆ H.old)
      (ws : Fin w.head.numArity → NumExpr p.numArity) (x : Label heads p a) : Label heads p (.list a)

variable {heads : H.Index → TypeCtor} {p : TypeCtor}

def Label.template : {s : Field H} → Label heads p s → Template p.arity p.numArity
  | _, .atom t => t.1
  | _, .child i ws ts => .named (heads i) ws (fun j => (ts j).1)
  | _, .prod x y => .prod x.template y.template
  | _, .list x => .list x.template
  | _, .power d x => .arr d.template x.template
  | _, .wrap w _ ws x => .named w.head ws (fun _ => x.template)

/-- A wrapper has a variable number of children in the slot layout.
Unlike a list, their positions depend on an earlier constructor tree. -/
inductive Form (H : Header)
  | atom (a : H.Atom)
  | member (i : H.Index)
  | prod (a b : Form H)
  | list (a : Form H)
  | power (d : Input) (a : Form H)
  | wrap (w : Positive.Wrapper) (a : Form H)

def Label.form : {s : Field H} → Label heads p s → Form H
  | _, .atom _ => .atom ⟨.bool, trivial⟩
  | _, .child i .. => .member i
  | _, .prod x y => .prod x.form y.form
  | _, .list x => .list x.form
  | _, .power d x => .power d x.form
  | _, .wrap w _ _ x => .wrap w x.form

def Label.Ready (D : TypeModel) : {s : Field H} → Label heads p s → Prop
  | _, .atom _ | _, .child .. => True
  | _, .prod x y => x.Ready D ∧ y.Ready D
  | _, .list x | _, .power _ x => x.Ready D
  | _, .wrap w _ _ x => w.Realizes D ∧ x.Ready D

/-- A member can run at a different parameter assignment at every depth. -/
def Context (heads : H.Index → TypeCtor) : Form H → Type 1
  | .atom _ => HOL.Pointed
  | .member i => Instance (heads i)
  | .prod a b => Context heads a × Context heads b
  | .list a | .power _ a | .wrap _ a => Context heads a

def Label.context (I : TypeModel) (q : Instance p) :
    {s : Field H} → (a : Label heads p s) → Context heads a.form
  | _, .atom t => @Ty.denote _ I q.2 (t.1.erase q.1)
  | _, .child _ ws ts => (fun j => (ws j).eval q.1, fun j => @Ty.denote _ I q.2 ((ts j).1.erase q.1))
  | _, .prod x y => (x.context I q, y.context I q)
  | _, .list x | _, .power _ x | _, .wrap _ _ _ x => x.context I q

/-- Unpack a Core wrapper at the original sizes and argument type. -/
def Label.unpack {s : Field H} {I : TypeModel} (q : Instance p) (w : Positive.Wrapper)
    (ws : Fin w.head.numArity → NumExpr p.numArity) (a : Label heads p s) (h : w.Realizes I) :=
  w.equiv h (fun j => (ws j).eval q.1) (@Ty.denote _ I q.2 (a.template.erase q.1))

structure Labels (G : Group H) (heads : H.Index → TypeCtor) where
  slot (i : H.Index) (c : G.Tag i) (j : G.Slot i c) : Label heads (heads i) (G.field i c j)

variable {G : Group H}
namespace Labels

variable (L : Labels G heads) (I : TypeModel)

abbrev form (i : H.Index) (c : G.Tag i) (j : G.Slot i c) := (L.slot i c j).form
abbrev Ready := ∀ i c j, (L.slot i c j).Ready I

/-- Finite shapes of the *labeled* fields. A nominal wrapper retains
its exact constructor tree, with one subtree per parameter occurrence. -/
inductive Seed (L : Labels G heads) : Form H → Type
  | atom (a : H.Atom) : Seed L (.atom a)
  | node (i : H.Index) (c : G.Tag i) (xs : (j : G.Slot i c) → Seed L (L.form i c j)) : Seed L (.member i)
  | pair {a b} (x : Seed L a) (y : Seed L b) : Seed L (.prod a b)
  | many {a} (n : Nat) (xs : Fin n → Seed L a) : Seed L (.list a)
  | power {a} (d : Input) (xs : d.Index → Seed L a) : Seed L (.power d a)
  | wrapped {a} (w : Positive.Wrapper) (t : w.Shape) (xs : (w.paths t).Index → Seed L a) : Seed L (.wrap w a)

def tuple {α : Type} (a : α → HOL.Pointed) : HOL.Pointed :=
  ⟨(j : α) → (a j).carrier, fun j => (a j).point⟩

/-- Only the *values* at the leaves are stored. The large type environments
are computed from the root and the edge labels, keeping the carrier small. -/
def payload : {s : Form H} → L.Seed s → Context heads s → HOL.Pointed
  | _, .atom .., q => q
  | _, .node i c xs, q => tuple fun j => payload (xs j) ((L.slot i c j).context I q)
  | _, .pair x y, q => prodCarrier (payload x q.1) (payload y q.2)
  | _, .many _ xs, q | _, .power _ xs, q | _, .wrapped _ _ xs, q => tuple fun j => payload (xs j) q

def Value (s : Form H) (q : Context heads s) : Type :=
  Σ t : L.Seed s, (L.payload I t q).carrier

def inhabit {s : Form H} (seed : L.Seed s) (q : Context heads s) : L.Value I s q :=
  ⟨seed, (L.payload I seed q).point⟩

abbrev Pool := Group.Table (fun i => L.Seed (.member i))

def fill (p : L.Pool) : (s : Form H) → Option (L.Seed s)
  | .atom a => some (.atom a)
  | .member i => p i
  | .list _ => some (.many 0 Fin.elim0)
  | .prod a b => do return .pair (← fill p a) (← fill p b)
  | .power d a => (fill p a).map fun x => .power d (fun _ => x)
  | .wrap w a => (w.witness? (fill p a)).map fun x => .wrapped w x.1 x.2

def step (p : L.Pool) (i : H.Index) :=
  G.tryNodes p i (fun c j => L.fill p (L.form i c j)) (.node i)

structure Checked (L : Labels G heads) where
  distinct : ∀ i j, heads i = heads j → i = j
  fresh : ∀ i, heads i ∉ H.old
  seed : (i : H.Index) → L.Seed (.member i)

/-- A finite shape witnesses nonemptiness at all parameter assignments. -/
def check? : Option L.Checked :=
  if d : ∀ i j, heads i = heads j → i = j then
    if f : ∀ i, heads i ∉ H.old then
      let p := Group.search L.step H.names.length
      if full : ∀ i, (p i).isSome then some ⟨d, f, fun i => (p i).get (full i)⟩ else none
    else none
  else none

def meaning (ok : L.Checked) (i : H.Index) : (heads i).Meaning :=
  fun ν δ => ⟨L.Value I (.member i) (ν, δ), L.inhabit I (ok.seed i) (ν, δ)⟩

@[instance_reducible] def install (ok : L.Checked) : TypeModel :=
  bindHeads I heads (L.meaning I ok)

structure Realizes (L : Labels G heads) (I : TypeModel) : Prop where
  ready : L.Ready I
  carrier : ∀ i ν δ, (I.interpret (heads i) ν δ).carrier = L.Value I (.member i) (ν, δ)

end Labels
end Silmaril.Logic.Lem.Datatype.Indexed
