module

public import Silmaril.Logic.Lem.Core.Curried.Defs
public import Silmaril.Logic.Lem.Datatype.Template.Defs

/-! # Regular simultaneous type declarations

A positive field may nest references to the group inside lists and products.
All other fields must use only the declared external type operators.
-/

@[expose] public section

namespace Silmaril.Logic.Lem.Datatype
open Core

structure Header where
  modulePath : List String
  names : List String
  params : Nat
  lengths : Nat
  old : List TypeCtor

abbrev Header.Index (H : Header) := Fin H.names.length
abbrev Header.head (H : Header) (i : H.Index) : TypeCtor :=
  ⟨H.modulePath, H.names.get i, H.params, H.lengths⟩

abbrev Header.self (H : Header) (ν : Sizes H.lengths) (i : H.Index) : Ty H.params :=
  .named (H.head i) ν Ty.param

abbrev Header.Atom (H : Header) := {t : Template H.params H.lengths // t.Uses H.old}

inductive Field (H : Header) where
  | atom (a : H.Atom)
  | member (i : H.Index)
  | prod (a b : Field H)
  | list (a : Field H)

variable {H : Header}

def Field.type (ν : Sizes H.lengths) : Field H → Ty H.params
  | .atom a => a.val.erase ν
  | .member i => H.self ν i
  | .prod a b => .prod (a.type ν) (b.type ν)
  | .list a => .list (a.type ν)

structure Layout (H : Header) where
  arity : Nat
  field : Fin arity → Field H

def Layout.ofList (xs : List (Field H)) : Layout H := ⟨xs.length, xs.get⟩

inductive Body (H : Header) where
  | variant (names : List String) (branches : Fin names.length → Layout H)
  | record (names : List String) (fields : Fin names.length → Field H)

def Body.count : Body H → Nat
  | .variant names _ => names.length
  | .record .. => 1

def Body.layout : (b : Body H) → Fin b.count → Layout H
  | .variant _ bs, j => bs j
  | .record ns fs, _ => ⟨ns.length, fs⟩

structure Group (H : Header) where
  body : H.Index → Body H

namespace Group
variable (G : Group H)

abbrev Tag (i : H.Index) := Fin (G.body i).count
abbrev layout (i : H.Index) (c : G.Tag i) := (G.body i).layout c
abbrev Slot (i : H.Index) (c : G.Tag i) := Fin (G.layout i c).arity
abbrev field (i : H.Index) (c : G.Tag i) := (G.layout i c).field

/-- Finite, sorted trees. List length is explicit so induction visits every element. -/
inductive Tree (V : H.Atom → Type) : Field H → Type where
  | atom (a : H.Atom) (x : V a) : Tree V (.atom a)
  | node (i : H.Index) (c : G.Tag i) (xs : (j : G.Slot i c) → Tree V (G.field i c j)) :
      Tree V (.member i)
  | pair {a b} (x : Tree V a) (y : Tree V b) : Tree V (.prod a b)
  | many {a} (n : Nat) (xs : Fin n → Tree V a) : Tree V (.list a)

variable {G}

def Tree.map {V W : H.Atom → Type} (f : ∀ a, V a → W a) :
    {s : Field H} → G.Tree V s → G.Tree W s
  | _, .atom a x => .atom a (f a x)
  | _, .node i c xs => .node i c fun j => (xs j).map f
  | _, .pair x y => .pair (x.map f) (y.map f)
  | _, .many n xs => .many n fun j => (xs j).map f

variable (G)

/-- A finite constructor recipe works at every assignment of pointed parameters. -/
abbrev Seed := G.Tree (fun _ => Unit)
abbrev Table {k : Nat} (S : Fin k → Type) := (i : Fin k) → Option (S i)
abbrev Pool := Table fun i => G.Seed (.member i)

variable {V : H.Atom → Type}

/-- Suppressing the leaves searches for a parameter-free constructor shape. -/
def fillWith (leaf : ∀ a, Option (V a)) (p : Table (fun i => G.Tree V (.member i))) :
    (a : Field H) → Option (G.Tree V a)
  | .atom a => (leaf a).map (.atom a)
  | .member i => p i
  | .list _ => some (.many 0 Fin.elim0)
  | .prod a b => do return .pair (← fillWith leaf p a) (← fillWith leaf p b)

def tryNodes {S : H.Index → Type} (p : Table S) (i : H.Index)
    {A : (c : G.Tag i) → G.Slot i c → Type}
    (field : ∀ c j, Option (A c j)) (node : ∀ c, (∀ j, A c j) → S i) : Option (S i) :=
  p i <|> (List.finRange (G.body i).count).findSome? fun c =>
    let xs := field c
    if h : ∀ j, (xs j).isSome then some (node c (fun j => (xs j).get (h j)))
    else none

def stepWith (leaf : ∀ a, Option (V a)) (p : Table (fun i => G.Tree V (.member i))) (i : H.Index) :=
  G.tryNodes p i (fun c j => G.fillWith leaf p (G.field i c j)) (.node i)

def fill (p : G.Pool) := G.fillWith (fun _ => some ()) p
def step (p : G.Pool) := G.stepWith (fun _ => some ()) p

/-- Materialize the dependent tuple before exposing its lookup function.
Without a wrapper, compiled code can repeat construction at every index. -/
@[macro_inline] def tabulate {n : Nat} {A : Fin n → Type} (f : (j : Fin n) → A j) : (j : Fin n) → A j :=
  (build f).get
where
  build : {k : Nat} → {B : Fin k → Type} →
      ((i : Fin k) → B i) → Thunk ((i : Fin k) → B i)
    | 0, _, g => .pure g
    | _+1, _, g => .pure (consArg (g 0) (build (fun i => g i.succ)).get)

theorem tabulate_eq {n : Nat} {A : Fin n → Type} (f : (i : Fin n) → A i) : tabulate f = f := by
  induction n with
  | zero => rfl
  | succ _ ih => exact funext (Fin.cases rfl (congrFun (ih fun i => f i.succ)))

/-- Share completed rounds, including failed searches in cyclic groups. -/
@[macro_inline] def search {k : Nat} {S : Fin k → Type} (grow : Table S → Table S)
    (n : Nat) : Table S := (rounds n).get
where
  rounds : Nat → Thunk (Table S)
    | 0 => .pure fun _ => none
    | k+1 => tabulate.build (grow (rounds k).get)

@[macro_inline] def pool (n : Nat) : G.Pool := search G.step n

theorem pool_zero : G.pool 0 = (fun _ => none) := rfl

theorem pool_succ (n : Nat) : G.pool (n+1) = G.step (G.pool n) :=
  tabulate_eq _

structure Checked where
  distinct : ∀ i j, H.head i = H.head j → i = j
  fresh : ∀ i, H.head i ∉ H.old
  seed : (i : H.Index) → G.Seed (.member i)

def check? : Option G.Checked :=
  if d : ∀ i j, H.head i = H.head j → i = j then
    if f : ∀ i, H.head i ∉ H.old then
      let p := G.pool H.names.length
      if h : ∀ i, (p i).isSome then some ⟨d, f, fun i => (p i).get (h i)⟩ else none
    else none
  else none

end Group
end Silmaril.Logic.Lem.Datatype
