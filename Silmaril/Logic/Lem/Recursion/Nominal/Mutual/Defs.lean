module

public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Defs
public import Silmaril.Logic.Lem.Recursion.Nominal.Collect.Defs

/-! # Simultaneous traversals on a ground nominal family

Each member returns its own type. Extra curried parameters precede
the decreasing argument. A child supplies a function of these
parameters, so two calls may pass different environments.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual
open Core Datatype
open Predicate (Subject)

structure Family where
  subject : Subject
  fn : subject.header.Index → String
  pre : List (Ty 0)
  out : subject.header.Index → Ty 0
  maps : Bool

namespace Family
variable (a : Family)
abbrev H := a.subject.header
abbrev G := a.subject.group
abbrev Id := a.H.Index
abbrev member (i : a.Id) : Subject := { a.subject with root := i }
abbrev self (i : a.Id) := a.H.self Fin.elim0 i
abbrev scheme (i : a.Id) : Scheme := ⟨0, Ty.arrows a.pre.get ((a.self i).arr (a.out i))⟩
def names := List.ofFn a.fn
variable {I : TypeModel} (δ : TyEnv 0)
abbrev Args := @Curried.Args 0 I _ δ a.pre.get
abbrev R (i : a.Id) := a.Args (I := I) δ → Val δ (a.out i)
abbrev Table := (i : a.Id) → Val δ (a.self i) → a.R (I := I) δ i
abbrev Results (s : Field a.H) := s.Result (a.H.values I Fin.elim0 δ) (a.R (I := I) δ)
end Family

variable {a : Family} {s : Field a.H} {I : TypeModel} (δ : TyEnv 0)

inductive Read (a : Family) : Field a.H → Type where
  | direct (i : a.Id) : Read a (.member i)
  | each (i : a.Id) : Read a (.list (.member i))
  | snd (k : a.H.Atom) (i : a.Id) : Read a (.list (.prod (.atom k) (.member i)))
  | keep (k : a.H.Atom) (i : a.Id) : Read a (.list (.prod (.atom k) (.member i)))

namespace Read
def target : {s : Field a.H} → Read a s → a.Id
  | _, .direct i | _, .each i | _, .snd _ i | _, .keep _ i => i

def yields : {s : Field a.H} → Read a s → Ty 0
  | _, .direct i => a.out i
  | _, .each i | _, .snd _ i => (a.out i).list
  | _, .keep k i => ((k.val.erase Fin.elim0).prod (a.out i)).list

def value (ops : Collect.Operations) (f : a.Table (I := I) δ) : {s : Field a.H} →
    (r : Read a s) → Val δ (s.type Fin.elim0) → a.Args (I := I) δ → Val δ r.yields
  | _, .direct i, x, vs => f i x vs
  | _, .each i, xs, vs => ops.map ((a.self i).denote δ) ((a.out i).denote δ) (fun x => f i x vs) xs
  | _, .snd k i, xs, vs => ops.map (((k.val.erase Fin.elim0).prod (a.self i)).denote δ)
      ((a.out i).denote δ) (fun x => f i x.2 vs) xs
  | _, .keep k i, xs, vs => ops.map (((k.val.erase Fin.elim0).prod (a.self i)).denote δ)
      (((k.val.erase Fin.elim0).prod (a.out i)).denote δ) (fun x => (x.1, f i x.2 vs)) xs

def folded : {s : Field a.H} → (r : Read a s) → a.Results (I := I) δ s → a.Args (I := I) δ → Val δ r.yields
  | _, .direct _, g, vs => g vs
  | _, .each _, gs, vs => List.map (fun g => g vs) gs
  | _, .snd .., gs, vs => List.map (fun x => x.2 vs) gs
  | _, .keep .., gs, vs => List.map (fun x => (x.1, x.2 vs)) gs

def choices (a : Family) : (s : Field a.H) → List (Read a s)
  | .member i => [.direct i]
  | .list (.member i) => [.each i]
  | .list (.prod (.atom k) (.member i)) => [.snd k i, .keep k i]
  | _ => []

end Read

variable {i : a.Id} {c : a.G.Tag i}

abbrev Inputs (a : Family) (i : a.Id) (c : a.G.Tag i) := @Curried.Args _ I _ δ (a.G.args Fin.elim0 i c)

/-- Names of all original variables and one fresh local per allowed
recursive use of a slot. The two projections of a labeled list have
separate locals. -/
inductive Local (a : Family) (i : a.Id) (c : a.G.Tag i) where
  | parameter (k : Fin a.pre.length)
  | field (j : a.G.Slot i c)
  | call (j : a.G.Slot i c) (r : Read a (a.G.field i c j))

def Local.ty : Local a i c → Ty 0
  | .parameter k => a.pre.get k
  | .field j => a.G.args Fin.elim0 i c j
  | .call _ r => Ty.arrows a.pre.get r.yields

abbrev Calls (a : Family) (i : a.Id) (c : a.G.Tag i) :=
  (j : a.G.Slot i c) → (r : Read a (a.G.field i c j)) → a.Args (I := I) δ → Val δ r.yields

def Local.value (xs : Inputs (I := I) δ a i c) (vs : a.Args (I := I) δ) (calls : Calls (I := I) δ a i c) :
    (x : Local a i c) → Val δ x.ty
  | .parameter k => vs k
  | .field j => xs j
  | .call j r => Curried.curry δ a.pre.get r.yields (calls j r)

variable {F : Fragment}

structure Branch (F : Fragment) (a : Family) (i : a.Id) (c : a.G.Tag i) where
  count : Nat
  locals : Fin count → Local a i c
  term : Term F (fun j => (locals j).ty) (a.out i)

def Branch.eval (u : Branch F a i c) (M : @Model I F) (xs : Inputs (I := I) δ a i c) (vs : a.Args (I := I) δ)
    (calls : Calls (I := I) δ a i c) : Val δ (a.out i) :=
  u.term.eval M δ fun j => (u.locals j).value δ xs vs calls

abbrev Code (F : Fragment) (a : Family) := (i : a.Id) → (c : a.G.Tag i) → Branch F a i c

namespace Code
variable (b : Code F a) (M : @Model I F) (h : a.G.Realizes I)
def algebra : a.G.ParaAlgebra (I := I) Fin.elim0 δ (a.R (I := I) δ) :=
  fun i c xs ys vs => (b i c).eval δ M xs vs (fun j r => r.folded δ (ys j))

def run : a.Table (I := I) δ := h.para Fin.elim0 δ (b.algebra δ M)

/-- Equations refer to the original children, arbitrary parameter
values and the map operation imported by the source. -/
def Equations (ops : Collect.Operations) (f : a.Table (I := I) δ) : Prop :=
  ∀ i c xs vs, f i (h.make Fin.elim0 δ i c xs) vs =
    (b i c).eval δ M xs vs (fun j r => r.value δ ops f (xs j))

end Code
end Silmaril.Logic.Lem.Recursion.Nominal.Mutual
