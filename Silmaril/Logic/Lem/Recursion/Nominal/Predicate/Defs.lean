module

public import Silmaril.Logic.Lem.Datatype.Induction.Paramorphism.Thms
public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

/-! # Predicates on one member of a mutual family

The selected member may refer to other members and vice versa.
Recursive calls are limited to children of the selected sort. A
previously linked test can consume an original field of its own type.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Predicate
open Core Datatype

structure Subject where
  path : List String
  names : List String
  old : List TypeCtor
  group : Datatype.Group ⟨path, names, 0, 0, old⟩
  root : Fin names.length

namespace Subject
variable (a : Subject)
abbrev header : Header := ⟨a.path, a.names, 0, 0, a.old⟩
abbrev schema : Adapter.Schema := ⟨a.header, a.group⟩
abbrev self := a.header.self Fin.elim0 a.root
abbrev tag := a.group.Tag a.root
abbrev slot (c : a.tag) := a.group.Slot a.root c
abbrev field (c : a.tag) := a.group.field a.root c
def key? (c : a.tag) := ((a.group.body a.root).constructorName c).map (a.path ++ [·])
end Subject

abbrev test (a : Ty 0) := a.arr .bool

structure Operations where
  conj : Bool → Bool → Bool
  all : (α : HOL.Pointed) → (α.carrier → Bool) → List α.carrier → Bool

def standard : Operations := ⟨(· && ·), fun _ f xs => xs.all f⟩

inductive Read (a : Subject) : Field a.header → Type where
  | child : Read a (.member a.root)
  | each : Read a (.list (.member a.root))
  | paired (k : a.header.Atom) : Read a (.list (.prod (.atom k) (.member a.root)))

variable {a : Subject} {s : Field a.header} {I : TypeModel} (δ : TyEnv 0)

instance : Subsingleton (Read a s) := ⟨by intro x y; cases x <;> cases y <;> rfl⟩
instance : DecidableEq (Read a s) := fun x y => .isTrue (Subsingleton.elim x y)

def Read.eval (ops : Operations) (f : Val δ a.self → Bool) : {s : Field a.header} →
    Read a s → Val δ (s.type Fin.elim0) → Bool
  | _, .child, x => f x
  | _, .each, xs => ops.all (a.self.denote δ) f xs
  | _, .paired k, xs => ops.all (((k.val.erase Fin.elim0).prod a.self).denote δ) (fun z => f z.2) xs

def Read.folded : {s : Field a.header} →
    Read a s → s.Result (a.header.values I Fin.elim0 δ) (fun _ => Bool) → Bool
  | _, .child, b => b
  | _, .each, bs => List.all bs id
  | _, .paired _, bs => List.all bs Prod.snd

/-- One earlier predicate, at a monomorphic type, may be used by any
number of clauses. No predicate application is available without a key. -/
structure Prior where
  key : Elaboration.Key
  arg : Ty 0
  deriving DecidableEq

def domain (p : Option Prior) : Ty 0 := (p.map Prior.arg).getD .bool

inductive Clause (a : Subject) (p : Option Prior) (c : a.tag) where
  | lit (value : Bool)
  | slot (j : a.slot c) (r : Read a (a.field c j))
  | apply (j : a.slot c) (present : p.isSome) (eq : (a.field c j).type Fin.elim0 = domain p)
  | both (x y : Clause a p c)
  deriving DecidableEq

variable {p : Option Prior} {c : a.tag}

abbrev Inputs (a : Subject) (c : a.tag) := @Curried.Args _ I _ δ (a.group.args Fin.elim0 a.root c)

def Clause.eval (xs : Inputs (I := I) δ a c) (ops : Operations) (g : Val δ (domain p) → Bool)
    (f : Val δ a.self → Bool) : Clause a p c → Bool
  | .lit b => b
  | .slot j r => r.eval δ ops f (xs j)
  | .apply j _ eq => g (eq ▸ xs j)
  | .both x y => ops.conj (x.eval xs ops g f) (y.eval xs ops g f)

def Clause.folded (xs : Inputs (I := I) δ a c) (g : Val δ (domain p) → Bool)
    (ys : (j : a.slot c) → (a.field c j).Result (a.header.values I Fin.elim0 δ) (fun _ => Bool)) :
    Clause a p c → Bool
  | .lit b => b
  | .slot j r => r.folded δ (ys j)
  | .apply j _ eq => g (eq ▸ xs j)
  | .both x y => x.folded xs g ys && y.folded xs g ys

structure Program where
  subject : Subject
  prior : Option Prior
  clauses : (c : subject.tag) → Clause subject prior c

namespace Program
variable (q : Program)
abbrev type := test q.subject.self
abbrev scheme : Scheme := ⟨0, q.type⟩
abbrev helper := test (domain q.prior)
abbrev foldScheme : Scheme := ⟨0, q.helper.arr q.type⟩

/-- Results on all other family members are unobserved by every Read. -/
def algebra (g : Val δ q.helper) : q.subject.group.ParaAlgebra (I := I) Fin.elim0 δ (fun _ => Bool) :=
  fun i => if h : i = q.subject.root then
    h.symm ▸ fun c xs ys => (q.clauses c).folded δ xs g ys
  else fun _ _ _ => false

variable (h : q.subject.group.Realizes I)
def run (g : Val δ q.helper) : Val δ q.type :=
  fun x => h.para (R := fun _ => Bool) Fin.elim0 δ (q.algebra δ g) q.subject.root x

def Equations (ops : Operations) (g : Val δ q.helper) (f : Val δ q.type) : Prop :=
  ∀ c xs, f (h.make Fin.elim0 δ q.subject.root c xs) = (q.clauses c).eval δ xs ops g f

end Program
end Silmaril.Logic.Lem.Recursion.Nominal.Predicate
