module

public import Silmaril.Logic.Lem.Recursion.Nominal.Traversal.Thms
public import Silmaril.Logic.Lem.Library.Lists.Mapping.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Setup.Defs

/-! # Collecting an ordered list from a nominal variant

A clause can omit fields or concatenate results in source order.
The recursive operands are typed positions, never arbitrary functions
returning a value of the same nominal type.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Collect
open Core Datatype

structure Variant where
  path : List String
  name : String
  old : List TypeCtor
  names : List String
  slots : Fin names.length → Layout ⟨path, [name], 0, 0, old⟩

namespace Variant
variable (v : Variant)
abbrev header : Header := ⟨v.path, [v.name], 0, 0, v.old⟩
abbrev group : Datatype.Group v.header := ⟨fun _ => .variant v.names v.slots⟩
abbrev schema : Adapter.Schema := ⟨_, v.group⟩
abbrev tag := Fin v.names.length
abbrev root : Fin 1 := 0
abbrev self := v.header.self Fin.elim0 root
abbrev slot (c : v.tag) := Fin (v.slots c).arity
end Variant

open Variant (root)

/-- The actual library symbols will supply these operations. -/
structure Operations where
  map : (a b : HOL.Pointed) → (a.carrier → b.carrier) → List a.carrier → List b.carrier
  concat : (a : HOL.Pointed) → List (List a.carrier) → List a.carrier
  append : (a : HOL.Pointed) → List a.carrier → List a.carrier → List a.carrier

def standard : Operations := ⟨fun _ _ => List.map, fun _ => List.flatten, fun _ => (· ++ ·)⟩

/-- Read an existing item, a direct child, a list of children, or
the second components of a labeled list. -/
inductive Read (v : Variant) (b : Ty 0) : Field v.header → Type where
  | item (a : v.header.Atom) (eq : a.val.erase Fin.elim0 = b) : Read v b (.atom a)
  | child : Read v b (.member root)
  | each : Read v b (.list (.member root))
  | paired (a : v.header.Atom) : Read v b (.list (.prod (.atom a) (.member root)))

variable {v : Variant} {b : Ty 0} {s : Field v.header} {I : TypeModel} (δ : TyEnv 0)

instance : Subsingleton (Read v b s) := ⟨by intro x y; cases x <;> cases y <;> rfl⟩
instance : DecidableEq (Read v b s) := fun x y => .isTrue (Subsingleton.elim x y)

/-- Apply the original traversal to the original children. -/
def Read.eval (ops : Operations) (f : Val δ v.self → List (Val δ b)) :
    {s : Field v.header} → Read v b s → Val δ (s.type Fin.elim0) → List (Val δ b)
  | _, .item _ eq, x => [eq ▸ x]
  | _, .child, x => f x
  | _, .each, xs => ops.concat (b.denote δ) (ops.map (v.self.denote δ) (b.list.denote δ) f xs)
  | _, .paired a, xs =>
    let pair := (a.val.erase Fin.elim0).prod v.self
    let ys := ops.map (pair.denote δ) (v.self.denote δ) Prod.snd xs
    ops.concat (b.denote δ) (ops.map (v.self.denote δ) (b.list.denote δ) f ys)

/-- Interpret a slot after recursive children have been replaced by
their fold results. -/
def Read.folded : {s : Field v.header} → Read v b s →
    s.Result (v.header.values I Fin.elim0 δ) (fun _ => List (Val δ b)) → List (Val δ b)
  | _, .item _ eq, x => [eq ▸ x]
  | _, .child, xs => xs
  | _, .each, xss => List.flatten xss
  | _, .paired _, pairs => (List.map Prod.snd pairs).flatten

inductive Clause (v : Variant) (b : Ty 0) (c : v.tag) where
  | nil
  | slot (j : v.slot c) (read : Read v b ((v.slots c).field j))
  | append (x y : Clause v b c)
  deriving DecidableEq

variable {c : v.tag}
abbrev Inputs (v : Variant) (c : v.tag) := @Curried.Args _ I _ δ (v.group.args Fin.elim0 root c)

def Clause.eval (xs : Inputs (I := I) δ v c) (ops : Operations)
    (f : Val δ v.self → List (Val δ b)) : Clause v b c → List (Val δ b)
  | .nil => []
  | .slot j r => r.eval δ ops f (xs j)
  | .append x y => ops.append (b.denote δ) (x.eval xs ops f) (y.eval xs ops f)

def Clause.folded (xs : (j : v.slot c) →
    ((v.slots c).field j).Result (v.header.values I Fin.elim0 δ) (fun _ => List (Val δ b))) :
    Clause v b c → List (Val δ b)
  | .nil => []
  | .slot j r => r.folded δ (xs j)
  | .append x y => x.folded xs ++ y.folded xs

def Read.children : {s : Field v.header} → Read v b s → Val δ (s.type Fin.elim0) → List (Val δ v.self)
  | _, .item .., _ => []
  | _, .child, x => [x]
  | _, .each, xs => xs
  | _, .paired _, xs => List.map Prod.snd xs

/-- The recursive arguments actually used by a clause, in order and
with multiplicity. Unused recursive slots contribute no children. -/
def Clause.children (xs : Inputs (I := I) δ v c) : Clause v b c → List (Val δ v.self)
  | .nil => []
  | .slot j r => r.children δ (xs j)
  | .append x y => x.children xs ++ y.children xs

structure Program where
  variant : Variant
  item : Ty 0
  clauses : (c : variant.tag) → Clause variant item c

namespace Program
variable (p : Program)
abbrev type := p.variant.self.arr p.item.list
abbrev scheme : Scheme := ⟨0, p.type⟩

def algebra : p.variant.group.Algebra (p.variant.header.values I Fin.elim0 δ) (fun _ => List (Val δ p.item)) :=
  fun _ c xs => (p.clauses c).folded δ xs

variable (h : p.variant.group.Realizes I)
def run : Val δ p.type :=
  fun x => h.fold (R := fun _ => List (@Val 0 I δ p.item)) Fin.elim0 δ (p.algebra δ) root x

/-- Each constructor on arbitrary field values satisfies its own
equation using the linked operations. -/
def Equations (ops : Operations) (f : Val δ p.type) : Prop :=
  ∀ c xs, f (h.make Fin.elim0 δ root c xs) = (p.clauses c).eval δ xs ops f

end Program
end Silmaril.Logic.Lem.Recursion.Nominal.Collect
