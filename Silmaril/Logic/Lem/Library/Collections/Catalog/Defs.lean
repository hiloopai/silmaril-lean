module

public import Silmaril.Logic.Lem.Library.Collections.Types.Defs
public import Silmaril.Logic.Lem.Sugar.Sets.Defs
public import Silmaril.Logic.Lem.Classes.Adapter.Context
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Defs

/-! # External specifications of the six Lem collection modules -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections
open Core Classes
open Indreln.Source.Adapter (maybeTy)

inductive Op where
  | fold | empty | member | size | cases | union | insert
  | subset | proper | diff | inter | fromList | finite | choose
  | universal | toList | ordered | mapEmpty | mapInsert | lookup | graph
  | domain | range | deleteSwap | delete | mapUnion | map | mapi
  | entries | relId | closure | equalBy | emptyBy | memberBy | singletonBy
  | unionBy | subsetBy | properBy | bigunionBy | diffBy | interBy | mapBy
  | bindBy | findMin | findMax | fromListBy | sigmaBy | crossBy | mapEqualBy
  | mapEmptyBy | lookupBy | graphBy | domainBy | rangeBy | deleteBy | closureByEq
  | closureByCmp
  deriving DecidableEq, Repr

def catalog : List Op :=
  [.fold, .empty, .member, .size, .cases, .union, .insert,
   .subset, .proper, .diff, .inter, .fromList, .finite, .choose,
   .universal, .toList, .ordered, .mapEmpty, .mapInsert, .lookup, .graph,
   .domain, .range, .deleteSwap, .delete, .mapUnion, .map, .mapi,
   .entries, .relId, .closure, .equalBy, .emptyBy, .memberBy, .singletonBy,
   .unionBy, .subsetBy, .properBy, .bigunionBy, .diffBy, .interBy, .mapBy,
   .bindBy, .findMin, .findMax, .fromListBy, .sigmaBy, .crossBy, .mapEqualBy,
   .mapEmptyBy, .lookupBy, .graphBy, .domainBy, .rangeBy, .deleteBy, .closureByEq,
   .closureByCmp]

/-- HOL has ordinary source bodies for these two declarations. -/
def Op.external (o : Op) : Surface.Target → Bool
  | .isabelle => true
  | .hol => o != .delete && o != .relId
  | _ => false

structure Slot where
  owner : String
  name : String
  profile : Qualified
  ascii : Option String := none

def Slot.key (e : Slot) : List String := [e.owner, e.name]

local infixr:60 " ⇒ " => Ty.arr
local notation "a" => Ty.param 0
local notation "b" => Ty.param 1
local notation "c" => Ty.param 2

abbrev set {n} (x : Ty n) := Sugar.Sets.ty x
abbrev rel {n} (x : Ty n) := set (.prod x x)
abbrev ordering {n} : Ty n := .named ⟨["Basic_classes"], "ordering", 0, 0⟩ Fin.elim0 Fin.elim0
abbrev cmp {n} (x : Ty n) := x ⇒ x ⇒ ordering

def setType : Class := ⟨["Basic_classes", "SetType"], [("setElemCompare", cmp a)], false⟩
def mapKeyType : Class := ⟨["Map", "MapKeyType"], [("mapKeyCompare", cmp a)], false⟩
def eqType : Class := ⟨["Basic_classes", "Eq"], [("=", a ⇒ a ⇒ .bool), ("<>", a ⇒ a ⇒ .bool)], false⟩

def mkSlot (m x : String) (n : Nat) (qs : List (Requirement n)) (ty : Ty n)
    (ascii : Option String := none) : Slot := ⟨m, x, ⟨⟨n, ty⟩, qs⟩, ascii⟩

/-- Compare resolved profiles including class paths, fields and prefix order.
Transparent relation aliases must expand to sets of pairs. -/
def Op.slot : Op → Slot
  | .fold => mkSlot "Set_helpers" "fold" 2 [] ((a ⇒ b ⇒ b) ⇒ set a ⇒ b ⇒ b)
  | .empty => mkSlot "Set" "empty" 1 [⟨setType, 0⟩] (set a)
  | .member => mkSlot "Set" "IN" 1 [⟨setType, 0⟩] (a ⇒ set a ⇒ .bool) (some "member")
  | .size => mkSlot "Set" "size" 1 [⟨setType, 0⟩] (set a ⇒ .nat)
  | .cases => mkSlot "Set" "set_case" 2 [⟨setType, 0⟩] (set a ⇒ b ⇒ (a ⇒ b) ⇒ b ⇒ b)
  | .union => mkSlot "Set" "union" 1 [⟨setType, 0⟩] (set a ⇒ set a ⇒ set a)
  | .insert => mkSlot "Set" "insert" 1 [⟨setType, 0⟩] (a ⇒ set a ⇒ set a)
  | .subset => mkSlot "Set" "isSubsetOf" 1 [⟨setType, 0⟩] (set a ⇒ set a ⇒ .bool)
  | .proper => mkSlot "Set" "isProperSubsetOf" 1 [⟨setType, 0⟩] (set a ⇒ set a ⇒ .bool)
  | .diff => mkSlot "Set" "difference" 1 [⟨setType, 0⟩] (set a ⇒ set a ⇒ set a)
  | .inter => mkSlot "Set" "intersection" 1 [⟨setType, 0⟩] (set a ⇒ set a ⇒ set a)
  | .fromList => mkSlot "Set" "fromList" 1 [⟨setType, 0⟩] (.list a ⇒ set a)
  | .finite => mkSlot "Set" "finite" 1 [⟨setType, 0⟩] (set a ⇒ .bool)
  | .choose => mkSlot "Set_extra" "choose" 1 [⟨setType, 0⟩] (set a ⇒ a)
  | .universal => mkSlot "Set_extra" "universal" 1 [⟨setType, 0⟩] (set a)
  | .toList => mkSlot "Set_extra" "toList" 1 [⟨setType, 0⟩] (set a ⇒ .list a)
  | .ordered => mkSlot "Set_extra" "toOrderedListBy" 1 [] ((a ⇒ a ⇒ .bool) ⇒ set a ⇒ .list a)
  | .mapEmpty => mkSlot "Map" "empty" 2 [⟨mapKeyType, 0⟩] (mapTy a b)
  | .mapInsert => mkSlot "Map" "insert" 2 [⟨mapKeyType, 0⟩] (a ⇒ b ⇒ mapTy a b ⇒ mapTy a b)
  | .lookup => mkSlot "Map" "lookup" 2 [⟨mapKeyType, 0⟩] (a ⇒ mapTy a b ⇒ maybeTy b)
  | .graph => mkSlot "Map" "toSet" 2 [⟨mapKeyType, 0⟩, ⟨setType, 0⟩, ⟨setType, 1⟩]
      (mapTy a b ⇒ set (.prod a b))
  | .domain => mkSlot "Map" "domain" 2 [⟨mapKeyType, 0⟩, ⟨setType, 0⟩] (mapTy a b ⇒ set a)
  | .range => mkSlot "Map" "range" 2 [⟨mapKeyType, 0⟩, ⟨setType, 1⟩] (mapTy a b ⇒ set b)
  | .deleteSwap => mkSlot "Map" "deleteSwap" 2 [⟨mapKeyType, 0⟩] (mapTy a b ⇒ a ⇒ mapTy a b)
  | .delete => mkSlot "Map" "delete" 2 [⟨mapKeyType, 0⟩] (a ⇒ mapTy a b ⇒ mapTy a b)
  | .mapUnion => mkSlot "Map" "union" 2 [⟨mapKeyType, 0⟩] (mapTy a b ⇒ mapTy a b ⇒ mapTy a b)
  | .map => mkSlot "Map" "map" 3 [⟨mapKeyType, 0⟩] ((b ⇒ c) ⇒ mapTy a b ⇒ mapTy a c)
  | .mapi => mkSlot "Map" "mapi" 3 [⟨mapKeyType, 0⟩] ((a ⇒ b ⇒ c) ⇒ mapTy a b ⇒ mapTy a c)
  | .entries => mkSlot "Map_extra" "toList" 2 [⟨mapKeyType, 0⟩] (mapTy a b ⇒ .list (.prod a b))
  | .relId => mkSlot "Relation" "relId" 1 [⟨setType, 0⟩, ⟨eqType, 0⟩] (rel a)
  | .closure => mkSlot "Relation" "transitiveClosure" 1 [⟨setType, 0⟩, ⟨eqType, 0⟩] (rel a ⇒ rel a)
  | .equalBy => mkSlot "Set" "setEqualBy" 1 [] (cmp a ⇒ set a ⇒ set a ⇒ .bool)
  | .emptyBy => mkSlot "Set" "emptyBy" 1 [] (cmp a ⇒ set a)
  | .memberBy => mkSlot "Set" "memberBy" 1 [] (cmp a ⇒ a ⇒ set a ⇒ .bool)
  | .singletonBy => mkSlot "Set" "singletonBy" 1 [] (cmp a ⇒ a ⇒ set a)
  | .unionBy => mkSlot "Set" "unionBy" 1 [] (cmp a ⇒ set a ⇒ set a ⇒ set a)
  | .subsetBy => mkSlot "Set" "isSubsetOfBy" 1 [] (cmp a ⇒ set a ⇒ set a ⇒ .bool)
  | .properBy => mkSlot "Set" "isProperSubsetOfBy" 1 [] (cmp a ⇒ set a ⇒ set a ⇒ .bool)
  | .bigunionBy => mkSlot "Set" "bigunionBy" 1 [] (cmp a ⇒ set (set a) ⇒ set a)
  | .diffBy => mkSlot "Set" "differenceBy" 1 [] (cmp a ⇒ set a ⇒ set a ⇒ set a)
  | .interBy => mkSlot "Set" "intersectionBy" 1 [] (cmp a ⇒ set a ⇒ set a ⇒ set a)
  | .mapBy => mkSlot "Set" "mapBy" 2 [] (cmp b ⇒ (a ⇒ b) ⇒ set a ⇒ set b)
  | .bindBy => mkSlot "Set" "bigunionMapBy" 2 [] (cmp b ⇒ (a ⇒ set b) ⇒ set a ⇒ set b)
  | .findMin => mkSlot "Set" "findMin" 1 [⟨setType, 0⟩, ⟨eqType, 0⟩] (set a ⇒ maybeTy a)
  | .findMax => mkSlot "Set" "findMax" 1 [⟨setType, 0⟩, ⟨eqType, 0⟩] (set a ⇒ maybeTy a)
  | .fromListBy => mkSlot "Set" "fromListBy" 1 [] (cmp a ⇒ .list a ⇒ set a)
  | .sigmaBy => mkSlot "Set" "sigmaBy" 2 [] (cmp (.prod a b) ⇒ set a ⇒ (a ⇒ set b) ⇒ set (.prod a b))
  | .crossBy => mkSlot "Set" "crossBy" 2 [] (cmp (.prod a b) ⇒ set a ⇒ set b ⇒ set (.prod a b))
  | .mapEqualBy => mkSlot "Map" "mapEqualBy" 2 []
      ((a ⇒ a ⇒ .bool) ⇒ (b ⇒ b ⇒ .bool) ⇒ mapTy a b ⇒ mapTy a b ⇒ .bool)
  | .mapEmptyBy => mkSlot "Map" "emptyBy" 2 [] (cmp a ⇒ mapTy a b)
  | .lookupBy => mkSlot "Map" "lookupBy" 2 [] (cmp a ⇒ a ⇒ mapTy a b ⇒ maybeTy b)
  | .graphBy => mkSlot "Map" "toSetBy" 2 [] (cmp (.prod a b) ⇒ mapTy a b ⇒ set (.prod a b))
  | .domainBy => mkSlot "Map" "domainBy" 2 [] (cmp a ⇒ mapTy a b ⇒ set a)
  | .rangeBy => mkSlot "Map" "rangeBy" 2 [] (cmp b ⇒ mapTy a b ⇒ set b)
  | .deleteBy => mkSlot "Map" "deleteBy" 2 [] (cmp a ⇒ a ⇒ mapTy a b ⇒ mapTy a b)
  | .closureByEq => mkSlot "Relation" "transitiveClosureByEq" 1 [] ((a ⇒ a ⇒ .bool) ⇒ rel a ⇒ rel a)
  | .closureByCmp => mkSlot "Relation" "transitiveClosureByCmp" 1 [] (cmp (.prod a a) ⇒ rel a ⇒ rel a)

/-- Preserve every class identity and its position, including when all
of its methods are inactive on this target. -/
def project (ctx : Classes.Adapter.Context) (q : Qualified) : Qualified :=
  ⟨q.plain, q.needs.map fun r => ⟨ctx.carrierClass r.cls, r.param⟩⟩

/-- The pinned set and map comparisons select only OCaml and Coq. The
linker verifies the projection against the actual class inventory. -/
abbrev Op.profile (o : Op) := project {erased := [setType, mapKeyType]} o.slot.profile

/-- Interpretations of the unconstrained operation. Class evidence remains
in the public type. Prover primitives use extensional equality. -/
abbrev Op.Value (o : Op) (D : TypeModel) :=
  (δ : TyEnv o.profile.plain.arity) → @Val _ D δ o.profile.plain.body

/-- Missing imports remain errors even if the type has an inhabitant. -/
abbrev Supply (D : TypeModel) := (o : Op) → Option (o.Value D)

end Silmaril.Logic.Lem.Library.Collections
