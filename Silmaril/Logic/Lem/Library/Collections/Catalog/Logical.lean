module

public import Silmaril.Logic.Lem.Library.Collections.Catalog.Executable
public import Silmaril.Logic.Lem.Library.Collections.Sets.Thms

/-! # Classical interpretations and the domains of partial collection operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections

/-- Dependencies of the mathematical interpretation for one external. -/
inductive Needs where
  | internal | maybeCodec | offDomain | foreign
  deriving DecidableEq, Repr

def Op.needs (t : Surface.Target) : Op → Needs
  | .lookup => .maybeCodec
  | .ordered => if t == .isabelle then .offDomain else .foreign
  | .choose | .size | .toList | .entries | .fold => .offDomain
  | .empty | .universal | .member | .union | .diff | .inter | .insert | .fromList
  | .subset | .proper | .finite | .cases | .mapEmpty | .mapInsert | .mapUnion
  | .delete | .deleteSwap | .domain | .graph | .range | .map | .mapi | .relId | .closure => .internal
  | _ => .foreign

namespace Carriers
open Core

variable {D : TypeModel} (h : Carriers D)

def elts {n} (δ : TyEnv n) (x : Ty n) (s : Val δ (set x)) : Set (Val δ x) :=
  Sets.elements (h.pred δ x s)

noncomputable def encode {n} (δ : TyEnv n) (x : Ty n) (s : Set (Val δ x)) : Val δ (set x) :=
  (h.pred δ x).symm (Sets.char s)

local notation "a" => Ty.param 0
local notation "b" => Ty.param 1
local notation "pair" => Ty.prod (Ty.param 0) (Ty.param 0)

noncomputable section

open Classical in
def insert : Op.insert.Value D := fun (δ : TyEnv 1) x s =>
  (h.pred δ a).symm (Sets.insert x (h.pred δ a s))

open Classical in
def fromList : Op.fromList.Value D := fun (δ : TyEnv 1) xs => (h.pred δ a).symm (Sets.fromList xs)

open Classical in
def subset : Op.subset.Value D := fun (δ : TyEnv 1) s u => decide (h.elts δ a s ⊆ h.elts δ a u)

open Classical in
def proper : Op.proper.Value D := fun (δ : TyEnv 1) s u => decide (h.elts δ a s ⊂ h.elts δ a u)

open Classical in
def finite : Op.finite.Value D := fun (δ : TyEnv 1) s => decide (h.elts δ a s).Finite

def cases : Op.cases.Value D := fun (δ : TyEnv 2) s => Sets.cases (h.elts δ a s)

open Classical in
def mapInsert : Op.mapInsert.Value D := fun (δ : TyEnv 2) k v m =>
  (h.table δ a b).symm (Map.insert k v (h.table δ a b m))

open Classical in
def delete : Op.delete.Value D := fun (δ : TyEnv 2) k m =>
  (h.table δ a b).symm (Map.delete k (h.table δ a b m))

def deleteSwap : Op.deleteSwap.Value D := fun δ m k => h.delete δ k m

def graph : Op.graph.Value D := fun (δ : TyEnv 2) m => h.encode δ (.prod a b) (Map.graph (h.table δ a b m))
def range : Op.range.Value D := fun (δ : TyEnv 2) m => h.encode δ b (Map.range (h.table δ a b m))

def relId : Op.relId.Value D := fun (δ : TyEnv 1) => h.encode δ pair {p | p.1 = p.2}

def closure : Op.closure.Value D := fun (δ : TyEnv 1) r =>
  h.encode δ pair (Sets.closure (h.elts δ pair r))

-- An explicit parameter supplies the result outside the stated domain.
open Classical in
def choose (off : Op.choose.Value D) : Op.choose.Value D := fun (δ : TyEnv 1) s =>
  if ne : (h.elts δ a s).Nonempty then Sets.choose ne else off δ s

open Classical in
def size (off : Op.size.Value D) : Op.size.Value D := fun (δ : TyEnv 1) s =>
  if (h.elts δ a s).Finite then (h.elts δ a s).ncard else off δ s

open Classical in
def toList (off : Op.toList.Value D) : Op.toList.Value D := fun (δ : TyEnv 1) s =>
  if fin : (h.elts δ a s).Finite then Sets.enumerate fin else off δ s

open Classical in
def ordered (off : Op.ordered.Value D) : Op.ordered.Value D := fun (δ : TyEnv 1) le s =>
  if fin : (h.elts δ a s).Finite then Sets.ordered fin le else off δ le s

open Classical in
def entries (off : Op.entries.Value D) : Op.entries.Value D := fun (δ : TyEnv 2) m =>
  if fin : (Map.graph (h.table δ a b m)).Finite then Sets.enumerate fin else off δ m

open Classical in
def fold (off : Op.fold.Value D) : Op.fold.Value D := fun (δ : TyEnv 2) f s z =>
  if fin : (h.elts δ a s).Finite then (Sets.enumerate fin).foldr f z else off δ f s z

/-- Extend the executable supply. On inputs with a specified result the
partial operations use the mathematical definitions. On other inputs
the caller must supply a totalization. Leave operations with no
prover meaning abstract, including HOL's ARB for ordered conversion. -/
def mathematical (t : Surface.Target) (r : Option (Indreln.Source.Adapter.Results D))
    (imports : Supply D) : Supply D
  | .insert => some h.insert
  | .fromList => some h.fromList
  | .subset => some h.subset
  | .proper => some h.proper
  | .finite => some h.finite
  | .cases => some h.cases
  | .mapInsert => some h.mapInsert
  | .delete => some h.delete
  | .deleteSwap => some h.deleteSwap
  | .graph => some h.graph
  | .range => some h.range
  | .relId => some h.relId
  | .closure => some h.closure
  | .choose => (imports .choose).map h.choose
  | .size => (imports .size).map h.size
  | .toList => (imports .toList).map h.toList
  | .ordered => if t == .isabelle then (imports .ordered).map h.ordered else imports .ordered
  | .entries => (imports .entries).map h.entries
  | .fold => (imports .fold).map h.fold
  | .lookup => h.executable t r .lookup
  | o => h.executable t r o <|> imports o

end
end Carriers
end Silmaril.Logic.Lem.Library.Collections
