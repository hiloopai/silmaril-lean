module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Suffix.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public

open Iris Iris.BI
open Iris.Std.PartialMap

abbrev Table := CallResource.Calls Unit
abbrev Resource (GF : BundledGFunctors) := GhostMapG GF CallId Unit CallResource.Calls

/-- The ID was issued on both sides and is absent from both live-call sets. -/
def Dead (t s : Sparse.State) (c : CallId) : Prop :=
  c ∉ t.calls ∧ c ∉ s.calls ∧ c < t.nextCall ∧ c < s.nextCall

/-- Exact counter and non-revival conditions used by frozen `pub_cid_interp_preserve`. -/
structure Preserves (before after : Sparse.State) : Prop where
  counter : before.nextCall ≤ after.nextCall
  live {c : CallId} : c ∈ after.calls → before.nextCall ≤ c ∨ c ∈ before.calls

variable {GF : BundledGFunctors} [Resource GF]
local bi (IProp GF)

def Authority (name : GName) (table : Table) : IProp GF :=
  ghost_map_auth name (.own 1) table

/-- The discarded unit fragment for one public call ID. -/
def Token (name : GName) (c : CallId) : IProp GF :=
  ghost_map_elem (H := CallResource.Calls) name .discard c ()

instance (name : GName) (c : CallId) : Persistent (Token (GF := GF) name c) := by
  unfold Token
  infer_instance

variable [CallResource.Resource GF]

/-- The full empty fragment is held by the registry while the call is live. -/
def Status (calls : GName) (t s : Sparse.State) (c : CallId) : IProp GF :=
  iprop(⌜Dead t s c⌝ ∨ CallResource.Fragment calls c ∅)

def Entries (name calls : GName) (table : Table) (t s : Sparse.State) : IProp GF :=
  iprop([∗map] c ↦ _unit ∈ table, Status calls t s c ∗ Token name c)

def InterpAt (name calls : GName) (table : Table) (t s : Sparse.State) : IProp GF :=
  iprop(Authority name table ∗ Entries name calls table t s)

/-- Frozen public-call interpretation, indexed by the existing call authority's name. -/
def Interp (name calls : GName) (t s : Sparse.State) : IProp GF :=
  iprop(∃ table : Table, InterpAt name calls table t s)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public
