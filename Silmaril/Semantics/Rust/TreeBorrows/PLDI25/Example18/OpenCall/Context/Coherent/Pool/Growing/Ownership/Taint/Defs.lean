module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.HeapView.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Allocation.Defs

@[expose] public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint

open Iris Iris.BI
open Example18

/-- The frozen `disabled_tag` on an issued numeric tag. The block may be
absent, the tag may be absent from a present block, or an inclusive
ancestor may be disabled in practice at this byte. -/
def Disabled (s : Sparse.State) (tag : Sparse.NumericTag) (loc : Location) : Prop :=
  tag < s.nextTag ∧ match s.blocks loc.1 with
  | none => True
  | some tree =>
    let infos := tree.map Sparse.Item.info
    infos.any (fun info => info.tag == tag) = false ∨
      ∃ witness, ProtectedWrite.DisabledInPractice s.calls
        (tree.map (Sparse.Item.project loc.2)) (Sparse.tagPath infos tag) witness

attribute [local instance] lexOrd

abbrev Key := Sparse.NumericTag × Location
abbrev Keys (V : Type) := Std.ExtTreeMap Key V compare
abbrev Table := Keys Unit


abbrev Resource (GF : BundledGFunctors) := GhostMapG GF Key Unit Keys

variable {GF : BundledGFunctors} [Resource GF]
local bi (IProp GF)

def Authority (name : GName) (table : Table) : IProp GF :=
  ghost_map_auth name (.own 1) table

/-- Persistent source token for an issued tag at a specific signed offset. -/
def Token (name : GName) (tag : Sparse.NumericTag) (loc : Location) : IProp GF :=
  ghost_map_elem (H := Keys) name .discard (tag, loc) ()

instance (name : GName) (tag : Sparse.NumericTag) (loc : Location) :
    Persistent (Token (GF := GF) name tag loc) := by
  unfold Token
  infer_instance

/-- Source-only frozen interpretation, with an accessible persistent token
and physical evidence for each registered tag/location pair. -/
def InterpAt (name : GName) (table : Table) (source : Sparse.State) : IProp GF :=
  iprop(Authority name table ∗
    (∀ key : Key, ⌜Iris.Std.get? table key = some ()⌝ -∗
      Token name key.1 key.2 ∗ ⌜Disabled source key.1 key.2⌝))

def Interp (name : GName) (source : Sparse.State) : IProp GF :=
  iprop(∃ table : Table, InterpAt name table source)

/-- Source transitions currently covered by the taint interpretation.
The exit certificate describes the physical snapshot at every byte. -/
inductive PhysicalStep : Sparse.State → Sparse.State → Prop where
  | copy {s s' e e' spawned} : Source.CopyBindHead e s e' s' spawned → PhysicalStep s s'
  | store {s s' program loc via value tail out} :
      Activation.Step program s
        (OpenCall.seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer value])) tail) out s' →
      PhysicalStep s s'
  | free {s s' loc via} :
      PrefixHead (.free (.place ⟨loc, via, 1⟩)) s (.val [.poison]) s' [] →
      PhysicalStep s s'
  | retag {s s' whereAt old call} :
      Entry.retag s whereAt old call = some s' → PhysicalStep s s'
  | alloc {s s' program out} :
      Entry.Allocation.Head program (.alloc 1) s out s' [] → PhysicalStep s s'
  | close {s s' call out} {writer : Block → Int → Option Tag} :
      Example18.Step s (exit call) out s' →
      (∀ b tree, s.blocks b = some tree → ∀ off, ProtectorEnd.ActivatedExit
        (tree.map (Sparse.Item.project off)) s.calls call (writer b off)) →
      PhysicalStep s s'


end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint
