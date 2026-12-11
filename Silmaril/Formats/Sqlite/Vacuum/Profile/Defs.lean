module

public import Silmaril.Formats.Sqlite.File.Operation.Defs

/-! # VACUUM admission profiles as a refinement lattice

A VACUUM implementation has two independent parts: the byte-level rebuild
algorithm, and the class of source files it is willing to handle. `Profile`
models the second part as a set of allowed `Feature`s. Refinement is inclusion
of allowed features; moving upward in the lattice widens admission.

The lattice is deliberately about **support**, not correctness. A profile may
allow a feature such as freelist pages or auto-vacuum pages; that only says a
tool has code for that case. It does not say the source is structurally valid,
that a logical schema interpretation agrees, or that a rebuild preserves any
observation. Those claims are separate operations and proofs.

`gate` is the executable profile check used by tools: it either returns the
already-computed pure value, or reports which required features the profile did
not admit. `Profile/Thms.lean` proves that widening a profile admits at least
the old inputs and does not change the gated result on bytes the old profile
already admitted. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Vacuum

open Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.File.Operation (ByteSnapshot Outcome)

/-- Features a VACUUM source may require from an implementation. -/
inductive Feature where
  | emptyDatabase
  | initializedDatabase
  | rollbackJournalHeader
  | walHeader
  | reservedTailBytes
  | freelistPages
  | autoVacuumPointerMaps
  | trailingPhysicalPages
  | interiorTablePages
  | overflowPages
  | indexBtrees
  | withoutRowidTables
  | virtualTables
  deriving DecidableEq, Repr

/-- The finite feature list, used for executable diagnostics. -/
def allFeatures : List Feature := [
  .emptyDatabase,
  .initializedDatabase,
  .rollbackJournalHeader,
  .walHeader,
  .reservedTailBytes,
  .freelistPages,
  .autoVacuumPointerMaps,
  .trailingPhysicalPages,
  .interiorTablePages,
  .overflowPages,
  .indexBtrees,
  .withoutRowidTables,
  .virtualTables]

/-- The features required by one source file or one planned operation. -/
abbrev Requirements := Feature → Bool

/-- A support profile is a set of features the implementation admits. -/
structure Profile where
  allows : Feature → Bool

namespace Profile

/-- `p.Refines q` means `q` is at least as wide as `p`: every feature admitted
by `p` is also admitted by `q`. -/
def Refines (p q : Profile) : Prop := ∀ feature, p.allows feature = true → q.allows feature = true

/-- A profile admits a set of requirements when every required feature is
allowed. -/
def Admits (profile : Profile) (requirements : Requirements) : Prop :=
  ∀ feature, requirements feature = true → profile.allows feature = true

instance (profile : Profile) (requirements : Requirements) : Decidable (profile.Admits requirements) := by
  unfold Admits
  refine decidable_of_iff
    ((requirements .emptyDatabase = true → profile.allows .emptyDatabase = true) ∧
      (requirements .initializedDatabase = true → profile.allows .initializedDatabase = true) ∧
      (requirements .rollbackJournalHeader = true → profile.allows .rollbackJournalHeader = true) ∧
      (requirements .walHeader = true → profile.allows .walHeader = true) ∧
      (requirements .reservedTailBytes = true → profile.allows .reservedTailBytes = true) ∧
      (requirements .freelistPages = true → profile.allows .freelistPages = true) ∧
      (requirements .autoVacuumPointerMaps = true → profile.allows .autoVacuumPointerMaps = true) ∧
      (requirements .trailingPhysicalPages = true → profile.allows .trailingPhysicalPages = true) ∧
      (requirements .interiorTablePages = true → profile.allows .interiorTablePages = true) ∧
      (requirements .overflowPages = true → profile.allows .overflowPages = true) ∧
      (requirements .indexBtrees = true → profile.allows .indexBtrees = true) ∧
      (requirements .withoutRowidTables = true → profile.allows .withoutRowidTables = true) ∧
      (requirements .virtualTables = true → profile.allows .virtualTables = true)) ?_
  constructor
  · intro h feature
    rcases h with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    cases feature <;> assumption
  · intro h
    exact ⟨h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, h _⟩

/-- The empty profile, useful as the bottom element of the support lattice. -/
def bottom : Profile := ⟨fun _ => false⟩

/-- The profile that admits every listed feature. This is the intended
read-only/native-coverage target before any in-place VACUUM work is enabled. -/
def top : Profile := ⟨fun _ => true⟩

/-- Intersection of admitted features. -/
def meet (p q : Profile) : Profile := ⟨fun feature => p.allows feature && q.allows feature⟩

/-- Union of admitted features. -/
def join (p q : Profile) : Profile := ⟨fun feature => p.allows feature || q.allows feature⟩

/-- A first-slice profile matching a compact leaf-table-only VACUUM tool. -/
def leafTableSlice : Profile := ⟨fun
  | .emptyDatabase => true
  | .initializedDatabase => true
  | .rollbackJournalHeader => true
  | .walHeader => false
  | .reservedTailBytes => false
  | .freelistPages => false
  | .autoVacuumPointerMaps => false
  | .trailingPhysicalPages => false
  | .interiorTablePages => false
  | .overflowPages => false
  | .indexBtrees => false
  | .withoutRowidTables => false
  | .virtualTables => false⟩

/-- A leaf-table VACUUM source profile that also admits freelist pages. This
names the support capability needed by an out-of-place `VACUUM INTO` slice that
compacts leaf table roots and existing freelist pages.

This is still only a support profile. It does not assert the structural
conditions such a tool must separately check: ordinary table schema only, leaf
roots only, no overflow/interior/index pages, and live roots plus freelist pages
accounting for every relevant page exactly once. -/
def leafTableFreelistSlice : Profile := ⟨fun
  | .emptyDatabase => true
  | .initializedDatabase => true
  | .rollbackJournalHeader => true
  | .walHeader => false
  | .reservedTailBytes => false
  | .freelistPages => true
  | .autoVacuumPointerMaps => false
  | .trailingPhysicalPages => false
  | .interiorTablePages => false
  | .overflowPages => false
  | .indexBtrees => false
  | .withoutRowidTables => false
  | .virtualTables => false⟩

/-- The widened read-only target profile. It admits arbitrary database-file
features at the support-lattice level; tools still need separate structural,
logical and observation checks before publishing rebuilt bytes. -/
def arbitraryReadOnly : Profile := top

end Profile

/-- Missing feature diagnostics for a profile gate. -/
inductive Unsupported where
  | profile (missing : List Feature)
  deriving DecidableEq, Repr

/-- The features required by `requirements` and not allowed by `profile`. -/
def missing (profile : Profile) (requirements : Requirements) : List Feature :=
  allFeatures.filter fun feature => requirements feature && !profile.allows feature

/-- Gate an already-defined pure operation by a VACUUM support profile. The
profile controls only admission; the successful value is independent of the
profile. -/
def gate {α invalid : Type} (profile : Profile) (requirements : Requirements) (value : α) :
    Outcome α Unsupported invalid :=
  if profile.Admits requirements then .ok value else .unsupported (.profile (missing profile requirements))

/-- Requirements read from SQLite's generic file parser. These are intentionally
coarse: detailed b-tree, catalog and logical requirements are supplied by the
higher layers that traverse those structures. -/
def requirementsOfFile : File.DatabaseFile → Requirements
  | .empty => fun
    | .emptyDatabase => true
    | _ => false
  | .initialized image => fun
    | .initializedDatabase => true
    | .rollbackJournalHeader => image.header.readVersion = 1 && image.header.writeVersion = 1
    | .walHeader => image.header.readVersion = 2 || image.header.writeVersion = 2
    | .reservedTailBytes => image.header.reserved != 0
    | .freelistPages => image.header.freelistTrunk != 0 || image.header.freelistCount != 0
    | .autoVacuumPointerMaps => image.header.autoVacuum
    | .trailingPhysicalPages => image.physicalPageCount != image.pageCount
    | _ => false

/-- Admit bytes read-only, then apply a VACUUM support profile to the generic
file features. Parse failure remains `invalid`, not `unsupported`. -/
def admitReadOnly (profile : Profile) (snapshot : ByteSnapshot) :
    Outcome File.Operation.ReadOnlySnapshot Unsupported File.Operation.AdmissionInvalid :=
  match File.Operation.readOnlyAdmit snapshot with
  | .ok admitted => gate profile (requirementsOfFile admitted.file) admitted
  | .invalid diagnostic => .invalid diagnostic
  | .unsupported reason => nomatch reason
  | .io failure => .io failure

end Silmaril.Formats.Sqlite.Vacuum
