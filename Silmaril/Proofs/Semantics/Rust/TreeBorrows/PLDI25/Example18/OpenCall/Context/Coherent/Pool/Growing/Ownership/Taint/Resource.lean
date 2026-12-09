module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint.Physical

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint
open Example18
open Example18.OpenCall (Program seq)
open Iris Iris.BI Iris.Std.PartialMap Iris.Std.LawfulPartialMap

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [Resource GF]
variable {name : GName} {table : Table} {source next : Sparse.State}
variable {tag : Sparse.NumericTag} {loc : Location}
local bi (IProp GF)

/-- Allocate the empty source taint authority. -/
theorem init (source : Sparse.State) :
    ⊢ |==> ∃ name : GName, InterpAt (GF := GF) name ∅ source := by
  have allocate : ⊢ |==> ∃ name, Authority (GF := GF) name ∅ := ghost_map_alloc_empty
  imod allocate with ⟨%name, auth⟩
  imodintro
  iexists name
  iunfold InterpAt
  iframe auth
  iintro %key %present
  simp [Iris.Std.get?_empty] at present

/-- Look up the token using source authority, retaining both resources. -/
theorem lookup :
    ⊢ InterpAt (GF := GF) name table source ∗ Token name tag loc -∗
      ⌜Disabled source tag loc⌝ ∗ InterpAt name table source ∗ Token name tag loc := by
  iunfold InterpAt
  iintro ⟨⟨auth, #entries⟩, #token⟩
  have agreement : ⊢ Authority (GF := GF) name table -∗ Token name tag loc -∗
      ⌜get? table (tag, loc) = some ()⌝ := ghost_map_lookup
  ihave %found := agreement $$ auth token
  ihave ⟨_, %disabled⟩ := entries $$ %(tag, loc) %found
  iframe auth entries token %disabled

/-- The persistent token rules out a successful one-byte copy in the actual source. -/
theorem token_sound :
    ⊢ InterpAt (GF := GF) name table source ∗ Token name tag loc -∗
      ⌜source.copy ⟨loc, tag, 1⟩ = none⌝ ∗ InterpAt name table source ∗ Token name tag loc := by
  iintro context
  ihave ⟨%disabled, registry, token⟩ := lookup $$ context
  iframe registry token
  exact pure_intro (copy_none disabled)

/-- Insert established physical evidence, or reuse the persistent token
if the pair was already registered. -/
theorem insert (disabled : Disabled source tag loc) (frame : IProp GF) :
    ⊢ InterpAt (GF := GF) name table source ∗ frame ==∗
      Interp name source ∗ Token name tag loc ∗ frame := by
  iunfold InterpAt
  iintro ⟨⟨auth, #entries⟩, frame⟩
  cases found : get? table (tag, loc) with
  | some entry =>
    cases entry
    ihave ⟨#token, _⟩ := entries $$ %(tag, loc) %found
    imodintro
    iframe token frame
    iunfold Interp
    iexists table
    iunfold InterpAt
    iframe auth entries
  | none =>
    iunfold Authority at auth
    imod (ghost_map_insert_persist (tag, loc) () found) $$ auth with ⟨auth, #token⟩
    ihave #token : Token name tag loc $$ []
    · iunfold Token
      iexact token
    imodintro
    iframe token frame
    iunfold Interp
    iexists Iris.Std.insert table (tag, loc) ()
    iunfold InterpAt
    iunfold Authority
    iframe auth
    iintro %key %present
    by_cases same : (tag, loc) = key
    · subst key
      iframe token %disabled
    · rw [Iris.Std.get?_insert_ne same] at present
      iapply entries $$ %key %present

private theorem preserve_at (transport : ∀ {tag loc}, Disabled source tag loc → Disabled next tag loc) :
    InterpAt (GF := GF) name table source ⊢ InterpAt name table next := by
  iunfold InterpAt
  iintro ⟨auth, entries⟩
  iframe auth
  iintro %key %present
  ihave ⟨token, %disabled⟩ := entries $$ %key %present
  iframe token
  exact pure_intro (transport disabled)

/-- Transport the source authority through a successful literal store. -/
theorem store {program : Program} {whereWritten : Location} {via : Sparse.NumericTag}
    {value : Int} {tail : Source.Expr} {out : Thread}
    (actual : Activation.Step program source
      (seq (.write (.place ⟨whereWritten, via, 1⟩) (.val [.integer value])) tail) out next) :
    Interp (GF := GF) name source ⊢ Interp name next := by
  iunfold Interp
  iintro ⟨%table, registry⟩
  iexists table
  iapply (preserve_at (preserve_store actual)) $$ registry

/-- Register a newly disabled alias from a physical source write, leaving
earlier entries and unrelated Iris resources framed. -/
theorem register_store {program : Program} {via : Sparse.NumericTag}
    {value : Int} {tail : Source.Expr} {out : Thread}
    {tree : Sparse.Tree} {writer alias : Sparse.Item}
    (actual : Activation.Step program source
      (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer value])) tail) out next)
    (before : source.blocks loc.1 = some tree)
    (writerAt : tree.find? (fun i => i.info.tag == via) = some writer)
    (aliasAt : tree.find? (fun i => i.info.tag == tag) = some alias)
    (foreign : (accessRelation alias.info.path writer.info.path).isLocal = false)
    (nonIM : (alias.effective loc.2).permission ≠ .reservedIM)
    (issued : tag < source.nextTag) (frame : IProp GF) :
    ⊢ Interp (GF := GF) name source ∗ frame ==∗
      Interp name next ∗ Token name tag loc ∗ frame := by
  iintro ⟨registry, frame⟩
  iunfold Interp at registry
  icases registry with ⟨%table, registry⟩
  ihave registry := preserve_at (preserve_store actual) $$ registry
  iapply (insert (disabled_by_store actual before writerAt aliasAt foreign nonIM issued) frame) $$
    [$registry $frame]

/-- A physical free transports source taint, even when it removes the
allocation containing the original disabled witness. -/
theorem free {whereFreed : Location} {via : Sparse.NumericTag}
    (actual : PrefixHead (.free (.place ⟨whereFreed, via, 1⟩)) source (.val [.poison]) next []) :
    Interp (GF := GF) name source ⊢ Interp name next := by
  iunfold Interp
  iintro ⟨%table, registry⟩
  iexists table
  iapply (preserve_at (preserve_free actual)) $$ registry

/-- Read soundness for the existential interpretation used in a source world. -/
theorem sound :
    ⊢ Interp (GF := GF) name source ∗ Token name tag loc -∗
      ⌜source.copy ⟨loc, tag, 1⟩ = none⌝ ∗ Interp name source ∗ Token name tag loc := by
  iintro ⟨registry, token⟩
  iunfold Interp at registry
  icases registry with ⟨%table, registry⟩
  ihave ⟨%fails, registry, token⟩ := token_sound $$ [$registry $token]
  iframe token %fails
  iunfold Interp
  iexists table
  iexact registry

/-- Keep the same source authority and persistent tokens through a physical
transition of the supported family. The entailment can be framed. -/
theorem transport (step : PhysicalStep source next) :
    Interp (GF := GF) name source ⊢ Interp name next := by
  iunfold Interp
  iintro ⟨%table, registry⟩
  iexists table
  iapply (preserve_at (preserve step)) $$ registry


/-- Keep the exact registered-key map through a supported physical step. -/
theorem transport_at (step : PhysicalStep source next) :
    InterpAt (GF := GF) name table source ⊢ InterpAt name table next :=
  preserve_at (preserve step)

/-- The empty registry contains no physical evidence to transport. -/
theorem empty_at :
    InterpAt (GF := GF) name ∅ source ⊢ InterpAt name ∅ next :=
by
  iunfold InterpAt
  iintro ⟨auth, _⟩
  iframe auth
  iintro %key %found
  simp [Iris.Std.get?_empty] at found


end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.Taint
