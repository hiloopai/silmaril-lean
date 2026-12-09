module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Control
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Store
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Activate

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed

open OpenCall (Program seq)
open Iris Iris.Algebra Iris.Std.PartialMap

attribute [local instance] lexOrd

section Physical

variable {program : Program} {s s' : Sparse.State} {loc : Location}
variable {tag : Sparse.NumericTag} {stored : Int} {tail : Source.Expr} {out : Thread}
variable {old : Sparse.Scalar}

/-- Invert the physical store and restore the live protected writer and its active shape. -/
theorem active_after_store
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (control : ActiveControl s loc tag old) : ActiveControl s' loc tag (.integer stored) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.active_after_store actual control

/-- The checked protected Reserved write establishes Active control. -/
theorem reserved_after_store
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (control : ReservedControl s loc tag old) : ActiveControl s' loc tag (.integer stored) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.reserved_after_store actual control

/-- Restore the physical local root and the newly written scalar. -/
theorem local_after_store
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (control : LocalRootControl s loc tag old) : LocalRootControl s' loc tag (.integer stored) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.local_after_store actual control

end Physical

variable {tags : Table} {ms mt : HeapView.Map} {t s s' : Sparse.State}
variable {loc : Location} {tag : Sparse.NumericTag} {old : Sparse.Scalar} {stored : Int}
variable {kind : Kind} {program : Program} {tail : Source.Expr} {out : Thread}

/-- All distinct tag/block keys retain their exact source lookup. -/
theorem untouched {key : HeapView.Key} (apart : (tag, loc.1) ≠ key) :
    get? (writeByte ms tag loc (.integer stored)) key = get? ms key :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.untouched apart

/-- Restore the mixed physical interpretation with one source entry replaced. -/
theorem restore (held : Interpretation tags mt ms t s)
    (separated : PrivateSeparated tags ms tag loc.1)
    (writer : get? tags tag = some kind) (writable : kind = .localTag ∨ kind = .active)
    (selected : get? ms (tag, loc.1) = some (byteAt loc.2 old))
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s') :
    Interpretation tags mt (writeByte ms tag loc (.integer stored)) t s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.restore held separated writer writable selected actual

/-- Every represented public item at the written byte is initialized Disabled afterward. -/
theorem alias_disabled {other : Sparse.NumericTag} {value : Sparse.Scalar} {tree : Sparse.Tree}
    {item : Sparse.Item} (held : Interpretation tags mt ms t s)
    (publicKind : get? tags other = some .publicTag) (byte : viewByte ms other loc = some value)
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (atBlock : s'.blocks loc.1 = some tree) (member : item ∈ tree) (tagAt : item.info.tag = other) :
    item.effective loc.2 = ⟨.initialized, .disabled⟩ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.alias_disabled held publicKind byte actual atBlock member tagAt

section Iris

variable {GF : BundledGFunctors} [Resource GF] [HeapView.Resource GF]
variable {tagName targetName sourceName : GName}

local bi (IProp GF)

/-- With one source authority, consume the old selected full fragment, write its new content, and retain the tag, target view, and any compatible Iris frame. -/
theorem store
    (separated : PrivateSeparated tags ms tag loc.1) (writable : kind = .localTag ∨ kind = .active)
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer stored])) tail) out s')
    (frame : IProp GF) :
    ⊢ Views tagName targetName sourceName tags mt ms t s ∗ Fragment tagName tag kind ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 old) ∗ frame ==∗
      Views tagName targetName sourceName tags mt (writeByte ms tag loc (.integer stored)) t s' ∗
        Fragment tagName tag kind ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer stored)) ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.store separated writable actual frame

end Iris

section Activation

variable {tags : Table} {mt ms : HeapView.Map} {t s t' s' : Sparse.State}
variable {loc : Location} {tag : Sparse.NumericTag}
variable {targetOld sourceOld : Sparse.Scalar} {targetValue sourceValue : Int}
variable {targetProgram sourceProgram : Program} {targetTail sourceTail : Source.Expr}
variable {targetOut sourceOut : Thread}

/-- The selected writer has the Active kind after activation. -/
theorem kind_activated : get? (activateKind tags tag) tag = some .active :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.kind_activated

/-- Other authoritative kind lookups are unchanged. -/
theorem kind_untouched {other : Sparse.NumericTag} (apart : other ≠ tag) :
    get? (activateKind tags tag) other = get? tags other :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.kind_untouched apart

/-- The same private separation policy holds after replacing the writer kind and view. -/
theorem activation_separated (separated : PrivateSeparated tags ms tag loc.1) :
    PrivateSeparated (activateKind tags tag) (writeByte ms tag loc (.integer sourceValue)) tag loc.1 :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.activation_separated separated

/-- Restore the mixed interpretation and derive public-alias status from both physical stores. -/
theorem restore_activation (held : Interpretation tags mt ms t s)
    (separatedT : PrivateSeparated tags mt tag loc.1) (separatedS : PrivateSeparated tags ms tag loc.1)
    (writer : get? tags tag = some .reserved)
    (selectedT : get? mt (tag, loc.1) = some (byteAt loc.2 targetOld))
    (selectedS : get? ms (tag, loc.1) = some (byteAt loc.2 sourceOld))
    (targetStep : Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail) targetOut t')
    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s') :
    Interpretation (activateKind tags tag) (writeByte mt tag loc (.integer targetValue))
      (writeByte ms tag loc (.integer sourceValue)) t' s' ∧
      PublicAliasesDisabled tags mt loc t' ∧ PublicAliasesDisabled tags ms loc s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.restore_activation held separatedT separatedS writer selectedT selectedS targetStep sourceStep

variable {GF : BundledGFunctors} [Resource GF] [HeapView.Resource GF]
variable {tagName targetName sourceName : GName}

local bi (IProp GF)

/-- Update the Reserved tag and both selected full heaplets under one framed Iris update. -/
theorem activate
    (separatedT : PrivateSeparated tags mt tag loc.1) (separatedS : PrivateSeparated tags ms tag loc.1)
    (targetStep : Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail) targetOut t')
    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s')
    (frame : IProp GF) :
    ⊢ Views tagName targetName sourceName tags mt ms t s ∗ Fragment tagName tag .reserved ∗
        ghost_map_elem targetName (.own 1) (tag, loc.1) (byteAt loc.2 targetOld) ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 sourceOld) ∗ frame ==∗
      ⌜PublicAliasesDisabled tags mt loc t' ∧ PublicAliasesDisabled tags ms loc s'⌝ ∗
        Views tagName targetName sourceName (activateKind tags tag)
          (writeByte mt tag loc (.integer targetValue)) (writeByte ms tag loc (.integer sourceValue)) t' s' ∗
        Fragment tagName tag .active ∗
        ghost_map_elem targetName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer targetValue)) ∗
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer sourceValue)) ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.activate separatedT separatedS targetStep sourceStep frame

end Activation

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed
