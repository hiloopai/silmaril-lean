module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Control
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed.Store
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed
open Iris Iris.Algebra Iris.Std Iris.Std.PartialMap Iris.BI ProofMode

attribute [local instance] lexOrd

variable {tags : Table} {mt ms : HeapView.Map} {t s t' s' : Sparse.State}
variable {loc : Location} {tag : Sparse.NumericTag}
variable {targetOld sourceOld : Sparse.Scalar} {targetValue sourceValue : Int}
variable {targetProgram sourceProgram : Program} {targetTail sourceTail : Source.Expr}
variable {targetOut sourceOut : Thread}

theorem kind_activated : get? (activateKind tags tag) tag = some .active :=
  get?_insert_eq rfl

theorem kind_untouched {other : Sparse.NumericTag} (apart : other ≠ tag) :
    get? (activateKind tags tag) other = get? tags other :=
  get?_insert_ne (Ne.symm apart)

theorem activation_separated (separated : PrivateSeparated tags ms tag loc.1) :
    PrivateSeparated (activateKind tags tag) (writeByte ms tag loc (.integer sourceValue)) tag loc.1 := by
  intro other bytes different found
  have apart : (tag, loc.1) ≠ (other, loc.1) := fun h =>
    different (congrArg Prod.fst h).symm
  rw [kind_untouched different]
  exact separated different ((untouched apart).symm.trans found)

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
      PublicAliasesDisabled tags mt loc t' ∧ PublicAliasesDisabled tags ms loc s' := by
  have target := reserved_after_store targetStep (held.target.control writer (selected_byte selectedT))
  have source := reserved_after_store sourceStep (held.source.control writer (selected_byte selectedS))
  refine ⟨⟨?_,
    restore_side held.target separatedT kind_activated kind_untouched selectedT targetStep target,
    restore_side held.source separatedS kind_activated kind_untouched selectedS sourceStep source,
    ?_⟩, ?_, ?_⟩
  · intro observed kind found
    rw [store_counter targetStep, store_counter sourceStep]
    by_cases same : observed = tag
    · subst observed
      exact held.fresh writer
    · exact held.fresh ((kind_untouched same).symm.trans found)
  · intro observed atLoc
    exact (same_domain selectedT observed atLoc).trans
      ((held.domains observed atLoc).trans (same_domain selectedS observed atLoc).symm)
  · intro other value tree item publicAt byte atBlock member tagAt
    exact projected_alias_disabled held.target publicAt byte targetStep atBlock member tagAt
  · intro other value tree item publicAt byte atBlock member tagAt
    exact projected_alias_disabled held.source publicAt byte sourceStep atBlock member tagAt

section Iris

variable {GF : BundledGFunctors} [Resource GF] [HeapView.Resource GF]
variable {tagName targetName sourceName : GName}

local bi (IProp GF)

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
        ghost_map_elem sourceName (.own 1) (tag, loc.1) (byteAt loc.2 (.integer sourceValue)) ∗ frame := by
  unfold Views writeByte activateKind
  iintro ⟨⟨%held, kinds, target, source⟩, fragment, targetFull, sourceFull, frame⟩
  ihave ⟨%writer, kinds, fragment⟩ := TagView.lookup $$ [$kinds $fragment]
  icombine target targetFull gives %atTarget
  icombine source sourceFull gives %atSource
  obtain ⟨next, aliases⟩ := restore_activation held separatedT separatedS writer atTarget atSource targetStep sourceStep
  imod TagView.update (next := .active)
    (show Kind.reserved ≠ .publicTag from fun h => Kind.noConfusion h) iprop(emp)
    $$ [$kinds $fragment] with ⟨kinds, fragment, _⟩
  imod ghost_map_update (byteAt loc.2 (.integer targetValue)) $$ target targetFull with ⟨target, targetFull⟩
  imod ghost_map_update (byteAt loc.2 (.integer sourceValue)) $$ source sourceFull with ⟨source, sourceFull⟩
  imodintro
  iframe kinds target source fragment targetFull sourceFull frame
  ipureintro
  exact ⟨aliases, next⟩

end Iris

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Mixed
