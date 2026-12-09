module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Physical

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
open Iris Iris.Algebra Iris.Std.PartialMap Iris.BI ProofMode

variable {GF : BundledGFunctors} [Resource GF]
variable {name : GName} {table : Table} {c : CallId} {payload : Payload}

local bi (IProp GF)

theorem lookup :
    ⊢ Authority (GF := GF) name table ∗ Fragment name c payload -∗
      ⌜get? table c = some payload⌝ ∗ Authority name table ∗ Fragment name c payload := by
  unfold Authority Fragment
  iintro ⟨auth, fragment⟩
  icombine auth fragment gives %found
  iframe auth fragment %found

theorem exclusive {other : Payload} :
    ⊢ Fragment (GF := GF) name c payload -∗ Fragment name c other -∗ ⌜False⌝ := by
  unfold Fragment
  iintro first second
  ihave %different := ghost_map_elem_ne name c c (.own 1) payload other $$ first second
  ipureintro
  exact different rfl

theorem ensuring_access {t s : Sparse.State} {tag : Sparse.NumericTag} {loc : Location}
    (ensures : Ensures payload tag loc) :
    ⊢ World (GF := GF) name table t s ∗ Fragment name c payload -∗
      ⌜get? table c = some payload ∧ ProtectedAt t c tag loc ∧ ProtectedAt s c tag loc⌝ ∗
        World name table t s ∗ Fragment name c payload := by
  unfold World
  iintro ⟨⟨%held, auth⟩, fragment⟩
  ihave ⟨%found, auth, fragment⟩ := lookup $$ [$auth $fragment]
  have atAccess := And.intro found
    (And.intro (protected_of_lookup held.1 found ensures) (protected_of_lookup held.2 found ensures))
  iframe auth fragment %held %atAccess

theorem frame_writes {t s t' s' : Sparse.State} {loc : Location} {tag : Sparse.NumericTag}
    {targetValue sourceValue : Int} {targetProgram sourceProgram : Program}
    {targetTail sourceTail : Source.Expr} {targetOut sourceOut : Thread}
    (targetStep : Activation.Step targetProgram t
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer targetValue])) targetTail) targetOut t')
    (sourceStep : Activation.Step sourceProgram s
      (seq (.write (.place ⟨loc, tag, 1⟩) (.val [.integer sourceValue])) sourceTail) sourceOut s')
    (frame : IProp GF) :
    ⊢ World name table t s ∗ frame -∗ World name table t' s' ∗ frame := by
  unfold World
  iintro ⟨⟨%held, auth⟩, frame⟩
  have next := And.intro (interp_after_write targetStep held.1) (interp_after_write sourceStep held.2)
  iframe auth frame %next

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
