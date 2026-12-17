module

public import Silmaril.SSA.BasePreservation.ObservationRelay.Thms

/-! # Recursive pointer return and a guard after allocation

Independent examples in Neel Krishnaswami's refined base calculus.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section
namespace SSA.BasePreservation.ObservationRelay.Example
open Ref SSA.Std BaseStructure Escape

variable (N : Type) [DecidableEq N] [Infinite N]

abbrev Key : sig.LTy := .arr Addr
abbrev Out : sig.LTy := .arr Coarse.Data

/-- The first block calls the second through the feedback stoup.
The second observes a cell with unspecified pointer contents, reads it,
frees the cell and returns the contents to the outer exit. -/
def body (Γ : Ctx sig) : RTm (model N) Γ (.prod Out (.prod Key Key)) (.lab (.prod Key Key)) :=
  .pair (.snd (.snd .stoup)) (.slet (.fst .stoup) (.lam (Coarse.inspect N .z)))

/-- Generate a name, allocate a cell containing its pointer and call the
first block with the cell key. The two names have different roles. -/
def program (Γ : Ctx sig) : RTm (model N) Γ Out .reg :=
  .slet (.fst (.fix .stoup (body N Γ)))
    (.new (.op .alloc (Weakening.ptr .z) (.app .stoup (.var .z))))

/-- The owned input and output heaps are empty. Only the pointer escapes. -/
def code : Parameters.Code N [] := { Coarse.code N with c := program N [] }

end SSA.BasePreservation.ObservationRelay.Example

namespace SSA.BasePreservation.ObservationRelay.FreshReply
open Ref SSA.Std BaseStructure.Standard Escape

variable (N : Type) [DecidableEq N] [Infinite N]

/-- The context holds an old location and the allocation reply. -/
def raw : Assn (model N) [Addr, Addr] := ((specs N).sp .alloc).postAt (numT 0) .unit

/-- Check that the cell is present and its key differs from the old location. -/
def guard : RTm (model N) [Addr, Addr] (.arr .unit) .reg :=
  .observe .unit ((raw N).and .fresh).wk (.app .stoup .unit)

/-- Start with one location in scope and allocate a cell containing zero. -/
def program : RTm (model N) [Addr] (.arr .unit) .reg :=
  .op .alloc (numT 0) (guard N)

end SSA.BasePreservation.ObservationRelay.FreshReply
