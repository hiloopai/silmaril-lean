module

public import Silmaril.SSA.HeapWeakening.Thms

/-! # A fresh-only observation in a recursive block

New example in **Neel Krishnaswami**'s base calculus.
See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section
namespace SSA.HeapWeakening.Example
open Ref SSA.Std BaseStructure.Standard BasePreservation Escape

variable (N : Type) [DecidableEq N] [Infinite N]

abbrev Return : sig.LTy := .arr .unit
abbrev Blocks : sig.LTy := .prod Return Return

/-- A singleton numbered cell at the witness. The old parameter is an address. -/
def cell : Assn (model N) [Addr, Addr] := ((specs N).sp .alloc).postAt (numT 0) .unit

/-- Check that the reply is fresh and that *some* key fresh for the old
parameter holds zero. The key need not equal the reply. -/
def offer : Assn (model N) [.unit, Addr, Addr] :=
  Assn.fresh.wk.and (((freshExit (cell N).wk).subst .unit).wk.wk)

/-- With both blocks available, choose between them after the observation. -/
def guard : RTm (model N) [Addr, Addr] Blocks .reg :=
  .observe .unit (offer N) (.op .ch .unit
    (.case (.var .z) (.app (.fst .stoup) .unit) (.app (.snd .stoup) .unit)))

/-- Allocate once and issue the guarded choice. -/
def allocate : RTm (model N) [Addr] Blocks .reg := .op .alloc (numT 0) (guard N)

/-- The first block chooses feedback to the second or direct return.
The second goes to the outer exit. Only the first allocates. -/
def body : RTm (model N) [Addr] (.prod Return Blocks) (.lab Blocks) :=
  .pair (.slet (.pair (.snd (.snd .stoup)) (.fst .stoup)) (.lam (allocate N).wk)) (.fst .stoup)

/-- Run the first block on the empty heap. The witness survives only as a heap key. -/
def code : Parameters.Code N [Addr] where
  A := .unit
  P := .emp
  Q := (cell N).wk
  c := .app (.fst (.fix .stoup (body N))) .unit
  ε := .nbOnly
  nb := trivial
  exactPre := fun _ _ a _ b => a.trans b.symm
  uniquePost := ⟨fun _ _ _ _ _ a b => a.trans b.symm, fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

end SSA.HeapWeakening.Example
