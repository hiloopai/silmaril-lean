module

public import Silmaril.SSA.HeapInterference.Runs

/-!
# An available competitor for a two-step refill

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/syntax.md` §3.10
and `proofs-laws.md` T1. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.LawsAudit.Refill

open Ref SSA.Std HeapInterference SepAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- Either take the named cell or bring in a cell at the witness. -/
noncomputable def eitherCell : Assn (model 𝔸) (.base .loc :: ctx) :=
  (pt (.var (.s .z)) (numT 0)).or (pt (.var .z) (numT 0))

/-- The region returns unit, retaining the acquired part. -/
noncomputable def peer : Region 𝔸 :=
  .inhale (.base .loc) (eitherCell 𝔸) (.app .stoup .unit)

variable {𝔸}

/-- Run the peer as the second thread in the source two-thread environment. -/
noncomputable def ready (l : 𝔸) : (opponent 𝔸).Q :=
  ((Tree.op (inhaleA (.base .loc) ((eitherCell 𝔸).fam (PUnit.unit, l)))).bind
    (fun _ => Tree.ret .unit), emp, emp)

end SSA.LawsAudit.Refill
