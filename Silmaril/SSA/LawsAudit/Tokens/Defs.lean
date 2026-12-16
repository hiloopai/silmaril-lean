module

public import Silmaril.SSA.ThreadCounterexamples.Thms

/-!
# Returning a thread handle

New example for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§§1.6 and 3.12. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.LawsAudit.Tokens

open Ref SSA.Std ThreadCounterexamples
open scoped ProdAlg

variable (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸]

/-- Fork an empty child. Return its id directly, with the handle in the post. -/
noncomputable def keep : CTm (thr 𝔸) [] (.arr (.base SBase.tid)) .reg :=
  .fork (emptyF 0) (emptyF 0) (.app .stoup .unit) (.app .stoup (.var .z))

/-- The parent retains its obligation token and the child's handle. -/
noncomputable def kept : LTyR (thr 𝔸).parts [] (.arr (.base SBase.tid)) :=
  .arr (.base SBase.tid) ((root 𝔸 _).star (handle (.var .z) (emptyF 0))) Fx.one

end SSA.LawsAudit.Tokens
