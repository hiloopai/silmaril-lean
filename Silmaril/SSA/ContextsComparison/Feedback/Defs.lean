module

public import Silmaril.SSA.HeapInterference.Defs
public import Silmaril.SSA.ContextsComparison.Calculus.Defs

/-!
# Changing ownership before a silent back edge

These terms test the deferred rules in Neel Krishnaswami’s concurrent
equations §§4.6, 4.9 and 4.14. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.ContextsComparison.Feedback

open Ref SSA.Std
open scoped ProdAlg

noncomputable section

abbrev U : sig.LTy := .arr .unit
abbrev Label (l : sig.LTy) := CTm (thr ℕ) HeapInterference.ctx l (.lab U)
abbrev Q := HeapInterference.cell ℕ (some 0)

/-- The only input is the known cell, holding zero. -/
abbrev full (φ : Fx) : LTyR (thr ℕ).parts HeapInterference.ctx U :=
  .arr .unit (liftA (thr ℕ) Q).wk φ

/-- After giving up the cell, the second loop requires no resources. -/
abbrev empty : LTyR (thr ℕ).parts HeapInterference.ctx U :=
  .arr .unit .emp Fx.one

/-- Take the back edge immediately, without inspecting the argument. -/
abbrev body : Label (.prod U U) := .snd .stoup
abbrev loop : Label U := .fix .stoup body

/-- The source's hv on a unit label. -/
def hv {l : sig.LTy} (t : Label l) : Label l :=
  Calculus.hv Q.wk t

/-- The modified body of fix-ignores. -/
def masked : Label (.prod U U) :=
  body.ssubst (.pair (.fst .stoup) (hv body))

/-- A total, deterministic mediator for fix-sim. -/
def give : Label U :=
  .lam (.exhale .unit Q.wk.wk (.app .stoup (.var (.s .z))))

end

end SSA.ContextsComparison.Feedback
