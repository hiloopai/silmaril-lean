module

public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqSem.Defs

/-! # Moving a fork past fresh-name generation

A Silmaril instance of Neel Krishnaswami's threaded SSA at
`80df7eaef18731316a51ccf036a32b6eb662b033`. See the
[notice](../../../NOTICES/KrishnaswamiSSA/README.md) and
[guide](../../../docs/ssa/ssa-v2/comparisons/fork-past-typing.md).
-/

@[expose] public section
noncomputable section

namespace SSA.ForkPastTyping

open Nom Ref SSA.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

abbrev Loc : sig.Ty := .base .loc
abbrev Tid : sig.Ty := .base .tid
abbrev Output : sig.LTy := .arr (.prod Loc Tid)

/-- The child receives and returns the empty resource at level zero. -/
def empty (Γ : Ctx sig) : FmlIn (thr 𝔸) Γ := BodyIn.emp.fml 0

/-- Local ghost name generation. This does not allocate a heap cell. -/
def generate (Γ : Ctx sig) : CTm (thr 𝔸) Γ (.arr Loc) .reg :=
  .new (.app .stoup (.var .z))

/-- Consume the handle and return the location and the thread ID in that order. -/
def finish (Γ : Ctx sig) : CTm (thr 𝔸) (Loc :: Tid :: Γ) Output .reg :=
  .detach (.var (.s .z)) (.app .stoup (.pair (.var .z) (.var (.s .z))))

/-- Left endpoint of `CLaw.forkPast`. The ID is in scope during generation. -/
def early (Γ : Ctx sig) : CTm (thr 𝔸) Γ Output .reg :=
  .fork (empty Γ) (empty Γ) (CTm.retUnit (thr 𝔸) Γ)
    (.slet (.lam (finish Γ)) (generate Γ).wk)

/-- Right endpoint, with both formulas and child weakened and the parent renamed. -/
def late (Γ : Ctx sig) : CTm (thr 𝔸) Γ Output .reg :=
  .slet (.lam (.fork (empty Γ).wk (empty Γ).wk (CTm.retUnit (thr 𝔸) Γ).wk
    ((finish Γ).ren Ren.swap))) (generate Γ)

/-- The location is fresh for the environment extended with the returned ID.
Both sorts are interpreted by the same nominal set in the standard heap. -/
def apart (Γ : Ctx sig) : LTyR (thr 𝔸).parts Γ Output :=
  .arr _ ((Assn.fresh : CAssn (thr 𝔸) (Loc :: Tid :: Γ)).map
    (fun γ => ((γ.1, γ.2.2), γ.2.1)) (fun _ _ => rfl)) Fx.one

end SSA.ForkPastTyping
