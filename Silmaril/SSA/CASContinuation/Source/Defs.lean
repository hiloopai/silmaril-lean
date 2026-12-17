module

public import Silmaril.SSA.CASContinuation.Bind.Thms

/-! Source contexts of the two signatures used in §6. -/

@[expose] public section
namespace SSA.CASContinuation

open Nom RAV CASChoice Designated.Ref
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] (P : Pure A)

/-- A literal closed region hole, in the author's indexed syntax. -/
abbrev Context (i l : P.sig.LTy) := CCtx P.threads [] .nil i [] .nil l .reg

/-- The context runs a fork before the hole, which is in the child.
Stoup lets surrounding the fork do not change this position. -/
inductive InChild (i : P.sig.LTy) : {l : P.sig.LTy} → Context P i l → Prop where
  | fork {l p q C parent} : InChild i (l := l) (.forkL p q C parent)
  | seq {l j} {t : CTm P.threads [] .nil l (.lab j)} {C : Context P i j} :
    InChild i C → InChild i (.sletR t C)

/-- The initial configuration of a plugged source term. -/
noncomputable def start {i l : P.sig.LTy} (C : Context P i l) (r : CTm P.threads [] .nil i .reg)
    (V : RA.View A) : CASChoice.Pool A (P.interp.lab l) × Views A :=
  (St.init (Tree.forget ((C.plug r).den .unit)), Views.init V)

end SSA.CASContinuation
