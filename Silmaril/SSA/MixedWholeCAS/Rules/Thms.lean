module

public import Silmaril.SSA.MixedWholeCAS.Rules.Defs
public import Silmaril.SSA.MixedSafety.Family.Thms
import Silmaril.Proofs.SSA.MixedWholeCAS.Clauses
import Silmaril.Proofs.SSA.MixedWholeCAS.Rules

/-! Soundness of the whole-CAS operation instance, using Neel Krishnaswami's
structural rules for safety with extra clauses. -/

@[expose] public section

namespace SSA.MixedWholeCAS

open Nom SepAlg RAV RAV.Atomic Designated.RAV.Atomic Designated.Ref
open Silmaril.SSA.MixedSafety (ghostFamily_names ghostFamily_equiv ghostFamily_forget)
open scoped ProdAlg

variable {A F L : Type} [DecidableEq A] [Infinite A] [Nominal A F] [Nominal A L]
  {sem : RSem A (CMem A F) L} {f : F → Val A → L}

/-- Fresh renaming preserves the whole-token test. -/
theorem Owns.smul (π : FinPerm A) {a : A} {p : APart A F L} (h : Owns a p) :
    Owns (π a) (π • p) :=
  Proofs.owns_smul π h

theorem names : (clauses sem f).Names := Proofs.names

theorem equiv (h : (Protocols.atFam sem f).Equiv) : (clauses sem f).Equiv :=
  Proofs.equiv h

theorem forget (h : (Protocols.atFam sem f).Forget) : (clauses sem f).Forget :=
  Proofs.forget h

variable {N : sig.ThrDes} (T : ThrModel (interp A F) N) (app : F → Val A → T.Fml)
  (he : ∀ (π : FinPerm A) (q : F) (v : Val A), app (π • q) (π • v) = π • app q v)

/-- Every operation has its framed rule, for arbitrary supported continuations. -/
theorem op : Specified.Ref.SafeRel.Op (relation T app) (specs T app he) :=
  Proofs.op he

/-- The original functional, cell-independent physical observation is still allowed. -/
theorem observe : (relation T app).Observe := Proofs.observe

/-- Partial correctness for the stronger family. Fork and join use the
original separating resource split and handle postcondition. -/
noncomputable def safetyPart : Specified.Ref.Safety T (specs T app he) .part where
  toSafeRel := relation T app
  knMono := xPart_knMono
  ret := xPart_ret
  cons := xPart_cons
  seq := xPart_seq (ghostFamily_names _ _ names)
  frame := xPart_frame machWC_viewGrows
  forget := xPart_forget machWC_equivariant
    (ghostFamily_equiv _ _ (equiv (atFam_equiv (semUp_smul_erasure (erasure A F) T) he)))
    (ghostFamily_forget _ _ (forget (atFam_forget (semUp_smul_erasure (erasure A F) T) he)))
  loop _ := xPart_loop (ghostFamily_names _ _ names)
  loopT h := nomatch h
  op := op T app he
  observe := observe T app
  fork _ := xPart_fork
  forkT h := nomatch h
  join _ := xPart_join
  joinT h := nomatch h
  detach := xPart_detach
  newlock := xPart_newlock
  acquire := xPart_acquire
  release := xPart_release
  destroy := xPart_destroy

/-- Both modes yield partial correctness. -/
noncomputable def safety : Specified.Ref.Safety.Moded T (specs T app he) :=
  (safetyPart T app he).moded

end SSA.MixedWholeCAS
