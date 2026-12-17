module

public import Silmaril.SSA.CASContinuation.Source.Defs

/-! Inspect the exact context indices. A binder extending the value
context cannot surround a literal empty-context hole. -/

public section
namespace SSA.CASContinuation.Proofs

open Nom RAV CASChoice Designated.Ref
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] {P : Pure A} {i l : P.sig.LTy}

private theorem not_fixed (a : A) (h : ∀ π : FinPerm A, π • a = a) : False := by
  have sub := supp_subset (t := ∅) (fun π _ => h π)
  rw [supp_name] at sub
  exact Finset.notMem_empty a (sub (Finset.mem_singleton_self a))

private theorem no_tid (v : Tm P.sig .pure [] (.base .tid)) : False :=
  not_fixed (A := A) (P.interp.val v .unit) fun π => (P.interp.val_smul π v .unit).symm

private theorem no_lock (v : Tm P.sig .pure [] (.base .lck)) : False :=
  not_fixed (A := A) (P.interp.val v .unit) fun π => (P.interp.val_smul π v .unit).symm

private inductive Located (P : Pure A) (i : P.sig.LTy) :
    {Γ : Ctx P.sig} → {ξ : Comp Γ} → {l : P.sig.LTy} → {U : P.sig.CTy} →
    CCtx P.threads [] .nil i Γ ξ l U → Prop where
  | child {l : P.sig.LTy} {C : Context P i l} : InChild P i C → Located P i C
  | main {l : P.sig.LTy} {C : Context P i l} (t : CTm P.threads [] .nil l (.lab i)) :
      (∀ r, (C.plug r).den .unit = Tree.bind (r.den .unit) (t.den .unit)) → Located P i C

private theorem locate {Γ : Ctx P.sig} {ξ : Comp Γ} {U : P.sig.CTy}
    (C : CCtx P.threads [] .nil i Γ ξ l U) : Located P i C := by
  induction C
  case hole => exact .main .stoup (fun r => (Tree.bind_ret _).symm)
  case sletR t C ih =>
    cases ih with
    | child under => exact .child (.seq under)
    | main s den =>
      refine .main (.slet t s) fun r => ?_
      exact (congrArg (Tree.bind · (t.den .unit)) (den r)).trans (Tree.bind_assoc ..)
  case forkL ih => cases ih <;> exact .child .fork
  case join v C ih | detach v C ih => cases ih <;> exact (no_tid v).elim
  case acquire v C ih | release v C ih | destroy v C ih => cases ih <;> exact (no_lock v).elim
  all_goals rename_i ih; cases ih

theorem classify (C : Context P i l) :
    InChild P i C ∨ ∃ t : CTm P.threads [] .nil l (.lab i),
      ∀ r, (C.plug r).den .unit = Tree.bind (r.den .unit) (t.den .unit) := by
  cases locate C with
  | child e => exact .inl e
  | main t e => exact .inr ⟨t, e⟩

private theorem plain_path (C : Context P i l) (main : ¬ InChild P i C) :
    ∃ K : P.interp.lab i → Code A (P.interp.lab l), Captures ∅ K ∧
      ∀ r V, start P C r V = followed (Tree.forget (r.den .unit)) K V := by
  obtain ⟨t, den⟩ := (classify C).resolve_left main
  refine ⟨fun y => Tree.forget (t.den .unit y), ?_, ?_⟩
  · intro π _ y
    exact (Tree.smul_forget π _).trans (congrArg Tree.forget (CTm.den_smul π t .unit y))
  · intro r V
    exact congrArg (fun u => (St.init u, Views.init V))
      ((congrArg Tree.forget (den r)).trans (Tree.forget_bind ..))

variable (V : RA.View A) (m : Mem A)

theorem flipCas_context {l : (tested A).sig.LTy} (C : Context (tested A) (.arr (.sum .unit .unit)) l)
    (main : ¬ InChild _ _ C) :
    Same (start _ C flipCas V) m (start _ C (primitive (tested A)) V) m := by
  obtain ⟨K, hk, den⟩ := plain_path C main
  rw [den, den]
  exact CASContinuation.flipCas_bind hk V m

theorem number_context {l : (standard A).sig.LTy} (C : Context (standard A) (.arr (.base .val)) l)
    (main : ¬ InChild _ _ C) :
    Same (start _ C number V) m (start _ C pick V) m := by
  obtain ⟨K, hk, den⟩ := plain_path C main
  erw [den, den]
  exact CASContinuation.number_bind hk V m

theorem publish : Same (plugged (flipCas (A := A)), Views.init V) m
    (plugged (primitive (tested A)), Views.init V) m := by
  apply flipCas_context V m (CASChoice.publish A)
  intro bad
  cases bad with
  | seq h => cases h

end SSA.CASContinuation.Proofs
