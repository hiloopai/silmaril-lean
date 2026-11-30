module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Defs
public import Silmaril.Prelude.DeBruijnTyped
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs
import Silmaril.Calculi.TypedLambda.Syntax

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Proofs

open Cslib.LambdaCalculus.LocallyNameless.Stlc (Ty)

variable {Base : Type} {Γ Δ : List (Ty Base)} {t arg : Term} {A B : Ty Base} {k : Nat}

theorem wellScoped (h : HasType Γ t A) : WellScoped Γ.length t := by
  induction h with
  | var lookup => exact (List.getElem?_eq_some_iff.mp lookup).1
  | lam _ ih => exact ih
  | app _ _ ihFn ihArg => exact ⟨ihFn, ihArg⟩

private theorem typing_of_agree {depth : Nat} (h : HasType Γ t A) (hs : WellScoped depth t)
    (agree : ∀ i < depth, Δ[i]? = Γ[i]?) : HasType Δ t A := by
  induction h generalizing Δ depth with
  | var lookup => exact .var ((agree _ hs).trans lookup)
  | lam _ ih =>
      refine .lam (ih hs fun i hi => ?_)
      cases i with
      | zero => rfl
      | succ i => exact agree i (Nat.lt_of_succ_lt_succ hi)
  | app _ _ ihFn ihArg => exact .app (ihFn hs.1 agree) (ihArg hs.2 agree)

theorem closedTypable_iff (hs : Closed t) : ClosedTypable Base t ↔ Typable Base t := by
  constructor
  · rintro ⟨A, ht⟩
    exact ⟨[], A, ht⟩
  · rintro ⟨Γ, A, ht⟩
    exact ⟨A, typing_of_agree ht hs fun i hi => (Nat.not_lt_zero i hi).elim⟩

theorem rename_typed {ρ : Nat → Nat} (hρ : DeBruijn.TypedRen Γ Δ ρ)
    (h : HasType Γ t A) : HasType Δ (rename ρ t) A := by
  induction h generalizing Δ ρ with
  | var lookup => exact .var (hρ lookup)
  | lam _ ih => exact .lam (ih (hρ.lift _))
  | app _ _ ihFn ihArg => exact .app (ihFn hρ) (ihArg hρ)

theorem substAt_typed (h : HasType Γ t B) (hk : Γ[k]? = some A)
    (ha : HasType (Γ.eraseIdx k) arg A) : HasType (Γ.eraseIdx k) (substAt t k arg) B := by
  induction h generalizing k arg with
  | @var Γ i B lookup =>
      simp only [substAt]
      split
      · exact .var ((List.getElem?_eraseIdx_of_lt ‹i < k›).trans lookup)
      · split
        · subst i
          cases hk.symm.trans lookup
          exact ha
        · apply HasType.var
          rw [List.getElem?_eraseIdx_of_ge (by omega), Nat.sub_add_cancel (by omega)]
          exact lookup
  | lam _ ih => exact .lam (ih (k := k + 1) hk (rename_typed (DeBruijn.TypedRen.wk _ _) ha))
  | app _ _ ihFn ihArg => exact .app (ihFn hk ha) (ihArg hk ha)

theorem selfApply_untypable : ¬ Typable Base PaperExamples.selfApply := by
  rintro ⟨Γ, A, h⟩
  cases h with
  | lam h =>
    cases h with
    | app hf ha =>
      cases hf with
      | var hfn =>
        cases ha with
        | var harg =>
          exact Ty.arrow_ne_self _ _ (Option.some.inj (hfn.symm.trans harg))

end Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Proofs
