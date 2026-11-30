module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Defs
public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Thms
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.Safety
public import Cslib.Languages.LambdaCalculus.LocallyNameless.Stlc.StrongNorm
import all Silmaril.Calculi.BusyBeaver.BinaryLambda.PaperExamples.Defs
import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.STLC.Typing

public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Proofs

open Cslib (fresh_exists)
open Cslib.LambdaCalculus.LocallyNameless (Context)
open Cslib.LambdaCalculus.LocallyNameless.Stlc (Ty Typing strong_norm)
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term (openRec open' openRec_bvar)

variable {Base : Type} {t u : Term} {A B : Ty Base}

-- Binder indices are retained. An index into the ambient context becomes a
-- free name, and an index outside that context stays dangling.
private def toNamed (names : List Nat) (depth : Nat) : Term → CSLibTerm
  | .var i =>
      if i < depth then .bvar i
      else match names[i - depth]? with
        | some x => .fvar x
        | none => .bvar i
  | .lam body => .abs (toNamed names (depth + 1) body)
  | .app fn arg => .app (toNamed names depth fn) (toNamed names depth arg)

private theorem toNamed_nil (depth : Nat) (t : Term) :
    toNamed [] depth t = toCSLib t := by
  induction t generalizing depth with
  | var i => simp [toNamed, toCSLib]
  | lam body ih => simp [toNamed, toCSLib, ih]
  | app fn arg ihFn ihArg => simp [toNamed, toCSLib, ihFn, ihArg]

private theorem toNamed_open (names : List Nat) (depth x : Nat) (t : Term) :
    openRec depth (.fvar x) (toNamed names (depth + 1) t) =
      toNamed (x :: names) depth t := by
  induction t generalizing depth with
  | var i =>
      rcases Nat.lt_trichotomy i depth with h | rfl | h
      · simp [toNamed, h, show i < depth + 1 by omega, openRec_bvar, show depth ≠ i by omega]
      · simp [toNamed, openRec_bvar]
      · have hi : i - depth = (i - (depth + 1)) + 1 := by omega
        simp only [toNamed, show ¬ i < depth from by omega, show ¬ i < depth + 1 from by omega,
          ite_false, hi, List.getElem?_cons_succ]
        split <;> simp [openRec, show depth ≠ i by omega]
  | lam body ih => simp [toNamed, openRec, ih]
  | app fn arg ihFn ihArg => simp [toNamed, openRec, ihFn, ihArg]

private theorem typing_toNamed_iff {Γ : Context Nat (Ty Base)} (ok : Γ.NodupKeys) :
    Typing Γ (toNamed Γ.keys 0 t) A ↔ HasType (Γ.map fun p => p.2) t A := by
  induction t generalizing Γ A with
  | var i =>
      simp only [toNamed, Nat.not_lt_zero, ite_false, Nat.sub_zero, List.keys, List.getElem?_map]
      cases h : Γ[i]? with
      | none =>
          simp only [Option.map_none]
          constructor
          · intro ht
            cases ht
          · intro ht
            cases ht with
            | var lookup => simp [List.getElem?_map, h] at lookup
      | some p =>
          obtain ⟨x, B⟩ := p
          have mem := List.mem_of_getElem? h
          simp only [Option.map_some]
          constructor
          · intro ht
            cases ht with
            | var _ mem' =>
                have eq := ok.eq_of_mk_mem mem mem'
                apply HasType.var
                rw [List.getElem?_map, h]
                exact congrArg some eq
          · intro ht
            cases ht with
            | var lookup =>
                rw [List.getElem?_map, h] at lookup
                cases Option.some.inj lookup
                exact .var ok mem
  | lam body ih =>
      simp only [toNamed]
      constructor
      · intro ht
        cases ht with
        | @abs domain _ _ _ avoid hbody =>
            obtain ⟨x, hx⟩ := fresh_exists (avoid ∪ Γ.keys.toFinset)
            have fresh := Finset.notMem_union.mp hx
            have ok' : (⟨x, domain⟩ :: Γ).NodupKeys :=
              List.nodupKeys_cons.mpr ⟨by simpa using fresh.2, ok⟩
            refine .lam ((ih ok').mp ?_)
            simpa only [open', toNamed_open, List.keys_cons] using hbody x fresh.1
      · intro ht
        cases ht with
        | @lam _ _ domain _ hbody =>
            refine Typing.abs Γ.keys.toFinset fun x hx => ?_
            have ok' : (⟨x, domain⟩ :: Γ).NodupKeys :=
              List.nodupKeys_cons.mpr ⟨by simpa using hx, ok⟩
            simpa only [open', toNamed_open, List.keys_cons] using (ih ok').mpr hbody
  | app fn arg ihFn ihArg =>
      simp only [toNamed]
      constructor
      · intro ht
        cases ht with
        | app hf ha => exact .app ((ihFn ok).mp hf) ((ihArg ok).mp ha)
      · intro ht
        cases ht with
        | app hf ha => exact .app ((ihFn ok).mpr hf) ((ihArg ok).mpr ha)

theorem hasType_nil_iff : HasType [] t A ↔ Typing [] (toCSLib t) A := by
  simpa only [List.keys_nil, toNamed_nil, List.map_nil] using
    (typing_toNamed_iff (Γ := []) (t := t) (A := A) List.nodupKeys_nil).symm

private theorem rename_eq {ρ : Nat → Nat} {depth : Nat} (hs : WellScoped depth t)
    (hρ : ∀ i < depth, ρ i = i) : rename ρ t = t := by
  induction t generalizing ρ depth with
  | var i => exact congrArg Term.var (hρ i hs)
  | lam body ih =>
      refine congrArg Term.lam (ih hs fun i hi => ?_)
      cases i with
      | zero => rfl
      | succ i => exact congrArg Nat.succ (hρ i (Nat.lt_of_succ_lt_succ hi))
  | app fn arg ihFn ihArg => exact congrArg₂ Term.app (ihFn hs.1 hρ) (ihArg hs.2 hρ)

private theorem substAt_openRec {k : Nat} (ht : WellScoped (k + 1) t) (hu : Closed u) :
    toCSLib (substAt t k u) = openRec k (toCSLib u) (toCSLib t) := by
  induction t generalizing k with
  | var i =>
      change i < k + 1 at ht
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
      · simp [substAt, toCSLib, openRec_bvar, h, show k ≠ i by omega]
      · simp [substAt, toCSLib, openRec_bvar]
  | lam body ih =>
      have hshift : rename Nat.succ u = u := rename_eq hu fun i hi => (Nat.not_lt_zero i hi).elim
      simp only [substAt, hshift, toCSLib, openRec, ih ht]
  | app fn arg ihFn ihArg => simp only [substAt, toCSLib, openRec, ihFn ht.1, ihArg ht.2]

theorem substAt_zero_open (ht : WellScoped 1 t) (hu : Closed u) :
    toCSLib (substAt t 0 u) = open' (toCSLib t) (toCSLib u) := substAt_openRec ht hu

theorem betaStep_preserves (step : BetaStep t u) (ht : HasType [] t A) : HasType [] u A :=
  hasType_nil_iff.mpr (Cslib.LambdaCalculus.LocallyNameless.Stlc.FullBeta.preservation
    step (hasType_nil_iff.mp ht))

theorem betaSteps_preserve (steps : BetaSteps t u) (ht : HasType [] t A) : HasType [] u A := by
  induction steps with
  | refl => exact ht
  | tail _ step ih => exact betaStep_preserves step ih

theorem strongNormalization (ht : HasType [] t A) : Relation.SN BetaStep t :=
  (strong_norm (hasType_nil_iff.mp ht)).onFun_of_image (f := toCSLib)

theorem halts_typed (ht : HasType [] t A) :
    ∃ steps result, HaltsIn t steps result ∧ HasType [] result A := by
  have closed : Closed t := wellScoped ht
  obtain ⟨result, steps, normal⟩ := (strongNormalization ht).normalizable
  have resultClosed := betaSteps_closed steps closed
  have betaNormal := (betaNormal_iff_no_betaStep resultClosed).mpr
    ((Relation.normal_iff _ _).mp normal)
  obtain ⟨fuel, halts⟩ := exists_haltsIn_iff.mpr ⟨closed, steps, betaNormal⟩
  exact ⟨fuel, result, halts, betaSteps_preserve steps ht⟩

theorem selfApply_haltsIn : HaltsIn PaperExamples.selfApply 0 PaperExamples.selfApply := by decide

end Silmaril.Calculi.BusyBeaver.BinaryLambda.STLC.Proofs
