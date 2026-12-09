module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Example
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.InlineRow.Converse
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Example.Runs
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.ExampleValid

/-! # Proofs: the two-row graph polls like one poll per iteration -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineRowExample

open RunExample (PollOp)
open QuotientExample (oneReq eval_poll)
open InlineExample (exitTy Kseg)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CEvent Choice ChoiceTotal choiceModel mrun)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "PE" => (packedExitType (List.ofFn exitTy) : Ty Unit)
local notation "C" => (tailTy rowTy : Ty Unit)

/-- A polling block jumping to row `t`: continue on `inl`, exit on `inr`. -/
def Kto {rows : Nat} (t : Fin rows) (_ : CVal Unit PollOp Un) (e : CEvent Unit PollOp) :
    CVal Unit PollOp (flatTy (fun _ : Fin rows => Un) exitTy) :=
  match (e.reply : PUnit ⊕ PUnit) with
  | .inl _ => .inr (packV t.val (Positional.Iter.ofFn_at (fun _ : Fin rows => Un) t rfl) ())
  | .inr _ => .inl (.inl ())

theorem run_pollTo (t : Fin 2) (ch : Choice Unit PollOp) (x : CVal Unit PollOp Un) :
    mrun (choiceModel false ch) (pollToW t).letD (Isotope.Semantics.BoundEnv.snoc env₀ x) =
      oneExchange (oneReq (T := Un)) (Kto t) x := by
  fin_cases t <;>
  simp only [mrun, pollToW, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
  all_goals
    refine bind_congr fun y => ?_
    rcases y with v | v <;>
    · simp [InlineExample.denote_castLTm', LetCase.LocallyNameless.Derivation.denote, Fin.last, injLD,
        InlineExample.denote_castLD_eq]
      rfl

/-- The passive row `1`, post-composed with the swap. -/
def Kr (_ : CVal Unit PollOp C) (e : CEvent Unit PollOp) : CVal Unit PollOp (.coprod PE (.coprod C Un)) :=
  Sum.map id swapV (Kto (0 : Fin 2) () e)

theorem run_dr (ch : Choice Unit PollOp) (x : CVal Unit PollOp C) :
    mrun (choiceModel false ch) (passiveD twoRowW) (Isotope.Semantics.BoundEnv.snoc env₀ x) =
      oneExchange (oneReq (T := C)) Kr x := by
  rcases x with u | z
  · refine mrun_postD _ _ _ ?_
    refine (show mrun (choiceModel false ch) (castLD _ (tailD twoRowW)) _ =
      mrun (choiceModel false ch) (tailD twoRowW) _ from rfl).trans ?_
    unfold tailD
    refine (OneRequestExample.mrun_dispLD_inl _ _ _ [] env₀ u).trans ?_
    refine (mrun_underIterLD _ (pollToW (0 : Fin 2)).letD _ _ u).trans ?_
    exact (run_pollTo 0 ch u).trans rfl
  · exact (z : PEmpty).elim

/-- Row `0`'s first segment: continue on `inl`, exit on `inr`. -/
def Kp (_ : CVal Unit PollOp Un) (e : CEvent Unit PollOp) : CVal Unit PollOp (.coprod PE Un) :=
  match (e.reply : PUnit ⊕ PUnit) with
  | .inl _ => .inr ()
  | .inr _ => .inl (.inl ())

theorem run_dp (ch : Choice Unit PollOp) (x : CVal Unit PollOp Un) :
    mrun (choiceModel false ch) InlineExample.pollSegW.segD (Isotope.Semantics.BoundEnv.snoc env₀ x) =
      oneExchange (oneReq (T := Un)) Kp x := by
  simp only [mrun, InlineExample.pollSegW, Body.segD, LetCase.LocallyNameless.Derivation.denote, pure_bind,
    eval_poll]
  refine bind_congr fun y => ?_
  rcases y with v | v <;>
  · simp [InlineExample.denote_castLTm', LetCase.LocallyNameless.Derivation.denote, injLD,
      InlineExample.denote_castLD_eq]
    rfl

/-- Row `0`'s last segment, jumping to row `1`, post-composed with the swap. -/
def Kq (_ : CVal Unit PollOp Un) (e : CEvent Unit PollOp) : CVal Unit PollOp (.coprod PE (.coprod C Un)) :=
  Sum.map id swapV (Kto (1 : Fin 2) () e)

theorem run_dq (ch : Choice Unit PollOp) (x : CVal Unit PollOp Un) :
    mrun (choiceModel false ch) (lastD row0) (Isotope.Semantics.BoundEnv.snoc env₀ x) =
      oneExchange (oneReq (T := Un)) Kq x :=
  mrun_postD _ _ _ ((run_pollTo 1 ch x).trans rfl)

local notation "X" => (Ty.coprod (Ty.coprod C Un) Un : Ty Unit)

/-- The split step: passive row `1`, row `0`'s phase `0`, row `0`'s phase `1`. -/
def K3 (s : CVal Unit PollOp X) (e : CEvent Unit PollOp) : CVal Unit PollOp PE ⊕ CVal Unit PollOp X :=
  Sum.elim (Sum.elim (fun x => Sum.map id Sum.inl (Kr x e)) (fun x => Sum.map id Sum.inr (Kp x e)))
    (fun x => Sum.map id Sum.inl (Kq x e)) s

theorem split_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp X) :
    mrun (choiceModel false ch) (PChain.splitD (passiveD twoRowW) row0.pchain (lastD row0))
      (Isotope.Semantics.BoundEnv.snoc env₀ s) =
      oneStep (Sum.elim (Sum.elim (oneReq (T := C)) (oneReq (T := Un))) (oneReq (T := Un))) K3 s :=
  PChain.mrun_disp _ _ _ (PChain.mrun_disp _ _ _ (PChain.mrun_wrapL _ _ (run_dr ch)) (PChain.mrun_wrapR _ _ (run_dp ch)))
    (PChain.mrun_wrapL _ _ (run_dq ch)) s

local notation "P" => (packedExitType [Ty.unit] : Ty Unit)

/-- **Forgetting row and phase** (Elgot uniformity): every state polls once. -/
theorem iter_split_one (s₀ : CVal Unit PollOp X) :
    Silmaril.Elgot.iter (oneStep (Sum.elim (Sum.elim (oneReq (T := C)) (oneReq (T := Un))) (oneReq (T := Un))) K3) s₀ =
      Silmaril.Elgot.iter (oneStep (oneReq (T := P)) Kseg) (.inl ()) := by
  have := Silmaril.Elgot.LawfulElgotMonad.uniformity
    (oneStep (Sum.elim (Sum.elim (oneReq (T := C)) (oneReq (T := Un))) (oneReq (T := Un))) K3)
    (oneStep (oneReq (T := P)) Kseg) (fun _ => (.inl () : CVal Unit PollOp P)) (by
      funext x
      simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, oneStep, bind_assoc, pure_bind]
      rcases x with (x | x) | x <;>
      · refine bind_congr fun y => ?_
        rcases y with u | u <;> rfl)
  rw [this]
  simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, pure_bind]

open InlineExample (unitD0)

theorem irun_twoRow (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch) :
    irun (choiceModel false ch) twoRowW.graphD env₀ =
      Silmaril.Elgot.iter (oneStep (Sum.elim (Sum.elim (oneReq (T := C)) (oneReq (T := Un))) (oneReq (T := Un))) K3)
        (.inl (.inr ())) := by
  have hA := Positional.Iter.ofFn_at rowTy ⟨0, by decide⟩ rfl
  have E := rowGraph_equiv_split (pe := (false : Bool)) twoRowW row0 rfl (i := 0) (a := .unit) rfl (by decide) unitD0
  rw [irun_choice_eq_of_abortEquiv htot twoRowW.graphD
    (LetIter.LocallyNameless.Derivation.iter
      (Morphism.CaseIter.derivation (row0.entryD (.let₁ (castLD (packed_succ rowTy) (injLD 0 hA unitD0)) swapD)))
      (Morphism.CaseIter.derivation (PChain.splitD (passiveD twoRowW) row0.pchain (lastD row0)))) (.equiv E) env₀]
  refine irun_iter_oneStep' _ _ ?_ (split_step ch)
  simp only [mrun, row0, RowChain.entryD, injLD, castLD, swapD, unitD0, LetCase.LocallyNameless.Derivation.denote,
    pure_bind]
  exact (pure_bind _ _).trans rfl

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

/-- **The inlined two-row graph observes like one poll per iteration.** -/
theorem twoRow_one_obs (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
        twoRow.erase >>= fun out => pure (packedExitValue out.1 out.2) :
        Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit PollOp)))) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
        (chainGraph InlineExample.one .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) :
        Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit PollOp)))) := by
  rw [← obs_runTm_graphTm (false : Bool) ch PE twoRow rowTy,
    ← obs_runTm_graphTm (false : Bool) ch PE (chainGraph InlineExample.one .unit) ![Un],
    irun_obs htot twoRowW.graphD env₀, irun_obs htot (chainGraphW InlineExample.one unitD0).graphD env₀,
    irun_twoRow ch htot, InlineExample.irun_one ch htot, iter_split_one]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineRowExample
