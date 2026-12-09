module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Example
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Inline.Converse
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Thms

/-! # Proofs: polling once equals polling up to twice per iteration -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineExample

open RunExample (PollOp)
open QuotientExample (oneReq eval_poll poll_visible)
open LambdaSSA.Region (packedExitType)
open LetCase.Structural.Finite.Stop.PureAtom (CVal CEvent Choice ChoiceTotal choiceModel mrun)

local notation "Un" => (Ty.unit : Ty Unit)
local notation "P" => (packedExitType [Ty.unit] : Ty Unit)
local notation "PE" => (packedExitType (List.ofFn exitTy) : Ty Unit)

/-- Continue on `inl`, exit with `()` on `inr`. -/
def Kseg (_ : CVal Unit PollOp P) (e : CEvent Unit PollOp) : CVal Unit PollOp PE ⊕ CVal Unit PollOp P :=
  match (e.reply : PUnit ⊕ PUnit) with
  | .inl _ => .inr (.inl ())
  | .inr _ => .inl (.inl ())

theorem mrun_phaseD (M : Isotope.Semantics.InstructionModel (CVal Unit PollOp) PollOp
      (LetCase.Structural.Finite.Stop.PureAtom.CObs Unit PollOp)) {A N : Ty Unit} {s : Flat PollOp (1 + 1) 1}
    (w : Body PollOp (SSA.FiniteSum.append ![N] exitTy) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc A) s)
    (x : CVal Unit PollOp A) :
    mrun M (phaseD w) (Isotope.Semantics.BoundEnv.snoc env₀ (.inl x : CVal Unit PollOp (packedExitType [A]))) =
      mrun M w.letD (Isotope.Semantics.BoundEnv.snoc env₀ x) := by
  have := mrun_underIterLD M w.letD [packedExitType [A]] (env₀.snoc (.inl x)) x
  simp only [mrun] at this ⊢
  simp only [phaseD, dispLD, castCtxLD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  exact this

theorem denote_castLD_eq (M : Isotope.Semantics.InstructionModel (CVal Unit PollOp) PollOp
      (LetCase.Structural.Finite.Stop.PureAtom.CObs Unit PollOp)) {m : Nat} {β : BoundCtx (Ty Unit) m}
    {t : LetCase.LocallyNameless.Tm Empty PollOp m} {A B : Ty Unit} (e : A = B)
    (d : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) β t A) γ ρ :
    LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M (castLD e d) γ ρ =
      cast (by rw [e]) (LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M d γ ρ) := by
  subst e
  rfl

theorem denote_castLTm' (M : Isotope.Semantics.InstructionModel (CVal Unit PollOp) PollOp
      (LetCase.Structural.Finite.Stop.PureAtom.CObs Unit PollOp)) {m : Nat} {β : BoundCtx (Ty Unit) m}
    {t t' : LetCase.LocallyNameless.Tm Empty PollOp m} {A : Ty Unit} (e : t = t')
    (d : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) β t A) γ ρ :
    LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M (castLTm e d) γ ρ =
      LetCase.LocallyNameless.Derivation.denote (CVal Unit PollOp) M d γ ρ := by
  subst e
  rfl

theorem seg_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp P) :
    mrun (choiceModel false ch) (phaseD pollSegW) (Isotope.Semantics.BoundEnv.snoc env₀ s) =
      oneStep (oneReq (T := P)) Kseg s := by
  rcases s with u | z
  · rw [mrun_phaseD]
    simp only [mrun, pollSegW, Body.letD, LetCase.LocallyNameless.Derivation.denote, pure_bind, eval_poll]
    refine bind_congr fun y => ?_
    rcases y with v | v <;>
    · simp [denote_castLTm', injLD, LetCase.LocallyNameless.Derivation.denote, denote_castLD_eq]
      rfl
  · exact (z : PEmpty).elim

/-- The split two-poll step: `inl` holds the head, `inr` the second poll. -/
def K2 (s : CVal Unit PollOp (.coprod P P)) (e : CEvent Unit PollOp) :
    CVal Unit PollOp PE ⊕ CVal Unit PollOp (.coprod P P) :=
  Sum.elim (fun x => Sum.map id Sum.inr (Kseg x e)) (fun x => Sum.map id Sum.inl (Kseg x e)) s

theorem split2_step (ch : Choice Unit PollOp) (s : CVal Unit PollOp (.coprod P P)) :
    mrun (choiceModel false ch) (PChain.splitTopD two.pchain two.qD) (Isotope.Semantics.BoundEnv.snoc env₀ s) =
      oneStep (Sum.elim (oneReq (T := P)) (oneReq (T := P))) K2 s :=
  PChain.mrun_disp _ _ _ (PChain.mrun_wrapR _ _ (seg_step ch)) (PChain.mrun_wrapL _ _ (seg_step ch)) s

/-- **Forgetting the phase** (Elgot uniformity). -/
theorem iter_two_one :
    Silmaril.Elgot.iter (oneStep (Sum.elim (oneReq (T := P)) (oneReq (T := P))) K2) (.inl (.inl ())) =
      Silmaril.Elgot.iter (oneStep (oneReq (T := P)) Kseg) (.inl ()) := by
  have := Silmaril.Elgot.LawfulElgotMonad.uniformity (oneStep (Sum.elim (oneReq (T := P)) (oneReq (T := P))) K2)
    (oneStep (oneReq (T := P)) Kseg) (Sum.elim id id) (by
      funext x
      simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, oneStep, bind_assoc, pure_bind]
      rcases x with x | x <;>
      · refine bind_congr fun y => ?_
        rcases y with u | u <;> rfl)
  rw [this]
  simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, pure_bind]
  rfl

def unitD0 : LetCase.LocallyNameless.Derivation PollOp (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
    (.unit : LetCase.LocallyNameless.Tm Empty PollOp 0) Un := .unit

theorem irun_one (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch) :
    irun (choiceModel false ch) (chainGraphW one unitD0).graphD env₀ =
      Silmaril.Elgot.iter (oneStep (oneReq (T := P)) Kseg) (.inl ()) := by
  have hA := Positional.Iter.ofFn_at ![Un] 0 rfl
  have E := chainGraph_equiv_batch (pe := (false : Bool)) one unitD0
  rw [← PChain.embed_lbatch one.pchain one.q] at E
  rw [irun_choice_eq_of_abortEquiv htot (chainGraphW one unitD0).graphD
    (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation (injLD 0 hA unitD0))
      (Morphism.CaseIter.derivation (PChain.batchD one.pchain one.qD))) (.equiv E) env₀]
  refine irun_iter_oneStep' _ _ ?_ (seg_step ch)
  simp only [mrun, injLD, castLD, unitD0, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rfl

theorem irun_two (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch) :
    irun (choiceModel false ch) (chainGraphW two unitD0).graphD env₀ =
      Silmaril.Elgot.iter (oneStep (Sum.elim (oneReq (T := P)) (oneReq (T := P))) K2) (.inl (.inl ())) := by
  have hA := Positional.Iter.ofFn_at ![Un] 0 rfl
  have E := chainGraph_equiv_batch (pe := (false : Bool)) two unitD0
  rw [← PChain.embed_lbatch two.pchain two.q] at E
  have Eg : LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed (injL 0 .unit)) (Morphism.CaseIter.embed (PChain.lbatch two.pchain two.q)))
      (.iter (Morphism.CaseIter.embed (PChain.entryTop two.pchain (injL 0 .unit)))
        (Morphism.CaseIter.embed (PChain.splitTop two.pchain two.q))) PE := by
    rw [PChain.embed_lbatch, PChain.embed_entryTop two.pchain two.q, PChain.embed_splitTop]
    exact LetIter.LocallyNameless.Regroup.Chain.regroup_abortEquiv (PChain.toChain_wt two.pchain two.qD)
      (Morphism.CaseIter.embed_hasType (injLD 0 hA unitD0).toHasType)
  have A₁ : LetIter.LocallyNameless.AbortEquiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm (chainGraph two .unit) ![Un])
      (.iter (Morphism.CaseIter.embed (injL 0 .unit)) (Morphism.CaseIter.embed (PChain.lbatch two.pchain two.q))) PE :=
    .equiv E
  rw [irun_choice_eq_of_abortEquiv htot (chainGraphW two unitD0).graphD
    (LetIter.LocallyNameless.Derivation.iter (Morphism.CaseIter.derivation (PChain.entryD two.pchain (injLD 0 hA unitD0)))
      (Morphism.CaseIter.derivation (PChain.splitTopD two.pchain two.qD))) (A₁.trans Eg) env₀]
  refine irun_iter_oneStep' _ _ ?_ (split2_step ch)
  simp only [mrun, injLD, castLD, unitD0, two, SegChain.pchain, PChain.entryD, PChain.injD,
    LetCase.LocallyNameless.Derivation.denote, pure_bind]
  rfl

open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom obs choicePrimitive encEnv)

/-- **Polling once and polling up to twice per iteration observe alike.** -/
theorem one_two_obs (ch : Choice Unit PollOp) (htot : ChoiceTotal false ch) :
    obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
        (chainGraph one .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) :
        Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit PollOp)))) =
      obs PE ((region (choicePrimitive false ch) (encEnv (env₀ : BoundEnv (CVal Unit PollOp) BoundCtx.nil))
        (chainGraph two .unit).erase >>= fun out => pure (packedExitValue out.1 out.2) :
        Silmaril.Elgot.ITree.Tree (Event PollOp (RAtom Unit PollOp)) (_root_.Silmaril.Isotope.Value (RAtom Unit PollOp)))) := by
  rw [← obs_runTm_graphTm (false : Bool) ch PE (chainGraph one .unit) ![Un],
    ← obs_runTm_graphTm (false : Bool) ch PE (chainGraph two .unit) ![Un],
    irun_obs htot (chainGraphW one unitD0).graphD env₀, irun_obs htot (chainGraphW two unitD0).graphD env₀,
    irun_one ch htot, irun_two ch htot, iter_two_one]

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.InlineExample
