module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Run.Thms
public import Silmaril.Semantics.ITree.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Defs

/-! # Proofs: repeating and silently divergent flat graphs -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample

open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Semantics.Interaction (Primitive term region splitTransfer)
open Silmaril.Elgot.ITree (Tree diverge iterate)
open LambdaSSA.Region (packedExitValue)

variable {F : Type → Type} {α : Type} (instr : Primitive F PollOp α)

theorem iterate_unfold {A B : Type} (f : A → Tree F (B ⊕ A)) (a : A) :
    iterate f a = f a >>= Sum.elim pure (iterate f) :=
  congrFun (Silmaril.Elgot.ITree.iterate_fixpoint f) a

theorem bindCongr' {A B : Type} {t : Tree F A} {f g : A → Tree F B} (h : ∀ a, f a = g a) :
    t >>= f = t >>= g := by
  rw [funext h]

theorem poll_region_proof (env : Env α) :
    region instr env pollG.erase =
      instr .poll (env 0) >>= pollNext (region instr env pollG.erase) (fun y => pure (0, y)) := by
  simp only [FiniteCFG.erase, pollG, Flat.erase, Morphism.CaseSSA.erase, region, term, pure_bind,
    splitTransfer, Fin.val_zero, Fin.val_one, Fin.isValue, Nat.zero_lt_one, ↓reduceDIte, Sum.elim_inr]
  conv_lhs => rw [iterate_unfold]
  simp only [bind_assoc, LambdaSSA.Semantics.extend_succ, LambdaSSA.Semantics.extend_zero, Fin.isValue]
  refine bindCongr' fun r => ?_
  cases r <;> simp [pollNext]

theorem poll_compiled_proof (env : Env α) :
    runTm instr env (graphTm pollG rowU) =
      instr .poll (env 0) >>= pollNext (runTm instr env (graphTm pollG rowU)) (fun y => pure (.inl y)) := by
  rw [runTm_graphTm]
  conv_lhs => rw [poll_region_proof]
  rw [bind_assoc]
  refine bindCongr' fun r => ?_
  cases r <;> simp only [pollNext, packedExitValue, pure_bind, Silmaril.Elgot.ITree.diverge_bind]

theorem spin_region_proof (env : Env α) : region instr env spinG.erase = diverge := by
  simp only [FiniteCFG.erase, spinG, Flat.erase, Morphism.CaseSSA.erase, region, term, pure_bind,
    splitTransfer, Fin.val_zero, Fin.isValue, Nat.zero_lt_one, ↓reduceDIte, Sum.elim_inr]
  exact Silmaril.Elgot.ITree.iterate_pure_loop (fun p => ((0 : Fin 1), extend env p.2 0)) _

theorem spin_compiled_proof (env : Env α) : runTm instr env (graphTm spinG rowU) = diverge := by
  rw [runTm_graphTm, spin_region_proof, Silmaril.Elgot.ITree.diverge_bind]

section Choice

open LetCase.Structural.Finite.Stop.PureAtom (Choice CEvent CCall)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive obs TObs)
open LambdaSSA.Semantics.Interaction (Event request)

local notation "RT" => Tree (Event PollOp (RAtom Unit PollOp)) (Silmaril.Isotope.Value (RAtom Unit PollOp))
local notation "X" => (Ty.coprod Ty.unit Ty.empty : Ty Unit)

abbrev cvUnit : LetCase.Structural.Finite.Stop.PureAtom.CVal Unit PollOp (instrSrc (τ := Ty Unit) PollOp.poll) := ()
abbrev cvInl : LetCase.Structural.Finite.Stop.PureAtom.CVal Unit PollOp (instrTrg (τ := Ty Unit) PollOp.poll) :=
  Sum.inl ()
abbrev cvInr : LetCase.Structural.Finite.Stop.PureAtom.CVal Unit PollOp (instrTrg (τ := Ty Unit) PollOp.poll) :=
  Sum.inr ()


theorem poll_not_pure : ¬ IsPure false PollOp.poll := by
  simp [IsPure, instrEff, HasEff.eff]

theorem choice_poll (ch : Choice Unit PollOp) (v : Silmaril.Isotope.Value (RAtom Unit PollOp)) :
    choicePrimitive false ch .poll v = request .poll v := by
  simp only [choicePrimitive, poll_not_pure, ↓reduceIte]

theorem poll_choice_unfold_proof (ch : Choice Unit PollOp) (env : Env (RAtom Unit PollOp)) (hx : env 0 = .unit) :
    runTm (choicePrimitive false ch) env (graphTm pollG rowU) =
      Silmaril.Elgot.ITree.vis (Event.call .poll .unit)
        (pollNext (runTm (choicePrimitive false ch) env (graphTm pollG rowU)) (fun y => pure (.inl y))) := by
  conv_lhs => rw [poll_compiled_proof]
  rw [choice_poll, hx]
  simp only [request, Silmaril.Elgot.ITree.vis_bind, pure_bind]

theorem poll_pending_proof (ch : Choice Unit PollOp) (env : Env (RAtom Unit PollOp)) (hx : env 0 = .unit) :
    ∀ k : Nat, (Except.error (⟨.poll, ()⟩ : CCall Unit PollOp), (FreeMonoid.of evInl) ^ k) ∈
      obs X (runTm (choicePrimitive false ch) env (graphTm pollG rowU) : RT)
  | 0 => TObs.pend PollOp.poll cvUnit _ (poll_choice_unfold_proof ch env hx)
  | k + 1 => by
      rw [pow_succ']
      exact TObs.step PollOp.poll cvUnit _ cvInl (poll_choice_unfold_proof ch env hx) (poll_pending_proof ch env hx k)

theorem poll_done_proof (ch : Choice Unit PollOp) (env : Env (RAtom Unit PollOp)) (hx : env 0 = .unit) :
    ∀ k : Nat, (Except.ok (Sum.inl () : Ty.denote (fun _ : Unit => LetCase.Structural.Finite.Stop.PureAtom.Code PollOp) X),
      (FreeMonoid.of evInl) ^ k * FreeMonoid.of evInr) ∈
      obs X (runTm (choicePrimitive false ch) env (graphTm pollG rowU) : RT)
  | 0 => by
      rw [pow_zero, one_mul, ← mul_one (FreeMonoid.of evInr)]
      exact TObs.step PollOp.poll cvUnit _ cvInr (poll_choice_unfold_proof ch env hx) (TObs.ret _ rfl)
  | k + 1 => by
      rw [pow_succ', mul_assoc]
      exact TObs.step PollOp.poll cvUnit _ cvInl (poll_choice_unfold_proof ch env hx) (poll_done_proof ch env hx k)

theorem spin_obs_proof (ch : Choice Unit PollOp) (env : Env (RAtom Unit PollOp)) :
    obs X (runTm (choicePrimitive false ch) env (graphTm spinG rowU) : RT) = ∅ := by
  rw [spin_compiled_proof]
  ext o
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  cases h with
  | ret v e => exact Silmaril.Elgot.ITree.ret_ne_diverge _ e.symm
  | pend f a k e => exact Silmaril.Elgot.ITree.vis_ne_diverge _ _ e.symm
  | step f a k y e _ => exact Silmaril.Elgot.ITree.vis_ne_diverge _ _ e.symm

end Choice

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase.RunExample
