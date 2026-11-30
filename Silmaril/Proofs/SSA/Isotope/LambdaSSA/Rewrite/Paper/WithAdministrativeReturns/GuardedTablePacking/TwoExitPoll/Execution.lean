module

public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.ReplyDispatch.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.Rewrite.Theory.Closure.Paper.WithAdministrativeReturns.WithGuardedTablePacking.Reflection.TwoExitPoll.DelimitedTree.Defs

public section

namespace Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll

open Silmaril.Elgot (iter liftPure LawfulElgotMonad)
open Silmaril.Isotope.LambdaSSA
open _root_.Silmaril.Isotope.LambdaSSA.Semantics (Env extend)
open _root_.Silmaril.Isotope.LambdaSSA.Semantics.Interaction (splitTransfer BlockInput)
open Paper.WithCaseBind.BitQuery (signature Trace queryBit)
open Paper.WithAdministrativeReturns.BitFragment.Recursive (Normal Query)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Reply.Payload (Bit Answer bit answer)
open _root_.Silmaril.Isotope.Institution.Acyclic.Captured.Rewrite.Kleisli (value)

local notation "eval" => Semantics.Erasure.region failure failure raw
local notation "call" => Paper.WithCaseBind.BitQuery.request

private theorem raw_bit (label : Bool) (g : value Bit) :
    raw (.ask label) (encodeBit g) = call label g >>= pure ∘ encodeAnswer := by
  rcases g with v | v <;> cases v <;> rfl

private theorem request_region (label : Bool) (g : value Bit) (env : Env (Sigma Atoms))
    (l r : Region signature.Instr) :
    eval (extend env (encodeBit g)) (.case (.op (.ask label) (.var 0)) l r) =
      (call label g >>= fun
      | .inl x => eval (extend (extend env (encodeBit g)) (encodeBit x)) l
      | .inr x => eval (extend (extend env (encodeBit g)) (encodeBit x)) r) := by
  simp only [Semantics.Erasure.region, Semantics.Erasure.term, extend, pure_bind, raw_bit, bind_assoc]
  apply bind_congr
  intro ans
  change (pure (encodeAnswer ans) >>= _) = _
  rw [pure_bind]
  cases ans <;> rfl

private abbrev State := BlockInput (Sigma Atoms) 1

private def state (g : Bool) : State := (0, encodeBit (bit g))

private noncomputable def step (row : Region signature.Instr) (env : Env (Sigma Atoms)) (p : State) :
    Trace (Result ⊕ State) :=
  eval (extend env p.2) row >>= pure ∘ splitTransfer 1

private theorem bit_roundtrip (b : value Bit) : bit (queryBit b) = b := by
  rcases b with x | x <;> cases x <;> rfl

private theorem normalAt_agrees (a : Poll) (n : Nat) (env : Env (Sigma Atoms)) (g : value Bit) :
    (eval (extend env (encodeBit g)) (a.normalAt n).region >>= pure ∘ splitTransfer 1) =
      ((call a.first g >>= a.onAnswer) >>= pure ∘ Sum.map id state) := by
  have returns (right : Bool) (x : value Bit) :
      splitTransfer 1 ((a.exit right).val, encodeBit x) = Sum.inl (a.result right x) := by
    rcases a with ⟨first, repeats, second, swap⟩
    cases right <;> cases swap <;> rfl
  have again (x : value Bit) :
      splitTransfer 1 (0, encodeBit x) = Sum.inr (state (queryBit x)) := by
    rw [state, bit_roundtrip]
    rfl
  have finish (localEnv : Env (Sigma Atoms)) (x : value Bit) :
      (eval (extend localEnv (encodeBit x)) (a.finishAt (n + 1)).region >>= pure ∘ splitTransfer 1) =
        ((call a.second x >>= pure ∘ a.leaf) >>= pure ∘ Sum.map id state) := by
    simp only [Poll.finishAt, Normal.region, BitFragment.Recursive.request, Query.term, Fin.val_zero]
    rw [request_region]
    simp only [bind_assoc, Function.comp_apply]
    exact bind_congr fun reply => by
      cases reply <;> simp only [Semantics.Erasure.region, Semantics.Erasure.term, extend, pure_bind,
        returns, Function.comp_apply, Poll.leaf, Sum.map_inl, id_eq]
  rcases a with ⟨first, repeats, second, swap⟩
  cases repeats <;>
    simp only [Poll.normalAt, Bool.false_eq_true, ↓reduceIte, Normal.region,
      BitFragment.Recursive.request, Query.term, Fin.val_zero] <;>
    rw [request_region] <;> simp only [bind_assoc] <;>
    apply bind_congr <;> intro reply <;> cases reply
  · simp only [Poll.route, ↓reduceIte, Semantics.Erasure.region, Semantics.Erasure.term,
      extend, pure_bind, again, Function.comp_apply, Sum.map_inr, Poll.onAnswer]
  · simpa only [Poll.onAnswer, Poll.route, Bool.true_eq_false, ↓reduceIte, bind_assoc] using finish _ _
  · simpa only [Poll.onAnswer, Poll.route, Bool.false_eq_true, ↓reduceIte, bind_assoc] using finish _ _
  · simp only [Poll.route, ↓reduceIte, Semantics.Erasure.region, Semantics.Erasure.term,
      extend, pure_bind, again, Function.comp_apply, Sum.map_inr, Poll.onAnswer]

private theorem observe_cfg (row : Region signature.Instr) (round : Bool → Trace (Result ⊕ Bool))
    (agree : ∀ env b, step row env (state b) = round b >>= pure ∘ Sum.map id state) (g : Bool) :
    observe (cfg row) g = iter round g := by
  let env := extend (fun _ => .unit) (encodeBit (bit g))
  have exec : observe (cfg row) g = iter (step row env) (state g) := by
    unfold observe cfg
    rw [Semantics.Erasure.region]
    simp only [entry, Semantics.Erasure.region, Semantics.Erasure.term, pure_bind]
    rfl
  have commute : (round >=> liftPure (Sum.map id state)) = (liftPure state >=> step row env) := by
    funext b
    simpa only [Bind.kleisliRight, liftPure, Function.comp_apply, pure_bind] using (agree env b).symm
  simpa only [exec, Bind.kleisliRight, liftPure, Function.comp_apply, pure_bind] using
    (congrFun (LawfulElgotMonad.uniformity round (step row env) state commute) g).symm

theorem observe_canonical_proof (a : Poll) (g : Bool) :
    observe a.canonical g = iter a.round g :=
  observe_cfg a.normal.region a.round
    (fun env b => normalAt_agrees a 1 env (bit b)) g

private theorem dispatch_step_agrees (a : ReplyDispatch.Schedule) (env : Env (Sigma Atoms)) (g : Bool) :
    step a.normal.region env (state g) = a.round g >>= pure ∘ Sum.map id state := by
  simp only [step, state, ReplyDispatch.Schedule.normal, Normal.region,
    BitFragment.Recursive.request, Query.term, Fin.val_zero, ReplyDispatch.Schedule.round]
  rw [request_region]
  simp only [bind_assoc]
  apply bind_congr
  intro reply
  cases reply with
  | inl x =>
    simpa only [Poll.round, bit_roundtrip] using normalAt_agrees a.left 2 (extend env (encodeBit (bit g))) x
  | inr x =>
    simpa only [Poll.round, bit_roundtrip] using normalAt_agrees a.right 2 (extend env (encodeBit (bit g))) x

theorem ReplyDispatch.observe_canonical_proof (a : ReplyDispatch.Schedule) (g : Bool) :
    observe a.canonical g = iter a.round g :=
  observe_cfg a.normal.region a.round (dispatch_step_agrees a) g

namespace DelimitedTree

private theorem request_agrees (label : Bool) {left right : Region signature.Instr}
    {fl fr : Bool → Trace (Result ⊕ Bool)} (env : Env (Sigma Atoms)) (g : value Bit)
    (hl : ∀ x, (eval (extend (extend env (encodeBit g)) (encodeBit x)) left >>= pure ∘ splitTransfer 1) =
      fl (queryBit x) >>= pure ∘ Sum.map id state)
    (hr : ∀ x, (eval (extend (extend env (encodeBit g)) (encodeBit x)) right >>= pure ∘ splitTransfer 1) =
      fr (queryBit x) >>= pure ∘ Sum.map id state) :
    (eval (extend env (encodeBit g)) (.case (.op (.ask label) (.var 0)) left right) >>=
      pure ∘ splitTransfer 1) = requestThen label fl fr (queryBit g) >>= pure ∘ Sum.map id state := by
  rw [request_region]
  simp only [requestThen, bit_roundtrip, bind_assoc]
  exact bind_congr (fun reply => by cases reply; exact hl _; exact hr _)

private theorem normal_agrees (t : Tree) (n : Nat) (env : Env (Sigma Atoms)) (g : value Bit) :
    (eval (extend env (encodeBit g)) (t.normal n).region >>= pure ∘ splitTransfer 1) =
      t.run (queryBit g) >>= pure ∘ Sum.map id state := by
  induction t generalizing n env g with
  | ret out =>
    simp only [Tree.normal, Normal.region, Fin.val_zero, Semantics.Erasure.region,
      Semantics.Erasure.term, extend, pure_bind, Tree.run, Function.comp_apply]
    by_cases zero : out = 0
    · subst out
      simp only [leaf, ↓reduceIte, Sum.map_inr, state, bit_roundtrip]
      rfl
    · have bound : ¬ out.val < 1 := fun h => zero (Fin.ext (by omega))
      simp only [splitTransfer, bound, ↓reduceDIte, leaf, zero, ↓reduceIte,
        Sum.map_inl, id_eq, bit_roundtrip]
  | ask l r il ir =>
    exact request_agrees false env g (il _ _) (ir _ _)

theorem observe_canonical_proof (a : Body) (g : Bool) :
    observe a.canonical g = iter a.round g := by
  refine observe_cfg a.normal.region a.round (fun env b => ?_) g
  have query : queryBit (bit b) = b := by cases b <;> rfl
  simpa only [query, step, state, Body.normal, Normal.region, BitFragment.Recursive.request,
    Query.term, Fin.val_zero, Body.round] using request_agrees true env (bit b)
    (normal_agrees a.left 2 (extend env (encodeBit (bit b))))
    (normal_agrees a.right 2 (extend env (encodeBit (bit b))))

end DelimitedTree

end Silmaril.Isotope.LambdaSSA.Region.Paper.WithAdministrativeReturns.WithGuardedTablePacking.TwoExitPoll
