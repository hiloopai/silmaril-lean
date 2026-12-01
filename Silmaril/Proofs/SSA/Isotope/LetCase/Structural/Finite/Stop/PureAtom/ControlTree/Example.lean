module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree

/-! # Proofs for a request between two lookups -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)
open SumPayloadProofs (pinChoice leftChoice)

theorem find_pure : IsPure (false : Bool) RelayOp.find := rfl

theorem relay_effectful : ¬ IsPure (false : Bool) RelayOp.relay := fun h => by cases h

theorem pureSum : PureSum (α := Unit) (Φ := RelayOp) false := by
  intro f hf
  cases f with
  | find => exact (⟨True.intro, True.intro⟩ : SumTy (Ty.coprod (.base ()) .unit : Ty Unit))
  | relay => cases hf
  | send => cases hf

/-- `find(r)` differs from the outer key `find(x)` weakened across `a` and
`r`. -/
theorem reply_key_new : (⟨RelayOp.find, .var 0 () rfl⟩ : Query RelayOp replyCtx) ∉
    ((TreePath.root.left RelayOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) find_trg).req
      (instrTrg (τ := Ty Unit) RelayOp.relay)).keys := by
  intro h
  simp [TreePath.keys, Query.rename, branchKey, Symbol.rename, BoundCtx.Renaming.succ] at h
  rcases h with _ | ⟨_, ⟨⟩⟩

theorem keysOK : tree.KeysOK false .root :=
  ⟨find_pure, by simp [TreePath.keys], ⟨relay_effectful, ⟨find_pure, reply_key_new, trivial, trivial⟩⟩,
    trivial⟩

theorem fillOK (j : Fin 4) (hj : leafCtx.get j = .base ()) : tree.FillOK false .root (sendAt j hj) :=
  ⟨⟨⟨fun i => i.elim0, ⟨fun _ => trivial, trivial⟩⟩, ⟨fun i => i.elim0, trivial⟩⟩,
    ⟨fun i => i.elim0, trivial⟩⟩

/-- `find(input 0) = inl (input 5)`, `find(input 7) = inl (input 8)`. -/
noncomputable def ch : Choice Unit RelayOp :=
  pinChoice (pinChoice leftChoice RelayOp.find (Code.input 7) (Sum.inl (Code.input 8 : Code RelayOp)))
    RelayOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code RelayOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total pureSum g hg) _ _ _) _ _ _

abbrev five : CVal Unit RelayOp (.base ()) := (Code.input 5 : Code RelayOp)
abbrev seven : CVal Unit RelayOp (.base ()) := (Code.input 7 : Code RelayOp)
abbrev eight : CVal Unit RelayOp (.base ()) := (Code.input 8 : Code RelayOp)

noncomputable def env : BoundEnv (CVal Unit RelayOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit RelayOp (.base ()))

theorem outer_run : (choiceModel false ch).eval RelayOp.find
    ((Free.ofSymbol (Φ := RelayOp) (pe := false) (.var 0 () rfl : Symbol oneAtom (.base ()))).eval
      env) = pure (cast (congrArg (CVal Unit RelayOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum find_pure id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem reply_run : (choiceModel false ch).eval RelayOp.find
    ((Free.ofSymbol (Φ := RelayOp) (pe := false) (.var 0 () rfl : Symbol replyCtx (.base ()))).eval
      ((env.snoc five).snoc seven)) =
      pure (cast (congrArg (CVal Unit RelayOp) find_trg.symm) (Sum.inl eight)) :=
  SumPayloadProofs.eval_choice_sum find_pure id _
    ((SumPayloadProofs.pinChoice_other _ _ _ _ (fun h => by cases h.2)).trans
      (SumPayloadProofs.pinChoice_self _ _ _ _))

private theorem pending_inj {x y : CVal Unit RelayOp (instrSrc (τ := Ty Unit) RelayOp.send)}
    (h : pending (α := Unit) RelayOp.send x = pending RelayOp.send y) : x = y := by
  have mine := (MixedProofs.mem_pending (f := RelayOp.send) (x := x) (r := .error ⟨RelayOp.send, x⟩)
    (w := 1)).mpr (.inl ⟨rfl, rfl⟩)
  rw [h] at mine
  rcases MixedProofs.mem_pending.mp mine with ⟨hc, _⟩ | ⟨_, hc, _⟩
  · exact eq_of_heq (CCall.mk.inj (Except.error.inj hc)).2
  · cases hc

private theorem send_run {n : Nat} {Δ : BoundCtx (Ty Unit) n}
    (σ : BoundEnv (CVal Unit RelayOp) Δ) (j : Fin n) (hj : Δ.get j = .base ()) :
    mrun (choiceModel false ch) (sendDerivation j hj) σ =
      pending (α := Unit) RelayOp.send (cast (congrArg (CVal Unit RelayOp) hj) (σ j)) := by
  change (mrun _ (varDerivation j hj) σ >>= (choiceModel false ch).eval RelayOp.send) = _
  rw [SumPayloadProofs.mrun_var j hj σ]
  erw [pure_bind]
  exact SumPayloadProofs.eval_choice_effectful (fun h => by cases h) _

/-- The run reaches the request at `a = input 5`. -/
private theorem tree_run (j : Fin 4) (hj : leafCtx.get j = .base ()) :
    mrun (choiceModel false ch) (tree.derivation (sendAt j hj)) env =
      mrun (choiceModel false ch) (onPayload.derivation (sendAt j hj).1) (env.snoc five) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ env outer_run

/-- At the reply `r = input 7`, the lookup finds `b = input 8`. -/
private theorem reply_leaf (j : Fin 4) (hj : leafCtx.get j = .base ()) :
    mrun (choiceModel false ch) (afterReply.derivation (sendAt j hj).1) ((env.snoc five).snoc seven) =
      mrun (choiceModel false ch) (sendDerivation j hj) (((env.snoc five).snoc seven).snoc eight) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ _ reply_run

/-- **Distinguishable results.** Sending the payload `b` found from the
reply is separated from sending the reply `r` itself. -/
theorem payload_ne_reply :
    ¬ ValidAt false (tree.derivation (sendAt 0 rfl)) (tree.derivation (sendAt 1 rfl)) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run := (tree_run 0 rfl).symm.trans (run₀.trans (tree_run 1 rfl))
  have req := fun j (hj : leafCtx.get j = .base ()) =>
    ReplyQueryProofs.mrun_request (ch := ch) relay_effectful (Δ := payloadCtx)
      (.var 0 () rfl) (afterReply.derivation (sendAt j hj).1) (env.snoc five)
  have run := (req 0 rfl).symm.trans (run.trans (req 1 rfl))
  have after := ReplyQueryProofs.pending_cancel run seven
  have codes := pending_inj ((send_run _ 0 rfl).symm.trans ((reply_leaf 0 rfl).symm.trans
    (after.trans ((reply_leaf 1 rfl).trans (send_run _ 1 rfl)))))
  cases codes

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example.ExampleProofs
