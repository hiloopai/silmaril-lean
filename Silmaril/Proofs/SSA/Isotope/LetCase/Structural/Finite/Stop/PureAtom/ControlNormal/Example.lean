module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Example.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Example.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal

/-! # Proofs for repeating a lookup after a request -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Example.ExampleProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt)
open SumPayloadProofs (pinChoice leftChoice)
open ControlTree.Example (RelayOp oneAtom payloadCtx replyCtx find_trg plain sendDerivation)
open TreeRepeatProofs
open TreePruneProofs (scrut)
open ControlLeavesProofs (reqTyped)
open ControlNormalProofs (termP_termQ termP_nil termQ termQ_typed)

theorem find_pure : IsPure (false : Bool) RelayOp.find := rfl

theorem relay_effectful : ¬ IsPure (false : Bool) RelayOp.relay := fun h => by cases h

theorem opsOK : tree.OpsOK false :=
  ⟨find_pure, ⟨relay_effectful, ⟨find_pure, ⟨find_pure, trivial, trivial⟩, trivial⟩⟩, trivial⟩

/-- The second `find(x)` is the outer key weakened across `a` and `r`. -/
theorem not_keysOK : ¬ tree.KeysOK false .root := fun h =>
  h.2.2.1.2.2.1 (List.mem_map.mpr ⟨_, List.mem_append.mpr (.inr (List.mem_singleton.mpr rfl)), rfl⟩)

theorem leafOK (j : Fin 5) (hj : leafCtx.get j = .base ())
    (dead : LeafFill RelayOp (replyCtx.snoc .unit) .unit)
    (hd : (∀ i, IsPure false (dead.q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty Unit) (dead.q i).op)) ∧
      ProdCalls (α := Unit) false dead.body) : tree.LeafOK false (fill j hj dead) :=
  ⟨⟨⟨⟨fun i => i.elim0, ⟨fun _ => trivial, trivial⟩⟩, ⟨fun i => i.elim0, trivial⟩⟩, hd⟩,
    ⟨fun i => i.elim0, trivial⟩⟩

/-- The known key after the outer left branch. -/
abbrev known₁ : List (Query RelayOp payloadCtx × Tm Empty RelayOp 2) :=
  liftK (.base ()) [] ++
    [(branchKey RelayOp.find (.var 0 () rfl : Symbol oneAtom (.base ())) (.base ()), .inl (.bv 0))]

/-- The same key, weakened across the reply. -/
abbrev known₂ : List (Query RelayOp replyCtx × Tm Empty RelayOp 3) :=
  liftK (instrTrg (τ := Ty Unit) RelayOp.relay) known₁

/-- The known keys at `find(r)`. -/
abbrev known₃ : List (Query RelayOp repeatCtx × Tm Empty RelayOp 4) :=
  liftK (.base ()) known₂ ++
    [(branchKey RelayOp.find (.var 2 () rfl : Symbol replyCtx (.base ())) (.base ()), .inl (.bv 0))]

theorem known₃_typed : TypedK known₃ :=
  known_left_typed find_trg (.var 2 () rfl : Symbol replyCtx (.base ()))
    (liftK_typed _ (known_left_typed (Kn := []) find_trg
      (.var 0 () rfl : Symbol oneAtom (.base ())) (fun _ h => by cases h)))

/-- After the request, the repeated scrutinee is the payload `inl a`. -/
theorem repeat_known :
    scrut known₂ (⟨.find, .var 2 () rfl⟩ : Query RelayOp replyCtx) = .inl (.bv 1) := by
  change (lookupK known₂ (⟨.find, .var 2 () rfl⟩ : Query RelayOp replyCtx)).getD _ = _
  rw [show lookupK known₂ (⟨.find, .var 2 () rfl⟩ : Query RelayOp replyCtx) = some (.inl (.bv 1))
    from lookupK_cons_eq rfl]
  rfl

theorem read (F : tree.Fill .unit) :
    Equiv false Γ₀ oneAtom (tree.term F) (termQ tree F []) .unit := by
  have E := termP_termQ tree F (Kn := []) (fun _ h => by cases h) opsOK
  rw [ControlNormalProofs.termP_nil] at E
  exact E

theorem te : HasType RelayOp Γ₀ oneAtom (.op .find (.bv 0)) (.coprod (.base ()) .unit) :=
  (opDerivation find_trg (varDerivation (Φ := RelayOp) (Δ := oneAtom) 0 rfl)).toHasType

theorem ta : HasType RelayOp Γ₀ replyCtx (.bv 1) (.base ()) := .bv

/-- A case on the known `inl a` is its left branch at `a`. -/
theorem known_beta {L : Tm Empty RelayOp 4} {R : Tm Empty RelayOp 4}
    (tL : HasType RelayOp Γ₀ repeatCtx L .unit)
    (tR : HasType RelayOp Γ₀ (replyCtx.snoc .unit) R .unit) :
    Equiv false Γ₀ replyCtx (.case (.inl (.bv 1)) L R) (Tm.instantiate L (.bv 1)) .unit :=
  (Equiv.caseBetaL ta tL tR).trans (Equiv.letBeta .bv ta tL)

/-- Two programs agreeing outside the repeated case, under the outer case
and the request. -/
theorem outer_case (F F' : tree.Fill .unit)
    (inner : Equiv false Γ₀ replyCtx
      (.case (.inl (.bv 1)) (termQ deep F.1.1 known₃) (bindQueries F.1.2.q F.1.2.body))
      (.case (.inl (.bv 1)) (termQ deep F'.1.1 known₃) (bindQueries F'.1.2.q F'.1.2.body)) .unit)
    (h4 : F.2 = F'.2) :
    Equiv false Γ₀ oneAtom (tree.term F) (tree.term F') .unit := by
  refine ((read F).trans ?_).trans (read F').symm
  change Equiv false Γ₀ oneAtom (.case (.op .find (.bv 0)) (.let₁ (.op .relay (.bv 0))
      (.case (scrut known₂ ⟨.find, .var 2 () rfl⟩) (termQ deep F.1.1 known₃)
        (bindQueries F.1.2.q F.1.2.body))) (bindQueries F.2.q F.2.body))
    (.case (.op .find (.bv 0)) (.let₁ (.op .relay (.bv 0))
      (.case (scrut known₂ ⟨.find, .var 2 () rfl⟩) (termQ deep F'.1.1 known₃)
        (bindQueries F'.1.2.q F'.1.2.body))) (bindQueries F'.2.q F'.2.body)) _
  rw [repeat_known, h4]
  exact Equiv.case (.refl te)
    (Equiv.let₁ (.refl (reqTyped RelayOp.relay (.var 0 () rfl : Symbol payloadCtx (.base ()))))
      inner) (.refl (TreePruneProofs.leaf_typed F'.2))

/-- **The unreachable branch is irrelevant.** -/
theorem dead_irrelevant (j : Fin 5) (hj : leafCtx.get j = .base ()) :
    Equiv false Γ₀ oneAtom (tree.term (fill j hj deadSend)) (tree.term (fill j hj deadUnit))
      .unit := by
  refine outer_case _ _ ?_ rfl
  have tL := termQ_typed deep (fill j hj deadSend).1.1 known₃_typed
  exact (known_beta tL (TreePruneProofs.leaf_typed deadSend)).trans
    (known_beta tL (TreePruneProofs.leaf_typed deadUnit)).symm

/-- **The repeated payload is the outer payload.** Sending `a'` is natively
sending `a`, across the request. -/
theorem payload_reused (dead : LeafFill RelayOp (replyCtx.snoc .unit) .unit) :
    Equiv false Γ₀ oneAtom (tree.term (fill 1 rfl dead)) (tree.term (fill 3 rfl dead)) .unit := by
  refine outer_case _ _ ?_ rfl
  have t1 := termQ_typed deep (fill 1 rfl dead).1.1 known₃_typed
  have t2 := termQ_typed deep (fill 3 rfl dead).1.1 known₃_typed
  have same : Tm.instantiate (termQ deep (fill 1 rfl dead).1.1 known₃) (.bv 1) =
      Tm.instantiate (termQ deep (fill 3 rfl dead).1.1 known₃) (.bv 1) := rfl
  exact (known_beta t1 (TreePruneProofs.leaf_typed dead)).trans
    (same ▸ (known_beta t2 (TreePruneProofs.leaf_typed dead)).symm)

section Runs

/-- `find(input 0) = inl (input 5)`, `find(input 7) = inl (input 8)`. -/
noncomputable def ch : Choice Unit RelayOp :=
  pinChoice (pinChoice leftChoice RelayOp.find (Code.input 7) (Sum.inl (Code.input 8 : Code RelayOp)))
    RelayOp.find (Code.input 0) (Sum.inl (Code.input 5 : Code RelayOp))

theorem ch_total : ChoiceTotal false ch :=
  AdaptiveSumProofs.pin_total (AdaptiveSumProofs.pin_total
    (fun g hg _ => SumPayloadProofs.leftChoice_total ControlTree.Example.pureSum g hg) _ _ _) _ _ _

abbrev five : CVal Unit RelayOp (.base ()) := (Code.input 5 : Code RelayOp)
abbrev seven : CVal Unit RelayOp (.base ()) := (Code.input 7 : Code RelayOp)
abbrev eight : CVal Unit RelayOp (.base ()) := (Code.input 8 : Code RelayOp)

noncomputable def env : BoundEnv (CVal Unit RelayOp) oneAtom :=
  BoundEnv.snoc (fun i => i.elim0) (Code.input 0 : CVal Unit RelayOp (.base ()))

noncomputable abbrev envR : BoundEnv (CVal Unit RelayOp) replyCtx := (env.snoc five).snoc seven

theorem outer_run : (choiceModel false ch).eval RelayOp.find
    ((Free.ofSymbol (Φ := RelayOp) (pe := false) (.var 0 () rfl : Symbol oneAtom (.base ()))).eval
      env) = pure (cast (congrArg (CVal Unit RelayOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum find_pure id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

/-- The repeated lookup answers as the outer one, in the same model. -/
theorem repeat_run : (choiceModel false ch).eval RelayOp.find
    ((Free.ofSymbol (Φ := RelayOp) (pe := false) (.var 2 () rfl : Symbol replyCtx (.base ()))).eval
      envR) = pure (cast (congrArg (CVal Unit RelayOp) find_trg.symm) (Sum.inl five)) :=
  SumPayloadProofs.eval_choice_sum find_pure id _ (SumPayloadProofs.pinChoice_self _ _ _ _)

theorem reply_run : (choiceModel false ch).eval RelayOp.find
    ((Free.ofSymbol (Φ := RelayOp) (pe := false) (.var 1 () rfl : Symbol repeatCtx (.base ()))).eval
      (envR.snoc five)) =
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

/-- From the reply `r = input 7`: the repeated lookup gives `a' = input 5`
and `find(r)` gives `b = input 8`. -/
private theorem after_reply (j : Fin 5) (hj : leafCtx.get j = .base ())
    (dead : LeafFill RelayOp (replyCtx.snoc .unit) .unit) :
    mrun (choiceModel false ch) (repeated.derivation (fill j hj dead).1) envR =
      mrun (choiceModel false ch) (sendDerivation j hj) ((envR.snoc five).snoc eight) :=
  (SumPayloadProofs.mrun_query_inl find_trg _ _ _ envR repeat_run).trans
    (SumPayloadProofs.mrun_query_inl find_trg _ _ _ _ reply_run)

private theorem tree_run (j : Fin 5) (hj : leafCtx.get j = .base ())
    (dead : LeafFill RelayOp (replyCtx.snoc .unit) .unit) :
    mrun (choiceModel false ch) (tree.derivation (fill j hj dead)) env =
      mrun (choiceModel false ch) (onPayload.derivation (fill j hj dead).1) (env.snoc five) :=
  SumPayloadProofs.mrun_query_inl find_trg _ _ _ env outer_run

/-- **The reply stays distinguishable.** Sending `b`, found from the reply,
is separated from sending the reply `r`. -/
theorem found_ne_reply :
    ¬ ValidAt false (tree.derivation (fill 0 rfl deadUnit)) (tree.derivation (fill 2 rfl deadUnit)) := by
  intro h
  have run₀ := SumPayloadProofs.mrun_of_validAt (M := choiceModel false ch)
    (SumPayloadProofs.choice_pure ch_total) h env
  have run₁ := (tree_run 0 rfl deadUnit).symm.trans (run₀.trans (tree_run 2 rfl deadUnit))
  have req := fun j (hj : leafCtx.get j = .base ()) =>
    ReplyQueryProofs.mrun_request (ch := ch) relay_effectful (Δ := payloadCtx)
      (.var 0 () rfl) (repeated.derivation (fill j hj deadUnit).1) (env.snoc five)
  have run := (req 0 rfl).symm.trans (run₁.trans (req 2 rfl))
  have after := ReplyQueryProofs.pending_cancel run seven
  have codes := pending_inj ((send_run _ 0 rfl).symm.trans ((after_reply 0 rfl deadUnit).symm.trans
    (after.trans ((after_reply 2 rfl deadUnit).trans (send_run _ 2 rfl)))))
  cases codes

end Runs

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Example.ExampleProofs
