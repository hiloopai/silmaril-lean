module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSched.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine

/-! # Different scheduled terminal spines below a shared control tree

Each terminal leaf is first replayed to request-first form by `spine_normal`:
- its spine of requests;
- then one list `K` covering its block queries, weakened to the end of the
  spine;
- then the body, read through the schedule's slots.

The replay is native, so it moves the path premise to the replayed
derivations. The two leaves' lists may differ.

`leaf_reflect` then follows `ControlSpineProofs.leaf_reflect`.
- **Alignment.** Path-compatible alignment (`align_agree`, in a model
  folded from the path pins) gives a spine agreement. Pure blocks before a
  pure body return at once (`bind_pure`).
- **Reflection** (`path_agree_lists`) runs along the agreement:
  - shared requests are cancelled under unpinned `req` steps;
  - empty replies collapse the two suffixes natively, with no condition on
    the unreachable parts;
  - at matching ends, the pin fold plus leaf agreement away from the pins
    turn the path premise into equal runs in every admissible model, and
    `lists_reflect_runs` reflects the two lists.

The lists must avoid the path keys, weakened to the end of the spine
(`SchedLeaf.Avoids`). That is where the same admissible model serves both
the prefix and the terminal queries.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSchedProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumTreeProofs (tail compat Distinct build leaf_agree separated_tail)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) : ρ = BoundEnv.snoc (tail ρ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- **Agreeing spines with terminal lists reflect under the path premise.** -/
theorem path_agree_lists (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    {sp sp' : Spine Φ Δ} (hag : sp.Agree sp') : sp.Effectful pe → ∀ (P : TreePath Φ Δ),
    Distinct P → ∀ {k k' : Nat} (K : Fin k → Query Φ sp.finalCtx)
      (K' : Fin k' → Query Φ sp'.finalCtx),
      (∀ j, K j ∉ (sp.path P).keys ∧ IsPure pe (K j).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (K j).op)) →
      (∀ j, K' j ∉ (sp'.path P).keys ∧ IsPure pe (K' j).op ∧
        ¬ ProdTy (instrTrg (τ := Ty α) (K' j).op)) →
      ∀ {b : Tm Empty Φ (sp.size + k)} {b' : Tm Empty Φ (sp'.size + k')} {D : Ty α}
      (d : Derivation Φ Γ₀ (answerCtx _ K) b D) (d' : Derivation Φ Γ₀ (answerCtx _ K') b' D),
      ProdCalls (α := α) pe b → ProdCalls (α := α) pe b' →
      (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Δ, Separated ρ →
        compat pe P ch ρ →
          mrun (choiceModel pe ch) (sp.requestsDerivation (bindDerivation K d)) ρ =
            mrun (choiceModel pe ch) (sp'.requestsDerivation (bindDerivation K' d')) ρ) →
      AbortEquiv pe Γ₀ Δ (sp.requests (bindQueries K b)) (sp'.requests (bindQueries K' b')) D := by
  induction hag with
  | done =>
    intro _ P hd _ _ K K' hK hK' _ _ _ d d' hb hb' h
    have runs : ChoiceRuns pe (bindDerivation K d) (bindDerivation K' d') := fun ch htot ρ sep => by
      obtain ⟨ch', htot', hc, hag⟩ := build P hd ch htot ρ sep
      have run := h ch' htot' ρ sep hc
      exact (leaf_agree P htot ρ sep hag K (fun j => ⟨(hK j).1, (hK j).2.1⟩) d hb).symm.trans
        (run.trans (leaf_agree P htot ρ sep hag K' (fun j => ⟨(hK' j).1, (hK' j).2.1⟩) d' hb'))
    exact ReplyQueryProofs.lists_reflect_runs hps K K' (fun j => (hK j).2.1) (fun j => (hK j).2.2)
      (fun j => (hK' j).2.1) (fun j => (hK' j).2.2) d d' hb hb' runs
  | @dead _ _ g a rest rest' empty =>
    intro _ _ _ _ _ K K' _ _ _ _ _ d d' _ _ _
    exact ReplyQueryProofs.request_congr a (DeadReplyProofs.dead_collapse
      (fun ρ => empty.false (ρ 0)) (rest.requestsDerivation (bindDerivation K d))
      (rest'.requestsDerivation (bindDerivation K' d')))
  | @step _ _ g a rest rest' _ ih =>
    intro heff P hd _ _ K K' hK hK' _ _ _ d d' hb hb' h
    refine ReplyQueryProofs.request_congr a (ih heff.2 (P.req _) hd K K' hK hK' d d' hb hb' ?_)
    intro ch htot ρ sep hc
    have run := h ch htot (tail ρ) (separated_tail sep) hc
    change mrun _ (.let₁ (.op (f := g) a.derivation) (rest.requestsDerivation (bindDerivation K d)))
        (tail ρ) =
      mrun _ (.let₁ (.op (f := g) a.derivation) (rest'.requestsDerivation (bindDerivation K' d')))
        (tail ρ) at run
    rw [ReplyQueryProofs.mrun_request heff.1, ReplyQueryProofs.mrun_request heff.1] at run
    rw [env_snoc_eta ρ]
    exact ReplyQueryProofs.pending_cancel run (ρ 0)

/-- The request-first replay of a scheduled leaf over a duplicate-free list
of its block queries. -/
theorem leaf_normal {n : Nat} {Γ : BoundCtx (Ty α) n} {C : Ty α} (L : SchedLeaf Φ Γ C)
    (hL : L.OK pe) :
    ∃ (k : Nat) (K : Fin k → Query Φ L.sp.finalCtx) (sel : L.sch.Sel K),
      (∀ j, K j ∈ L.sch.allQueries) ∧
      (∀ j, IsPure pe (K j).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (K j).op)) ∧
      AbortEquiv pe Γ₀ Γ L.term
        (L.sp.requests (bindQueries K (L.body.rename (L.sch.slots K sel
          (SpineProofs.initSlots L.sp K))))) C := by
  obtain ⟨k, K, _, hcov, hmem⟩ := BlocksProofs.list_keys L.sch.allQueries
  let sel := SpineProofs.selOf L.sch K hcov
  have hK : ∀ j, IsPure pe (K j).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (K j).op) :=
    fun j => hL.2.1 _ (hmem j)
  exact ⟨k, K, sel, hmem, hK, .equiv (SpineProofs.spine_normal L.sch
    (fun x hx => (hL.2.1 x hx).1) K sel (fun j => (hK j).1) L.deriv)⟩

/-- **Leaf reflection for different scheduled spines.** -/
theorem leaf_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (P : TreePath Φ Γ) (hd : Distinct P) {C : Ty α} (L L' : SchedLeaf Φ Γ C) (hL : L.OK pe)
    (hL' : L'.OK pe) (hA : L.Avoids P) (hA' : L'.Avoids P)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) L.derivation ρ = mrun (choiceModel pe ch) L'.derivation ρ) :
    AbortEquiv pe Γ₀ Γ L.term L'.term C := by
  rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
  · obtain ⟨k, K, sel, hmem, hK, E⟩ := leaf_normal L hL
    obtain ⟨k', K', sel', hmem', hK', E'⟩ := leaf_normal L' hL'
    let dn := L.deriv.rename (SpineProofs.slotsRen L.sch K sel)
    let dn' := L'.deriv.rename (SpineProofs.slotsRen L'.sch K' sel')
    have R := ReplyQueryProofs.choiceRuns_of_abortEquiv L.derivation
      (L.sp.requestsDerivation (bindDerivation K dn)) E
    have R' := ReplyQueryProofs.choiceRuns_of_abortEquiv L'.derivation
      (L'.sp.requestsDerivation (bindDerivation K' dn')) E'
    have hn : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
        compat pe P ch ρ →
          mrun (choiceModel pe ch) (L.sp.requestsDerivation (bindDerivation K dn)) ρ =
            mrun (choiceModel pe ch) (L'.sp.requestsDerivation (bindDerivation K' dn')) ρ :=
      fun ch htot ρ sep hc => (R ch htot ρ sep).symm.trans ((h ch htot ρ sep hc).trans (R' ch htot ρ sep))
    have htot0 : ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
      fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg
    obtain ⟨ch', htot', hc, -⟩ := build P hd _ htot0 ρ sep
    have hag := DeadReplyProofs.align_agree htot' L.sp L'.sp hL.1 hL'.1
      (bindDerivation K dn) (bindDerivation K' dn')
      (DeadReplyProofs.bind_pure htot' K (fun j => (hK j).1) dn (hL.2.2.1.rename _)
        (QueryReplayProofs.prodCalls_rename _ hL.2.2.2))
      (DeadReplyProofs.bind_pure htot' K' (fun j => (hK' j).1) dn' (hL'.2.2.1.rename _)
        (QueryReplayProofs.prodCalls_rename _ hL'.2.2.2))
      ρ sep (hn ch' htot' ρ sep hc)
    have core := path_agree_lists hps hag hL.1 P hd K K'
      (fun j => ⟨hA _ (hmem j), hK j⟩) (fun j => ⟨hA' _ (hmem' j), hK' j⟩) dn dn'
      (QueryReplayProofs.prodCalls_rename _ hL.2.2.2) (QueryReplayProofs.prodCalls_rename _ hL'.2.2.2)
      hn
    exact E.trans (core.trans E'.symm)
  · exact DeadReplyProofs.dead_collapse hdead L.derivation L'.derivation

/-- **Control-tree reflection with different scheduled spines.** -/
theorem sched_reflect (hps : PureSum (α := α) (Φ := Φ) pe) : {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F F' : T.SchedFill C) → Distinct P → T.KeysOK pe P → T.SchedOK pe P F → T.SchedOK pe P F' →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (T.schedDerivation F) ρ =
          mrun (choiceModel pe ch) (T.schedDerivation F') ρ) →
    AbortEquiv pe Γ₀ Γ (T.schedTerm F) (T.schedTerm F') C
  | _, _, P, .leaf, _, F, F', hd, _, hF, hF', h => leaf_reflect hps P hd F F' hF.1 hF'.1 hF.2 hF'.2 h
  | _, _, P, .node f arg htrg l r, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hf, hnew, hkl, hkr⟩ := hk
    obtain ⟨hFl, hFr⟩ := hF
    obtain ⟨hFl', hFr'⟩ := hF'
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have left := sched_reflect hps (P.left f arg htrg) l F.1 F'.1 ⟨hnew, hd⟩ hkl hFl hFl' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inl htrg arg (l.schedDerivation F.1)
        (r.schedDerivation F.2) (tail ρ) pinned).symm.trans
        (run.trans (SumPayloadProofs.mrun_query_inl htrg arg (l.schedDerivation F'.1)
          (r.schedDerivation F'.2) (tail ρ) pinned)))
    have right := sched_reflect hps (P.right f arg htrg) r F.2 F'.2 ⟨hnew, hd⟩ hkr hFr hFr' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inr htrg arg (l.schedDerivation F.1)
        (r.schedDerivation F.2) (tail ρ) pinned).symm.trans
        (run.trans (SumPayloadProofs.mrun_query_inr htrg arg (l.schedDerivation F'.1)
          (r.schedDerivation F'.2) (tail ρ) pinned)))
    exact Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType) left right
  | _, _, P, .req g a t, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := sched_reflect hps (P.req _) t F F' hd hkt hF hF' (by
      intro ch htot ρ sep hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      change mrun _ (.let₁ (.op (f := g) a.derivation) (t.schedDerivation F)) (tail ρ) =
        mrun _ (.let₁ (.op (f := g) a.derivation) (t.schedDerivation F')) (tail ρ) at run
      rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg] at run
      rw [env_snoc_eta ρ]
      exact ReplyQueryProofs.pending_cancel run (ρ 0))
    exact ReplyQueryProofs.request_congr a child
  | _, _, P, .pair g a htrg t, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := sched_reflect hps ((P.req _).req _) t F F' hd hkt hF hF' (fun ch htot ρ sep hc =>
      ControlTreeProofs.pair_child hg a htrg _ _ ρ
        (h ch htot (tail (tail ρ)) (separated_tail (separated_tail sep)) hc))
    exact ControlTreeProofs.pair_congr a htrg child
  | _, _, P, .sum g a htrg l r, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkl, hkr⟩ := hk
    have left := sched_reflect hps (P.req _) l F.1 F'.1 hd hkl hF.1 hF'.1
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_left hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    have right := sched_reflect hps (P.req _) r F.2 F'.2 hd hkr hF.2 hF'.2
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_right hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    exact ControlTreeProofs.sum_congr a htrg left right

/-- **Completeness with different scheduled terminal spines.** -/
theorem sched_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (T : ControlTree Φ Δ) {C : Ty α} (F F' : T.SchedFill C) (hk : T.KeysOK pe .root)
    (hF : T.SchedOK pe .root F) (hF' : T.SchedOK pe .root F') :
    AbortEquiv pe Γ₀ Δ (T.schedTerm F) (T.schedTerm F') C ↔
      ValidAt pe (T.schedDerivation F) (T.schedDerivation F') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => sched_reflect hps .root T F F' trivial hk hF hF'
    (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSchedProofs
