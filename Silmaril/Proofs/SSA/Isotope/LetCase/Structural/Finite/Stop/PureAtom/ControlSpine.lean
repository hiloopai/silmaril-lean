module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpine.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeadReply

/-! # Different terminal spines below a shared control tree

The induction of `ControlTreeProofs.ctl_reflect` carries a premise: equal
runs in every admissible choice model compatible with the path, at every
separated environment. This premise is not unconditional validity. At a
leaf, it is used as follows (`leaf_reflect`).
- **Dead leaf.** If the leaf context has no environment, the two leaves
  collapse natively (`dead_collapse`).
- **Alignment.** Otherwise, take a separated environment. Fold the path
  pins into an admissible model (`build`) and apply the premise there.
  `align_agree` compares the pending or returned heads and their symbolic
  arguments in that one model. It cancels at separated replies, so the
  spines agree up to their end or a shared request with an empty reply.
- **Reflection** (`path_agree_reflect`). This follows the agreement, still
  under the path premise.
  - Each shared request extends the path by an unpinned `req` step and is
    cancelled at the child's own reply.
  - An empty reply collapses the two remaining suffixes natively.
  - At matching ends, each admissible model at each separated environment
    gets a compatible model from the pin fold. Leaf agreement away from the
    pins transfers the runs to the original model, and the pure bodies
    reflect.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpineProofs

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

/-- **Agreeing spines reflect under the path premise.** -/
theorem path_agree_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    {sp sp' : Spine Φ Δ} (hag : sp.Agree sp') : sp.Effectful pe → ∀ (P : TreePath Φ Δ),
    Distinct P → ∀ {t : Tm Empty Φ sp.size} {t' : Tm Empty Φ sp'.size} {D : Ty α}
      (d : Derivation Φ Γ₀ sp.finalCtx t D) (d' : Derivation Φ Γ₀ sp'.finalCtx t' D),
      ProdCalls (α := α) pe t → ProdCalls (α := α) pe t' →
      (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Δ, Separated ρ →
        compat pe P ch ρ →
          mrun (choiceModel pe ch) (sp.requestsDerivation d) ρ =
            mrun (choiceModel pe ch) (sp'.requestsDerivation d') ρ) →
      AbortEquiv pe Γ₀ Δ (sp.requests t) (sp'.requests t') D := by
  induction hag with
  | done =>
    intro _ P hd _ _ _ d d' hb hb' h
    have runs : ChoiceRuns pe d d' := fun ch htot ρ sep => by
      obtain ⟨ch', htot', hc, hag⟩ := build P hd ch htot ρ sep
      have run := h ch' htot' ρ sep hc
      exact (leaf_agree P htot ρ sep hag (k := 0) Fin.elim0 (fun i => i.elim0) d hb).symm.trans
        (run.trans (leaf_agree P htot ρ sep hag (k := 0) Fin.elim0 (fun i => i.elim0) d' hb'))
    exact ReplyQueryProofs.lists_reflect_runs hps (k := 0) (k' := 0) Fin.elim0 Fin.elim0
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) d d' hb hb' runs
  | @dead _ _ g a rest rest' empty =>
    intro _ _ _ _ _ _ d d' _ _ _
    exact ReplyQueryProofs.request_congr a (DeadReplyProofs.dead_collapse
      (fun ρ => empty.false (ρ 0)) (rest.requestsDerivation d) (rest'.requestsDerivation d'))
  | @step _ _ g a rest rest' _ ih =>
    intro heff P hd _ _ _ d d' hb hb' h
    refine ReplyQueryProofs.request_congr a (ih heff.2 (P.req _) hd d d' hb hb' ?_)
    intro ch htot ρ sep hc
    have run := h ch htot (tail ρ) (separated_tail sep) hc
    change mrun _ (.let₁ (.op (f := g) a.derivation) (rest.requestsDerivation d)) (tail ρ) =
      mrun _ (.let₁ (.op (f := g) a.derivation) (rest'.requestsDerivation d')) (tail ρ) at run
    rw [ReplyQueryProofs.mrun_request heff.1, ReplyQueryProofs.mrun_request heff.1] at run
    rw [env_snoc_eta ρ]
    exact ReplyQueryProofs.pending_cancel run (ρ 0)

/-- **Leaf reflection for different terminal spines.** -/
theorem leaf_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (P : TreePath Φ Γ) (hd : Distinct P) {C : Ty α} (L L' : SpineLeaf Φ Γ C) (hL : L.OK pe)
    (hL' : L'.OK pe)
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) L.derivation ρ = mrun (choiceModel pe ch) L'.derivation ρ) :
    AbortEquiv pe Γ₀ Γ L.term L'.term C := by
  rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
  · have htot0 : ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
      fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg
    obtain ⟨ch', htot', hc, -⟩ := build P hd _ htot0 ρ sep
    have hag := DeadReplyProofs.align_agree htot' L.sp L'.sp hL.1 hL'.1 L.deriv L'.deriv
      (SpineAlignProofs.leaf_pure L.deriv hL.2.1 hL.2.2)
      (SpineAlignProofs.leaf_pure L'.deriv hL'.2.1 hL'.2.2) ρ sep (h ch' htot' ρ sep hc)
    exact path_agree_reflect hps hag hL.1 P hd L.deriv L'.deriv hL.2.2 hL'.2.2 h
  · exact DeadReplyProofs.dead_collapse hdead L.derivation L'.derivation

/-- **Control-tree reflection with different terminal spines.** -/
theorem spine_reflect (hps : PureSum (α := α) (Φ := Φ) pe) : {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F F' : T.SpineFill C) → Distinct P → T.KeysOK pe P → T.SpineOK pe F → T.SpineOK pe F' →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (T.spineDerivation F) ρ =
          mrun (choiceModel pe ch) (T.spineDerivation F') ρ) →
    AbortEquiv pe Γ₀ Γ (T.spineTerm F) (T.spineTerm F') C
  | _, _, P, .leaf, _, F, F', hd, _, hF, hF', h => leaf_reflect hps P hd F F' hF hF' h
  | _, _, P, .node f arg htrg l r, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hf, hnew, hkl, hkr⟩ := hk
    obtain ⟨hFl, hFr⟩ := hF
    obtain ⟨hFl', hFr'⟩ := hF'
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have left := spine_reflect hps (P.left f arg htrg) l F.1 F'.1 ⟨hnew, hd⟩ hkl hFl hFl' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inl htrg arg (l.spineDerivation F.1)
        (r.spineDerivation F.2) (tail ρ) pinned).symm.trans
        (run.trans (SumPayloadProofs.mrun_query_inl htrg arg (l.spineDerivation F'.1)
          (r.spineDerivation F'.2) (tail ρ) pinned)))
    have right := spine_reflect hps (P.right f arg htrg) r F.2 F'.2 ⟨hnew, hd⟩ hkr hFr hFr' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inr htrg arg (l.spineDerivation F.1)
        (r.spineDerivation F.2) (tail ρ) pinned).symm.trans
        (run.trans (SumPayloadProofs.mrun_query_inr htrg arg (l.spineDerivation F'.1)
          (r.spineDerivation F'.2) (tail ρ) pinned)))
    exact Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType) left right
  | _, _, P, .req g a t, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := spine_reflect hps (P.req _) t F F' hd hkt hF hF' (by
      intro ch htot ρ sep hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      change mrun _ (.let₁ (.op (f := g) a.derivation) (t.spineDerivation F)) (tail ρ) =
        mrun _ (.let₁ (.op (f := g) a.derivation) (t.spineDerivation F')) (tail ρ) at run
      rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg] at run
      rw [env_snoc_eta ρ]
      exact ReplyQueryProofs.pending_cancel run (ρ 0))
    exact ReplyQueryProofs.request_congr a child
  | _, _, P, .pair g a htrg t, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := spine_reflect hps ((P.req _).req _) t F F' hd hkt hF hF' (fun ch htot ρ sep hc =>
      ControlTreeProofs.pair_child hg a htrg _ _ ρ
        (h ch htot (tail (tail ρ)) (separated_tail (separated_tail sep)) hc))
    exact ControlTreeProofs.pair_congr a htrg child
  | _, _, P, .sum g a htrg l r, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkl, hkr⟩ := hk
    have left := spine_reflect hps (P.req _) l F.1 F'.1 hd hkl hF.1 hF'.1
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_left hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    have right := spine_reflect hps (P.req _) r F.2 F'.2 hd hkr hF.2 hF'.2
      (fun ch htot ρ sep hc => ControlTreeProofs.sum_right hg a htrg _ _ _ _ ρ
        (h ch htot (tail ρ) (separated_tail sep) hc))
    exact ControlTreeProofs.sum_congr a htrg left right

/-- **Completeness with different terminal spines.** -/
theorem spine_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (T : ControlTree Φ Δ) {C : Ty α} (F F' : T.SpineFill C) (hk : T.KeysOK pe .root)
    (hF : T.SpineOK pe F) (hF' : T.SpineOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.spineTerm F) (T.spineTerm F') C ↔
      ValidAt pe (T.spineDerivation F) (T.spineDerivation F') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => spine_reflect hps .root T F F' trivial hk hF hF'
    (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSpineProofs
