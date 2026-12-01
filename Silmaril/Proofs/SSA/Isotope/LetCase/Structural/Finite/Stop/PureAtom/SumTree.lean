module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias

/-! # Reflection for shared trees of pure sum queries

The induction runs down the tree and carries the premise "equal runs in every
admissible choice model compatible with the path". A model is compatible
with the path when it answers each ancestor key, at the restriction of the
environment to that ancestor's context, with the injection of the
corresponding payload.

- At the root every model is compatible, so validity gives the premise.
- At a node, a compatible model answers the node key with the payload of the
  child environment, so the case reduces and the premise descends.
- At a leaf, any admissible model `ch` and separated environment are given.
  The path pins are folded into `ch` (`build`). Ancestor keys have distinct
  codes at separated environments, so a later pin keeps earlier answers. The
  folded model is compatible, and the premise applies to it. The leaf queries
  avoid the ancestor keys and the body is product-calling, so the leaf runs
  equal those in `ch` (`leaf_agree`). This is the run equality the list
  reflection needs.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTreeProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumPayloadProofs (pinChoice)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

/-- The environment without its newest slot. -/
@[expose] def tail {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) : BoundEnv (CVal α Φ) Γ := fun i => ρ i.succ

/-- The codes pinned along a path, at an environment. -/
@[expose] def codes (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → TreePath Φ Γ →
    BoundEnv (CVal α Φ) Γ → Φ → Code Φ → Prop
  | _, _, .root, _ => fun _ _ => False
  | _, _, .left P f arg _, ρ => fun g c => codes pe P (tail ρ) g c ∨
      (g = f ∧ c = encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)))
  | _, _, .right P f arg _, ρ => fun g c => codes pe P (tail ρ) g c ∨
      (g = f ∧ c = encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)))
  | _, _, .req P _, ρ => codes pe P (tail ρ)

/-- A choice answers every ancestor key with the injection of its payload. -/
@[expose] def compat (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → TreePath Φ Γ →
    Choice α Φ → BoundEnv (CVal α Φ) Γ → Prop
  | _, _, .root, _, _ => True
  | _, _, .left P f arg htrg, ch, ρ => compat pe P ch (tail ρ) ∧
      ch f (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ))) =
        some (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inl (ρ 0)))
  | _, _, .right P f arg htrg, ch, ρ => compat pe P ch (tail ρ) ∧
      ch f (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ))) =
        some (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inr (ρ 0)))
  | _, _, .req P _, ch, ρ => compat pe P ch (tail ρ)

/-- Every node key differs from the weakened keys of its ancestors. -/
@[expose] def Distinct : {n : Nat} → {Γ : BoundCtx (Ty α) n} → TreePath Φ Γ → Prop
  | _, _, .root => True
  | _, _, .left P f arg _ => (⟨f, arg⟩ : Query Φ _) ∉ P.keys ∧ Distinct P
  | _, _, .right P f arg _ => (⟨f, arg⟩ : Query Φ _) ∉ P.keys ∧ Distinct P
  | _, _, .req P _ => Distinct P

section Codes

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem pull_succ {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) :
    MixedProofs.cpullEnv (BoundCtx.Renaming.succ Γ X) ρ = tail ρ :=
  funext fun _ => cast_eq _ _

/-- A pinned code is the code of a weakened ancestor key. -/
theorem codes_keys : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) →
    (ρ : BoundEnv (CVal α Φ) Γ) → ∀ g c, codes pe P ρ g c →
      ∃ k ∈ P.keys, k.op = g ∧ encode ((Free.ofSymbol (Φ := Φ) (pe := pe) k.arg).eval ρ) = c
  | _, _, .root, _, _, _, h => h.elim
  | _, _, .left (Γ := Γ) P f arg (A := A) _, ρ, g, c, h => by
    rcases h with h | ⟨hg, hc⟩
    · obtain ⟨k, hk, hop, hc⟩ := codes_keys P (tail ρ) g c h
      refine ⟨k.rename (BoundCtx.Renaming.succ Γ A), List.mem_append_left _ (List.mem_map_of_mem hk),
        hop, ?_⟩
      change encode ((Free.ofSymbol (Φ := Φ) (pe := pe)
        (k.arg.rename (BoundCtx.Renaming.succ Γ A))).eval ρ) = c
      rw [MultiQueryProofs.eval_rename, pull_succ, hc]
    · refine ⟨branchKey f arg A, List.mem_append_right _ (List.mem_singleton_self _), hg.symm, ?_⟩
      change encode ((Free.ofSymbol (Φ := Φ) (pe := pe)
        (arg.rename (BoundCtx.Renaming.succ Γ A))).eval ρ) = _
      rw [MultiQueryProofs.eval_rename, pull_succ, hc]
  | _, _, .right (Γ := Γ) P f arg (B := B) _, ρ, g, c, h => by
    rcases h with h | ⟨hg, hc⟩
    · obtain ⟨k, hk, hop, hc⟩ := codes_keys P (tail ρ) g c h
      refine ⟨k.rename (BoundCtx.Renaming.succ Γ B), List.mem_append_left _ (List.mem_map_of_mem hk),
        hop, ?_⟩
      change encode ((Free.ofSymbol (Φ := Φ) (pe := pe)
        (k.arg.rename (BoundCtx.Renaming.succ Γ B))).eval ρ) = c
      rw [MultiQueryProofs.eval_rename, pull_succ, hc]
    · refine ⟨branchKey f arg B, List.mem_append_right _ (List.mem_singleton_self _), hg.symm, ?_⟩
      change encode ((Free.ofSymbol (Φ := Φ) (pe := pe)
        (arg.rename (BoundCtx.Renaming.succ Γ B))).eval ρ) = _
      rw [MultiQueryProofs.eval_rename, pull_succ, hc]
  | _, _, .req (Γ := Γ) P R, ρ, g, c, h => by
    obtain ⟨k, hk, hop, hc⟩ := codes_keys P (tail ρ) g c h
    refine ⟨k.rename (BoundCtx.Renaming.succ Γ R), List.mem_map_of_mem hk, hop, ?_⟩
    change encode ((Free.ofSymbol (Φ := Φ) (pe := pe)
      (k.arg.rename (BoundCtx.Renaming.succ Γ R))).eval ρ) = c
    rw [MultiQueryProofs.eval_rename, pull_succ, hc]

/-- At a separated environment, a query that is not an ancestor key evaluates
to a code that is not pinned. -/
theorem not_codes {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ)
    {ρ : BoundEnv (CVal α Φ) Γ} (sep : Separated ρ) (q : Query Φ Γ) (hq : q ∉ P.keys) :
    ¬ codes pe P ρ q.op (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) q.arg).eval ρ)) := by
  intro h
  obtain ⟨k, hk, hop, hc⟩ := codes_keys P ρ _ _ h
  exact hq (MultiQueryProofs.query_eq_of_key (pe := pe) sep k q hop hc ▸ hk)

theorem compat_congr : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) →
    {ch₁ ch₂ : Choice α Φ} → (ρ : BoundEnv (CVal α Φ) Γ) →
    (∀ g c, codes pe P ρ g c → ch₁ g c = ch₂ g c) → compat pe P ch₁ ρ → compat pe P ch₂ ρ
  | _, _, .root, _, _, _, _, _ => trivial
  | _, _, .left P f arg _, _, _, ρ, hag, h => by
    obtain ⟨hc, hpin⟩ := h
    exact ⟨compat_congr P (tail ρ) (fun g c h => hag g c (.inl h)) hc,
      (hag _ _ (.inr ⟨rfl, rfl⟩)).symm.trans hpin⟩
  | _, _, .right P f arg _, _, _, ρ, hag, h => by
    obtain ⟨hc, hpin⟩ := h
    exact ⟨compat_congr P (tail ρ) (fun g c h => hag g c (.inl h)) hc,
      (hag _ _ (.inr ⟨rfl, rfl⟩)).symm.trans hpin⟩
  | _, _, .req P _, _, _, ρ, hag, h => compat_congr P (tail ρ) hag h

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem separated_tail {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    {ρ : BoundEnv (CVal α Φ) (Γ.snoc X)} (sep : Separated ρ) : Separated (tail ρ) := by
  have := MixedProofs.separated_pull (BoundCtx.Renaming.succ Γ X) (Fin.succ_injective _) sep
  rwa [pull_succ] at this

/-- **Pin fold.** Any admissible choice can be patched along a path with
distinct keys into a compatible admissible choice that agrees with it away
from the pinned codes. -/
theorem build : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) → Distinct P →
    (ch : Choice α Φ) → ChoiceTotal pe ch → (ρ : BoundEnv (CVal α Φ) Γ) → Separated ρ →
    ∃ ch' : Choice α Φ, ChoiceTotal pe ch' ∧ compat pe P ch' ρ ∧
      ∀ g c, ¬ codes pe P ρ g c → ch' g c = ch g c
  | _, _, .root, _, ch, htot, _, _ => ⟨ch, htot, trivial, fun _ _ _ => rfl⟩
  | _, _, .left P f arg htrg, hdist, ch, htot, ρ, sep => by
    obtain ⟨hnew, hd⟩ := hdist
    obtain ⟨ch₁, htot₁, hc₁, hag₁⟩ := build P hd ch htot (tail ρ) (separated_tail sep)
    let c₀ := encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ))
    have fresh : ¬ codes pe P (tail ρ) f c₀ := not_codes P (separated_tail sep) ⟨f, arg⟩ hnew
    refine ⟨pinChoice ch₁ f c₀ (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inl (ρ 0))),
      AdaptiveSumProofs.pin_total htot₁ _ _ _, ⟨?_, SumPayloadProofs.pinChoice_self _ _ _ _⟩, ?_⟩
    · refine compat_congr P (tail ρ) (fun g c h => ?_) hc₁
      refine (SumPayloadProofs.pinChoice_other _ _ _ _ ?_).symm
      rintro ⟨rfl, rfl⟩
      exact fresh h
    · intro g c h
      rw [SumPayloadProofs.pinChoice_other _ _ _ _ (fun e => h (.inr e))]
      exact hag₁ g c (fun e => h (.inl e))
  | _, _, .right P f arg htrg, hdist, ch, htot, ρ, sep => by
    obtain ⟨hnew, hd⟩ := hdist
    obtain ⟨ch₁, htot₁, hc₁, hag₁⟩ := build P hd ch htot (tail ρ) (separated_tail sep)
    let c₀ := encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ))
    have fresh : ¬ codes pe P (tail ρ) f c₀ := not_codes P (separated_tail sep) ⟨f, arg⟩ hnew
    refine ⟨pinChoice ch₁ f c₀ (cast (congrArg (CVal α Φ) htrg.symm) (Sum.inr (ρ 0))),
      AdaptiveSumProofs.pin_total htot₁ _ _ _, ⟨?_, SumPayloadProofs.pinChoice_self _ _ _ _⟩, ?_⟩
    · refine compat_congr P (tail ρ) (fun g c h => ?_) hc₁
      refine (SumPayloadProofs.pinChoice_other _ _ _ _ ?_).symm
      rintro ⟨rfl, rfl⟩
      exact fresh h
    · intro g c h
      rw [SumPayloadProofs.pinChoice_other _ _ _ _ (fun e => h (.inr e))]
      exact hag₁ g c (fun e => h (.inl e))
  | _, _, .req P _, hd, ch, htot, ρ, sep => build P hd ch htot (tail ρ) (separated_tail sep)

end Codes

section Leaf

/-- Choices agreeing at an evaluated key give the same answer there. -/
theorem eval_choice_congr {ch ch' : Choice α Φ} {g : Φ} (x : CVal α Φ (instrSrc (τ := Ty α) g))
    (h : ch' g (encode x) = ch g (encode x)) :
    (choiceModel pe ch').eval g x = (choiceModel pe ch).eval g x := by
  simp only [choiceModel, h]

/-- Product-result pure calls and requests do not consult the choice. -/
theorem eval_choice_indep {ch ch' : Choice α Φ} (g : Φ)
    (hprod : IsPure pe g → ProdTy (instrTrg (τ := Ty α) g)) (x : CVal α Φ (instrSrc (τ := Ty α) g)) :
    (choiceModel pe ch').eval g x = (choiceModel pe ch).eval g x := by
  classical
  by_cases hg : IsPure pe g
  · simp only [choiceModel, hg, hprod hg, ite_true]
  · simp only [choiceModel, hg, ite_false]

/-- **Leaf agreement.** At a separated environment, a leaf whose queries avoid
the ancestor keys runs alike in two choices agreeing away from the pinned
codes. -/
theorem leaf_agree {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ) {ch ch' : Choice α Φ}
    (htot : ChoiceTotal pe ch) (ρ : BoundEnv (CVal α Φ) Γ) (sep : Separated ρ)
    (hag : ∀ g c, ¬ codes pe P ρ g c → ch' g c = ch g c) {k : Nat} (q : Fin k → Query Φ Γ)
    (hq : ∀ i, q i ∉ P.keys ∧ IsPure pe (q i).op) {b : Tm Empty Φ (n + k)} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Γ q) b D) (hb : ProdCalls (α := α) pe b) :
    mrun (choiceModel pe ch') (bindDerivation q d) ρ = mrun (choiceModel pe ch) (bindDerivation q d) ρ := by
  have hfun := SumPayloadProofs.choice_pure htot
  let v : (i : Fin k) → CVal α Φ (instrTrg (τ := Ty α) (q i).op) := fun i =>
    (hfun _ (hq i).2).choose ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval ρ)
  have hv : ∀ i, (choiceModel pe ch).eval (q i).op
      ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval ρ) = pure (v i) :=
    fun i => (hfun _ (hq i).2).choose_spec _
  have hv' : ∀ i, (choiceModel pe ch').eval (q i).op
      ((Free.ofSymbol (Φ := Φ) (pe := pe) (q i).arg).eval ρ) = pure (v i) := fun i =>
    (eval_choice_congr _ (hag _ _ (not_codes P sep (q i) (hq i).1))).trans (hv i)
  rw [MultiQueryProofs.mrun_bind ρ q v hv' d, MultiQueryProofs.mrun_bind ρ q v hv d]
  exact SumPayloadProofs.mrun_congr (fun g hprod x => eval_choice_indep g hprod x) d hb _

end Leaf

section Tree

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) : ρ = BoundEnv.snoc (tail ρ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- **Tree reflection.** Equal runs in every admissible choice model
compatible with the path, at every separated environment, reflect the whole
subtree. -/
theorem tree_reflect (hps : PureSum (α := α) (Φ := Φ) pe) : {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (P : TreePath Φ Γ) → (T : SumTree Φ Γ) → {C : Ty α} → (F F' : T.Fill C) →
    Distinct P → T.KeysOK pe P → T.FillOK pe P F → T.FillOK pe P F' →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (T.derivation F) ρ = mrun (choiceModel pe ch) (T.derivation F') ρ) →
    AbortEquiv pe Γ₀ Γ (T.term F) (T.term F') C
  | _, _, P, .leaf, _, F, F', hd, _, hF, hF', h => by
    obtain ⟨hq, hb⟩ := hF
    obtain ⟨hq', hb'⟩ := hF'
    refine ReplyQueryProofs.lists_reflect_runs hps F.q F'.q (fun i => (hq i).2.1)
      (fun i => (hq i).2.2) (fun i => (hq' i).2.1) (fun i => (hq' i).2.2) F.deriv F'.deriv hb hb' ?_
    intro ch htot ρ sep
    obtain ⟨ch', htot', hc, hag⟩ := build P hd ch htot ρ sep
    have run := h ch' htot' ρ sep hc
    exact (leaf_agree P htot ρ sep hag F.q (fun i => ⟨(hq i).1, (hq i).2.1⟩) F.deriv hb).symm.trans
      (run.trans (leaf_agree P htot ρ sep hag F'.q (fun i => ⟨(hq' i).1, (hq' i).2.1⟩) F'.deriv hb'))
  | _, _, P, .node f arg htrg l r, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hf, hnew, hkl, hkr⟩ := hk
    obtain ⟨hFl, hFr⟩ := hF
    obtain ⟨hFl', hFr'⟩ := hF'
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have left := tree_reflect hps (P.left f arg htrg) l F.1 F'.1 ⟨hnew, hd⟩ hkl hFl hFl' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inl htrg arg (l.derivation F.1) (r.derivation F.2) (tail ρ)
        pinned).symm.trans (run.trans (SumPayloadProofs.mrun_query_inl htrg arg (l.derivation F'.1)
          (r.derivation F'.2) (tail ρ) pinned)))
    have right := tree_reflect hps (P.right f arg htrg) r F.2 F'.2 ⟨hnew, hd⟩ hkr hFr hFr' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inr htrg arg (l.derivation F.1) (r.derivation F.2) (tail ρ)
        pinned).symm.trans (run.trans (SumPayloadProofs.mrun_query_inr htrg arg (l.derivation F'.1)
          (r.derivation F'.2) (tail ρ) pinned)))
    exact Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType) left right

/-- **Completeness for shared sum-case trees.** -/
theorem tree_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (T : SumTree Φ Δ) {C : Ty α} (F F' : T.Fill C) (hk : T.KeysOK pe .root)
    (hF : T.FillOK pe .root F) (hF' : T.FillOK pe .root F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => tree_reflect hps .root T F F' trivial hk hF hF'
    (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Tree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTreeProofs
