module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.SumTree

/-! # Reflection for shared control trees

The induction of `SumTreeProofs.tree_reflect` runs down the tree with the
premise "equal runs in every admissible choice model compatible with the
path, at every separated environment".
- A case node descends as before: a compatible model answers the node key
  with the child payload, so the case reduces.
- A request node extends the path by `TreePath.req`, which installs no pin.
  The child compatibility is the parent compatibility at the restricted
  environment, in the same model. Both runs send the same pending request
  (`mrun_request`). `pending_cancel` cancels it at the child's own reply
  slot, so no reply needs to be inhabited. Native request congruence
  (`request_congr`) rebuilds the node.
- A leaf folds the path pins into any admissible model (`build`) and uses
  `leaf_agree`, exactly as before. Request steps only weaken the keys.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTreeProofs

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

/-- **Control-tree reflection.** Equal runs in every admissible choice model
compatible with the path, at every separated environment, reflect the whole
subtree. -/
theorem ctl_reflect (hps : PureSum (α := α) (Φ := Φ) pe) : {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F F' : T.Fill C) → Distinct P → T.KeysOK pe P → T.FillOK pe P F → T.FillOK pe P F' →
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
    have left := ctl_reflect hps (P.left f arg htrg) l F.1 F'.1 ⟨hnew, hd⟩ hkl hFl hFl' (by
      intro ch htot ρ sep hc
      obtain ⟨hc, hpin⟩ := hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
        ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
      rw [env_snoc_eta ρ]
      exact (SumPayloadProofs.mrun_query_inl htrg arg (l.derivation F.1) (r.derivation F.2) (tail ρ)
        pinned).symm.trans (run.trans (SumPayloadProofs.mrun_query_inl htrg arg (l.derivation F'.1)
          (r.derivation F'.2) (tail ρ) pinned)))
    have right := ctl_reflect hps (P.right f arg htrg) r F.2 F'.2 ⟨hnew, hd⟩ hkr hFr hFr' (by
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
  | _, _, P, .req g a t, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := ctl_reflect hps (P.req _) t F F' hd hkt hF hF' (by
      intro ch htot ρ sep hc
      have run := h ch htot (tail ρ) (separated_tail sep) hc
      change mrun _ (.let₁ (.op (f := g) a.derivation) (t.derivation F)) (tail ρ) =
        mrun _ (.let₁ (.op (f := g) a.derivation) (t.derivation F')) (tail ρ) at run
      rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg] at run
      rw [env_snoc_eta ρ]
      exact ReplyQueryProofs.pending_cancel run (ρ 0))
    exact ReplyQueryProofs.request_congr a child

/-- **Completeness for shared control trees.** -/
theorem ctl_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (T : ControlTree Φ Δ) {C : Ty α} (F F' : T.Fill C) (hk : T.KeysOK pe .root)
    (hF : T.FillOK pe .root F) (hF' : T.FillOK pe .root F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ctl_reflect hps .root T F F' trivial hk hF hF'
    (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTreeProofs
