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
- A pair request node `let₂ (x, y) = g(a) in t` extends the path by two
  request steps, one per component. Both runs send the same pending request
  (`mrun_pair`); `pair_child` cancels it at the reply made of the child's
  own two component slots. Native `let₂` congruence (`pair_congr`) rebuilds
  the node.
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

section Pair

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

omit [HasEff Φ ε] in
theorem mrun_opDerivation {M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ)} {g : Φ}
    {a : Tm Empty Φ n} {T : Ty α} (h : instrTrg (τ := Ty α) g = T)
    (d : Derivation Φ Γ₀ Δ a (instrSrc (τ := Ty α) g)) (ρ : BoundEnv (CVal α Φ) Δ) :
    mrun M (opDerivation h d) ρ =
      ((mrun M d ρ >>= M.eval g) >>= fun y => pure (cast (congrArg (CVal α Φ) h) y)) := by
  subst h
  change (mrun M d ρ >>= M.eval g) = _
  simp only [cast_eq, bind_pure]

/-- In a choice model, an effectful pair request runs its pending request
first and binds the two components of the reply. -/
theorem mrun_pair {ch : Choice α Φ} {g : Φ} (hg : ¬ IsPure pe g)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) g = .product A B) {k : Tm Empty Φ (n + 2)} {D : Ty α}
    (dk : Derivation Φ Γ₀ ((Δ.snoc A).snoc B) k D) (ρ : BoundEnv (CVal α Φ) Δ) :
    mrun (choiceModel pe ch) (.let₂ (opDerivation htrg a.derivation) dk) ρ =
      (pending g ((Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ) >>= fun y =>
        mrun (choiceModel pe ch) dk ((ρ.snoc (cast (congrArg (CVal α Φ) htrg) y).1).snoc
          (cast (congrArg (CVal α Φ) htrg) y).2)) := by
  change (mrun _ (opDerivation htrg a.derivation) ρ >>= fun ab =>
    mrun (choiceModel pe ch) dk ((ρ.snoc ab.1).snoc ab.2)) = _
  rw [mrun_opDerivation, SumPayloadProofs.mrun_symbol (pe := pe)]
  erw [pure_bind]
  rw [SumPayloadProofs.eval_choice_effectful hg, bind_assoc]
  simp only [pure_bind]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta₂ {A B : Ty α} (ρ : BoundEnv (CVal α Φ) ((Δ.snoc A).snoc B)) :
    ρ = BoundEnv.snoc (BoundEnv.snoc (tail (tail ρ)) (tail ρ 0)) (ρ 0) :=
  funext (Fin.cases rfl (fun i => Fin.cases rfl (fun _ => rfl) i))

/-- **Pair cancellation.** Equal runs of two pair requests sharing their
head, at the restriction of a component environment, give equal runs of the
continuations at that environment: the shared pending request is cancelled
at the reply made of the two component slots. -/
theorem pair_child {ch : Choice α Φ} {g : Φ} (hg : ¬ IsPure pe g)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) g = .product A B) {k l : Tm Empty Φ (n + 2)} {D : Ty α}
    (dk : Derivation Φ Γ₀ ((Δ.snoc A).snoc B) k D) (dl : Derivation Φ Γ₀ ((Δ.snoc A).snoc B) l D)
    (ρ : BoundEnv (CVal α Φ) ((Δ.snoc A).snoc B))
    (h : mrun (choiceModel pe ch) (.let₂ (opDerivation htrg a.derivation) dk) (tail (tail ρ)) =
      mrun (choiceModel pe ch) (.let₂ (opDerivation htrg a.derivation) dl) (tail (tail ρ))) :
    mrun (choiceModel pe ch) dk ρ = mrun (choiceModel pe ch) dl ρ := by
  rw [mrun_pair hg, mrun_pair hg] at h
  have hy := ReplyQueryProofs.pending_cancel h
    (cast (congrArg (CVal α Φ) htrg).symm ((tail ρ 0, ρ 0) : CVal α Φ (.product A B)))
  simp only [cast_cast, cast_eq] at hy
  rw [env_snoc_eta₂ ρ]
  exact hy

/-- Native congruence under a pair request. -/
theorem pair_congr {g : Φ} (a : Symbol Δ (instrSrc (τ := Ty α) g)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) g = .product A B) {k l : Tm Empty Φ (n + 2)} {D : Ty α}
    (h : AbortEquiv pe Γ₀ ((Δ.snoc A).snoc B) k l D) :
    AbortEquiv pe Γ₀ Δ (.let₂ (.op g a.term) k) (.let₂ (.op g a.term) l) D :=
  .let₂ (Refinement.refl (opDerivation htrg a.derivation).toHasType) h

end Pair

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
  | _, _, P, .pair g a htrg t, _, F, F', hd, hk, hF, hF', h => by
    obtain ⟨hg, hkt⟩ := hk
    have child := ctl_reflect hps ((P.req _).req _) t F F' hd hkt hF hF' (fun ch htot ρ sep hc =>
      pair_child hg a htrg _ _ ρ
        (h ch htot (tail (tail ρ)) (separated_tail (separated_tail sep)) hc))
    exact pair_congr a htrg child

/-- **Completeness for shared control trees.** -/
theorem ctl_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (T : ControlTree Φ Δ) {C : Ty α} (F F' : T.Fill C) (hk : T.KeysOK pe .root)
    (hF : T.FillOK pe .root F) (hF' : T.FillOK pe .root F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ctl_reflect hps .root T F F' trivial hk hF hF'
    (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTreeProofs
