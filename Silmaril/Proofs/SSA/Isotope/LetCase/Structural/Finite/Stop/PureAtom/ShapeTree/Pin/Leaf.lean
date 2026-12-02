module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Pin

/-! # Realizing symbolic pins, and leaves under them

- `codes`: the codes a symbolic-pin path pins at an environment.
- `Fresh`: each pin's key is not already a known key of its prefix (as a
  typed query, after the prefix's weakenings). A repeated key is meant to be
  read with its known value (`known_subst`), not pinned again; two pins of
  one key are not realizable in general (`PinExample` has a collision).
- `build`: at a separated environment, any admissible choice is patched along
  a fresh path into an admissible choice compatible with every pin, agreeing
  with the original away from the pinned codes. Distinct typed keys have
  distinct codes there (`query_eq_of_key`); pins are `pinChoice` updates.
- `ret_reflect`: generic reflection for two returning bodies whose runs agree
  under some realizable compatibility predicate. Product-calling bodies do
  not consult the choice, so one compatible choice per environment suffices.
- `leaf_leaf`, `leaf_req`: the two leaf cases of a comparison under a fresh
  symbolic-pin path.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open SumPayloadProofs (pinChoice)
open ClosureProofs (liftW)
open MixedProofs (cpullEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}

namespace SCtx

/-- The codes pinned along a symbolic-pin path, at an environment. -/
@[expose] def codes (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → SCtx Φ Δ C Γ →
    BoundEnv (CVal α Φ) Γ → Φ → Code Φ → Prop
  | _, _, .root, _ => fun _ _ => False
  | _, _, .req (Γ := Γ) c _ _ _ s _ _, ρ => codes pe c (cpullEnv (s.weaken Γ) ρ)
  | _, _, .pinL (Γ := Γ) c f arg _ s _ _ _ _, ρ => fun g x => codes pe c (cpullEnv (s.weaken Γ) ρ) g x ∨
      (g = f ∧ x = encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (cpullEnv (s.weaken Γ) ρ)))
  | _, _, .pinR (Γ := Γ) c f arg _ _ _ s _ _, ρ => fun g x => codes pe c (cpullEnv (s.weaken Γ) ρ) g x ∨
      (g = f ∧ x = encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (cpullEnv (s.weaken Γ) ρ)))

/-- Each pin's typed key is new for its prefix. -/
@[expose] def Fresh : {n : Nat} → {Γ : BoundCtx (Ty α) n} → SCtx Φ Δ C Γ → Prop
  | _, _, .root => True
  | _, _, .req c _ _ _ _ _ _ => c.Fresh
  | _, _, .pinL c f arg _ _ _ _ _ _ => (⟨f, arg⟩ : Query Φ _) ∉ c.kn.map Prod.fst ∧ c.Fresh
  | _, _, .pinR c f arg _ _ _ _ _ _ => (⟨f, arg⟩ : Query Φ _) ∉ c.kn.map Prod.fst ∧ c.Fresh

private theorem lift_mem {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') {Kn : List (Query Φ Γ × Tm Empty Φ n)} {p : Query Φ Γ × Tm Empty Φ n}
    (h : p ∈ Kn) : (p.1.rename W, p.2.rename W.toFun) ∈ liftW W Kn :=
  List.mem_map_of_mem h

/-- A pinned code is the code of a known key. -/
theorem codes_keys : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : SCtx Φ Δ C Γ) →
    (ρ : BoundEnv (CVal α Φ) Γ) → ∀ g x, codes pe c ρ g x →
      ∃ p ∈ c.kn, p.1.op = g ∧ encode ((Free.ofSymbol (Φ := Φ) (pe := pe) p.1.arg).eval ρ) = x
  | _, _, .root, _, _, _, h => h.elim
  | _, _, .req (Γ := Γ) c _ _ _ s _ _, ρ, g, x, h => by
    obtain ⟨p, hp, hop, hx⟩ := codes_keys c _ g x h
    refine ⟨_, lift_mem (s.weaken Γ) hp, hop, ?_⟩
    change encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (p.1.arg.rename (s.weaken Γ))).eval ρ) = x
    rw [MultiQueryProofs.eval_rename, hx]
  | _, _, .pinL (Γ := Γ) c f arg _ s _ _ _ _, ρ, g, x, h => by
    rcases h with h | ⟨hg, hx⟩
    · obtain ⟨p, hp, hop, hx⟩ := codes_keys c _ g x h
      refine ⟨_, List.mem_append_left _ (lift_mem (s.weaken Γ) hp), hop, ?_⟩
      change encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (p.1.arg.rename (s.weaken Γ))).eval ρ) = x
      rw [MultiQueryProofs.eval_rename, hx]
    · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hg.symm, ?_⟩
      change encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (arg.rename (s.weaken Γ))).eval ρ) = x
      rw [MultiQueryProofs.eval_rename, hx]
  | _, _, .pinR (Γ := Γ) c f arg _ _ _ s _ _, ρ, g, x, h => by
    rcases h with h | ⟨hg, hx⟩
    · obtain ⟨p, hp, hop, hx⟩ := codes_keys c _ g x h
      refine ⟨_, List.mem_append_left _ (lift_mem (s.weaken Γ) hp), hop, ?_⟩
      change encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (p.1.arg.rename (s.weaken Γ))).eval ρ) = x
      rw [MultiQueryProofs.eval_rename, hx]
    · refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), hg.symm, ?_⟩
      change encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (arg.rename (s.weaken Γ))).eval ρ) = x
      rw [MultiQueryProofs.eval_rename, hx]

/-- At a separated environment, a query that is not a known key evaluates to
a code that is not pinned. -/
theorem not_codes {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ Δ C Γ)
    {ρ : BoundEnv (CVal α Φ) Γ} (sep : Separated ρ) (q : Query Φ Γ) (hq : q ∉ c.kn.map Prod.fst) :
    ¬ codes pe c ρ q.op (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) q.arg).eval ρ)) := by
  intro h
  obtain ⟨p, hp, hop, hx⟩ := codes_keys c ρ _ _ h
  exact hq (MultiQueryProofs.query_eq_of_key (pe := pe) sep p.1 q hop hx ▸ List.mem_map_of_mem hp)

theorem compat_congr : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : SCtx Φ Δ C Γ) →
    {ch₁ ch₂ : Choice α Φ} → (ρ : BoundEnv (CVal α Φ) Γ) →
    (∀ g x, codes pe c ρ g x → ch₁ g x = ch₂ g x) → compat pe ch₁ c ρ → compat pe ch₂ c ρ
  | _, _, .root, _, _, _, _, _ => trivial
  | _, _, .req c _ _ _ _ _ _, _, _, _, hag, h => compat_congr c _ hag h
  | _, _, .pinL c _ _ _ _ _ _ _ _, _, _, _, hag, h =>
    ⟨compat_congr c _ (fun g x h => hag g x (.inl h)) h.1, (hag _ _ (.inr ⟨rfl, rfl⟩)).symm.trans h.2⟩
  | _, _, .pinR c _ _ _ _ _ _ _ _, _, _, _, hag, h =>
    ⟨compat_congr c _ (fun g x h => hag g x (.inl h)) h.1, (hag _ _ (.inr ⟨rfl, rfl⟩)).symm.trans h.2⟩

omit [HasTy Φ (Ty α)] in
private theorem sep_pull {R : Ty α} (s : Shape R) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {ρ : BoundEnv (CVal α Φ) (s.extend Γ).2} (sep : Separated ρ) : Separated (cpullEnv (s.weaken Γ) ρ) :=
  MixedProofs.separated_pull _ (Shape.weaken_injective s Γ) sep

/-- **Pin realization.** Along a fresh path, any admissible choice is patched
at a separated environment into a compatible admissible choice that agrees
with it away from the pinned codes. -/
theorem build : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : SCtx Φ Δ C Γ) → c.Fresh →
    (ch : Choice α Φ) → ChoiceTotal pe ch → (ρ : BoundEnv (CVal α Φ) Γ) → Separated ρ →
    ∃ ch' : Choice α Φ, ChoiceTotal pe ch' ∧ compat pe ch' c ρ ∧
      ∀ g x, ¬ codes pe c ρ g x → ch' g x = ch g x
  | _, _, .root, _, ch, htot, _, _ => ⟨ch, htot, trivial, fun _ _ _ => rfl⟩
  | _, _, .req (Γ := Γ) c _ _ _ s _ _, hf, ch, htot, ρ, sep => build c hf ch htot _ (sep_pull s sep)
  | _, _, .pinL (Γ := Γ) c f arg htrg s _ _ _ _, hf, ch, htot, ρ, sep => by
    obtain ⟨hnew, hd⟩ := hf
    obtain ⟨ch₁, htot₁, hc₁, hag₁⟩ := build c hd ch htot _ (sep_pull s sep)
    let x₀ := encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (cpullEnv (s.weaken Γ) ρ))
    have fresh : ¬ codes pe c (cpullEnv (s.weaken Γ) ρ) f x₀ := not_codes c (sep_pull s sep) ⟨f, arg⟩ hnew
    refine ⟨pinChoice ch₁ f x₀ (cast (congrArg (CVal α Φ) htrg.symm)
        (Sum.inl ((Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Γ)).eval ρ))),
      AdaptiveSumProofs.pin_total htot₁ _ _ _, ⟨?_, SumPayloadProofs.pinChoice_self _ _ _ _⟩, ?_⟩
    · refine compat_congr c _ (fun g x h => ?_) hc₁
      refine (SumPayloadProofs.pinChoice_other _ _ _ _ ?_).symm
      rintro ⟨rfl, rfl⟩
      exact fresh h
    · intro g x h
      rw [SumPayloadProofs.pinChoice_other _ _ _ _ (fun e => h (.inr e))]
      exact hag₁ g x (fun e => h (.inl e))
  | _, _, .pinR (Γ := Γ) c f arg htrg _ _ s _ _, hf, ch, htot, ρ, sep => by
    obtain ⟨hnew, hd⟩ := hf
    obtain ⟨ch₁, htot₁, hc₁, hag₁⟩ := build c hd ch htot _ (sep_pull s sep)
    let x₀ := encode ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (cpullEnv (s.weaken Γ) ρ))
    have fresh : ¬ codes pe c (cpullEnv (s.weaken Γ) ρ) f x₀ := not_codes c (sep_pull s sep) ⟨f, arg⟩ hnew
    refine ⟨pinChoice ch₁ f x₀ (cast (congrArg (CVal α Φ) htrg.symm)
        (Sum.inr ((Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Γ)).eval ρ))),
      AdaptiveSumProofs.pin_total htot₁ _ _ _, ⟨?_, SumPayloadProofs.pinChoice_self _ _ _ _⟩, ?_⟩
    · refine compat_congr c _ (fun g x h => ?_) hc₁
      refine (SumPayloadProofs.pinChoice_other _ _ _ _ ?_).symm
      rintro ⟨rfl, rfl⟩
      exact fresh h
    · intro g x h
      rw [SumPayloadProofs.pinChoice_other _ _ _ _ (fun e => h (.inr e))]
      exact hag₁ g x (fun e => h (.inl e))

/-- Some compatible admissible choice exists at every separated environment. -/
theorem realize (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (c : SCtx Φ Δ C Γ) (hf : c.Fresh) (ρ : BoundEnv (CVal α Φ) Γ) (sep : Separated ρ) :
    ∃ ch : Choice α Φ, ChoiceTotal pe ch ∧ compat pe ch c ρ := by
  obtain ⟨ch, htot, hc, -⟩ := build c hf _ (fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg) ρ sep
  exact ⟨ch, htot, hc⟩

end SCtx

section Leaf

/-- **Generic return reflection.** Two product-calling bodies whose runs
agree under every admissible choice satisfying a predicate that some
admissible choice satisfies at each separated environment. -/
theorem ret_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (Cmp : Choice α Φ → BoundEnv (CVal α Φ) Γ → Prop)
    (hR : ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → ∃ ch, ChoiceTotal pe ch ∧ Cmp ch ρ)
    {t t' : Tm Empty Φ n} {D : Ty α} (d : Derivation Φ Γ₀ Γ t D) (d' : Derivation Φ Γ₀ Γ t' D)
    (hb : ProdCalls (α := α) pe t) (hb' : ProdCalls (α := α) pe t')
    (h : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → Cmp ch ρ →
      mrun (choiceModel pe ch) d ρ = mrun (choiceModel pe ch) d' ρ) :
    AbortEquiv pe Γ₀ Γ t t' D := by
  have runs : ChoiceRuns pe d d' := fun ch _ ρ sep => by
    obtain ⟨ch', htot', hc⟩ := hR ρ sep
    have indep : ∀ {u : Tm Empty Φ n} (e : Derivation Φ Γ₀ Γ u D), ProdCalls (α := α) pe u →
        mrun (choiceModel pe ch) e ρ = mrun (choiceModel pe ch') e ρ := fun e he =>
      SumPayloadProofs.mrun_congr (fun g hprod x => (SumTreeProofs.eval_choice_indep g hprod x).symm) e he ρ
    exact (indep d hb).trans ((h ch' htot' ρ sep hc).trans (indep d' hb').symm)
  exact ReplyQueryProofs.lists_reflect_runs hps (k := 0) (k' := 0) Fin.elim0 Fin.elim0
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) d d' hb hb' runs

/-- The reflection goal under a symbolic-pin path. -/
@[expose] def SGoal (pe : ε) {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ Δ C Γ)
    (t₁ t₂ : Tm Empty Φ n) : Prop :=
  c.OK pe → c.Fresh → ∀ (d₁ : Derivation Φ Γ₀ Γ t₁ C) (d₂ : Derivation Φ Γ₀ Γ t₂ C),
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      SCtx.compat pe ch c ρ → mrun (choiceModel pe ch) d₁ ρ = mrun (choiceModel pe ch) d₂ ρ) →
    AbortEquiv pe Γ₀ Δ (c.fill t₁) (c.fill t₂) C

theorem sgoal_symm {n : Nat} {Γ : BoundCtx (Ty α) n} {c : SCtx Φ Δ C Γ} {t₁ t₂ : Tm Empty Φ n}
    (h : SGoal pe c t₂ t₁) : SGoal pe c t₁ t₂ := fun hc hd d₁ d₂ H =>
  AbortEquiv.symm (h hc hd d₂ d₁ (fun ch htot ρ sep hcp => (H ch htot ρ sep hcp).symm))

/-- **Two returns under symbolic pins.** -/
theorem leaf_leaf (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (c : SCtx Φ Δ C Γ) (F₁ F₂ : LeafFill Φ Γ C) (h₁ : RetLeaf pe F₁) (h₂ : RetLeaf pe F₂) :
    SGoal pe c (bindQueries F₁.q F₁.body) (bindQueries F₂.q F₂.body) := by
  intro _ hf d₁ d₂ H
  obtain ⟨k₁, q₁, b₁, e₁⟩ := F₁
  obtain ⟨k₂, q₂, b₂, e₂⟩ := F₂
  cases k₁ with
  | succ k => exact h₁.elim
  | zero =>
    cases k₂ with
    | succ k => exact h₂.elim
    | zero =>
      refine SCtx.fill_abort c (ret_reflect hps (fun ch ρ => SCtx.compat pe ch c ρ)
        (SCtx.realize hps c hf) e₁ e₂ h₁.2 h₂.2 (fun ch htot ρ sep hcp => ?_))
      exact (runs_eq e₁ d₁ ch htot ρ sep).trans ((H ch htot ρ sep hcp).trans (runs_eq d₂ e₂ ch htot ρ sep))

/-- **A return against a request under symbolic pins.** -/
theorem leaf_req (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (c : SCtx Φ Δ C Γ) (F : LeafFill Φ Γ C) (hF : RetLeaf pe F) {g : Φ} (hg : ¬ IsPure pe g)
    {a : Tm Empty Φ n} (da : Derivation Φ Γ₀ Γ a (instrSrc (τ := Ty α) g)) (hp : Pure pe a)
    (hc : ProdCalls (α := α) pe a) {u : Tm Empty Φ (n + 1)}
    (du : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) u C) :
    SGoal pe c (bindQueries F.q F.body) (.let₁ (.op g a) u) := by
  intro _ hf d₁ d₂ H
  obtain ⟨k₁, q₁, b₁, e₁⟩ := F
  cases k₁ with
  | succ k => exact hF.elim
  | zero =>
    refine SCtx.fill_abort c ?_
    rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
    · obtain ⟨ch', htot', hcp⟩ := SCtx.realize hps c hf ρ sep
      have run := H ch' htot' ρ sep hcp
      obtain ⟨v, hv⟩ := SpineAlignProofs.leaf_pure (ch := ch') e₁ hF.1 hF.2 ρ
      obtain ⟨w, hw⟩ := SpineAlignProofs.leaf_pure (ch := ch') da hp hc ρ
      have r₂ := FreeReqProofs.mrun_req (ch := ch') hg da du ρ hw
      exact absurd (hv.symm.trans ((runs_eq e₁ d₁ ch' htot' ρ sep).trans (run.trans
        ((runs_eq d₂ (.let₁ (.op (f := g) da) du) ch' htot' ρ sep).trans r₂))))
        SpineAlignProofs.pure_ne_pending
    · exact DeadReplyProofs.dead_collapse hdead d₁ d₂

end Leaf

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeProofs
