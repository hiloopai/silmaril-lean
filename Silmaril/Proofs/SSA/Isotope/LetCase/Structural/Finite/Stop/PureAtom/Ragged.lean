module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Ragged.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepSeg

/-! # Segments that may return or request, at different depths

`raggedKit pe k` is lawful and reflecting, by induction on `k`:
- returns reflect by the spine result with empty spines;
- request steps reflect by `DeepSegProofs.reflects_req`;
- a return against a request (`cross_ret_req`): at a separated environment,
  in one compatible admissible choice, the return's run is a returned value
  (`leaf_pure`) and the request's run is pending, which differ
  (`pure_ne_pending`). Without any environment, both collapse natively.

Lifting a residual to a larger bound keeps its body and derivation, so two
programs with different bounds are compared at the larger one.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RaggedProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumTreeProofs (compat Distinct build)
open DeepSegProofs (Lawful Reflects)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {C : Ty α}
set_option backward.isDefEq.respectTransparency false

section Lawful

theorem lawful_ret : Lawful (retKit (Φ := Φ) (C := C) pe) :=
  ⟨fun _ _ => rfl, fun _ _ h => ⟨h.1.rename _, QueryReplayProofs.prodCalls_rename _ h.2⟩⟩

theorem lawful_or {K₁ K₂ : LeafKit Φ C} (h₁ : Lawful K₁) (h₂ : Lawful K₂) :
    Lawful (orKit K₁ K₂) :=
  ⟨fun W x => match x with
    | .inl x => h₁.1 W x
    | .inr y => h₂.1 W y,
   fun W x h => match x, h with
    | .inl x, h => h₁.2 W x h
    | .inr y, h => h₂.2 W y h⟩

theorem lawful_ragged : (k : Nat) → Lawful (raggedKit (Φ := Φ) (C := C) pe k)
  | 0 => lawful_ret
  | k + 1 => lawful_or lawful_ret (DeepSegProofs.lawful_req (lawful_ragged k))

end Lawful

section Reflect

/-- Path-compatible reflection across two kits. -/
@[expose] def Cross (pe : ε) (K₁ K₂ : LeafKit Φ C) : Prop :=
  ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} (P : TreePath Φ Γ), Distinct P → ∀ (x : K₁.Leaf Γ)
    (y : K₂.Leaf Γ), K₁.ok x → K₂.ok y →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe P ch ρ →
        mrun (choiceModel pe ch) (K₁.deriv x) ρ = mrun (choiceModel pe ch) (K₂.deriv y) ρ) →
    AbortEquiv pe Γ₀ Γ (K₁.term x) (K₂.term y) C

theorem reflects_or {K₁ K₂ : LeafKit Φ C} (h₁ : Reflects pe K₁) (h₂ : Reflects pe K₂)
    (hc : Cross pe K₁ K₂) : Reflects pe (orKit K₁ K₂) := by
  intro n Γ P hd x y hx hy h
  match x, y, hx, hy with
  | .inl x, .inl y, hx, hy => exact h₁ P hd x y hx hy h
  | .inr x, .inr y, hx, hy => exact h₂ P hd x y hx hy h
  | .inl x, .inr y, hx, hy => exact hc P hd x y hx hy h
  | .inr x, .inl y, hx, hy =>
    exact AbortEquiv.symm (hc P hd y x hy hx (fun ch htot ρ sep hcp => (h ch htot ρ sep hcp).symm))

theorem reflects_ret (hps : PureSum (α := α) (Φ := Φ) pe) :
    Reflects pe (retKit (Φ := Φ) (C := C) pe) :=
  fun {_} {Γ} P hd x y hx hy h => ControlSpineProofs.leaf_reflect hps P hd
    (⟨Spine.done (Δ := Γ), x.body, x.deriv⟩ : SpineLeaf Φ Γ C) ⟨Spine.done (Δ := Γ), y.body, y.deriv⟩
    ⟨trivial, hx.1, hx.2⟩ ⟨trivial, hy.1, hy.2⟩ h

/-- **Return against request.** In one compatible admissible choice at a
separated environment, a return is a value and a request is pending. -/
theorem cross_ret_req (hps : PureSum (α := α) (Φ := Φ) pe) (K : LeafKit Φ C) :
    Cross pe (retKit (Φ := Φ) (C := C) pe) (reqKit pe K) := by
  intro n Γ P hd x L hx hL h
  rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
  · have htot0 : ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
      fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg
    obtain ⟨ch', htot', hc, -⟩ := build P hd _ htot0 ρ sep
    have run := h ch' htot' ρ sep hc
    change mrun _ x.deriv ρ =
      mrun _ (.let₁ (.op (f := L.g) L.a.derivation) (L.next.derivation _ _)) ρ at run
    rw [ReplyQueryProofs.mrun_request hL.1] at run
    obtain ⟨v, hv⟩ := SpineAlignProofs.leaf_pure (ch := ch') x.deriv hx.1 hx.2 ρ
    rw [hv] at run
    exact absurd run SpineAlignProofs.pure_ne_pending
  · exact DeadReplyProofs.dead_collapse hdead x.deriv ((reqKit pe K).deriv L)

theorem reflects_ragged (hps : PureSum (α := α) (Φ := Φ) pe) :
    (k : Nat) → Reflects pe (raggedKit (Φ := Φ) (C := C) pe k)
  | 0 => reflects_ret hps
  | k + 1 => reflects_or (reflects_ret hps)
      (DeepSegProofs.reflects_req hps (lawful_ragged k) (reflects_ragged hps k))
      (cross_ret_req hps _)

/-- **Completeness at a common bound.** -/
theorem ragged_iff_at (hps : PureSum (α := α) (Φ := Φ) pe) (k : Nat) {d : Nat}
    {Δ : BoundCtx (Ty α) d} (T T' : TestTree Φ Δ Δ) (F : T.LFill (raggedKit (C := C) pe k))
    (F' : T'.LFill (raggedKit (C := C) pe k)) (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hF : T.LOK _ F) (hF' : T'.LOK _ F') :
    AbortEquiv pe Γ₀ Δ (T.term (.id Δ) (T.toFillL _ F)) (T'.term (.id Δ) (T'.toFillL _ F')) C ↔
      ValidAt pe (T.derivation (.id Δ) (T.toFillL _ F))
        (T'.derivation (.id Δ) (T'.toFillL _ F')) :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h =>
    DeepSegProofs.basis_path_reflect hps (lawful_ragged k) (reflects_ragged hps k) .root
      (show Distinct (TreePath.root (Φ := Φ) (Δ := Δ)) from trivial) T T' F F' hP hP' hF hF'
      (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Reflect

section Lift

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

omit [HasEff Φ ε] in
theorem toFillL_map {K K' : LeafKit Φ C}
    (f : {n : Nat} → {Γ : BoundCtx (Ty α) n} → K.Leaf Γ → K'.Leaf Γ)
    (hf : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} (x : K.Leaf Γ),
      (⟨K'.term (f x), K'.deriv (f x)⟩ : LeafBody Φ Γ C) = ⟨K.term x, K.deriv x⟩) :
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) → (F : T.LFill K) →
      T.toFillL K' (T.mapLeaves f F) = T.toFillL K F
  | _, _, .leaf, x => hf x
  | _, _, .node _ _ l r, F => by
    change (l.toFillL K' (l.mapLeaves f F.1), r.toFillL K' (r.mapLeaves f F.2)) =
      (l.toFillL K F.1, r.toFillL K F.2)
    rw [toFillL_map f hf l F.1, toFillL_map f hf r F.2]

omit [HasEff Φ ε] in
theorem mapLeaves_ok {K K' : LeafKit Φ C}
    (f : {n : Nat} → {Γ : BoundCtx (Ty α) n} → K.Leaf Γ → K'.Leaf Γ)
    (hf : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} (x : K.Leaf Γ), K.ok x → K'.ok (f x)) :
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) → (F : T.LFill K) →
      T.LOK K F → T.LOK K' (T.mapLeaves f F)
  | _, _, .leaf, x, h => hf x h
  | _, _, .node _ _ l r, F, h => ⟨mapLeaves_ok f hf l F.1 h.1, mapLeaves_ok f hf r F.2 h.2⟩

/-- Request steps with the same next residual bodies have the same body. -/
theorem req_congr {K K' : LeafKit Φ C} {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g))
    (next : TestTree Φ (Γ.snoc (instrTrg (τ := Ty α) g)) (Γ.snoc (instrTrg (τ := Ty α) g)))
    (F : next.LFill K) (F' : next.LFill K') (h : next.toFillL K F = next.toFillL K' F') :
    (⟨(reqKit pe K).term ⟨g, a, next, F⟩, (reqKit pe K).deriv ⟨g, a, next, F⟩⟩ : LeafBody Φ Γ C) =
      ⟨(reqKit pe K').term ⟨g, a, next, F'⟩, (reqKit pe K').deriv ⟨g, a, next, F'⟩⟩ := by
  change (⟨.let₁ (.op g a.term) (next.term (.id _) (next.toFillL K F)),
      .let₁ (.op (f := g) a.derivation) (next.derivation (.id _) (next.toFillL K F))⟩ :
        LeafBody Φ Γ C) =
    ⟨.let₁ (.op g a.term) (next.term (.id _) (next.toFillL K' F')),
      .let₁ (.op (f := g) a.derivation) (next.derivation (.id _) (next.toFillL K' F'))⟩
  rw [h]

/-- Lifting keeps the body and the derivation. -/
theorem lift_body : (k : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (x : (raggedKit (Φ := Φ) (C := C) pe k).Leaf Γ) →
    (⟨(raggedKit pe (k + 1)).term (liftLeaf pe k x), (raggedKit pe (k + 1)).deriv (liftLeaf pe k x)⟩ :
      LeafBody Φ Γ C) = ⟨(raggedKit pe k).term x, (raggedKit pe k).deriv x⟩
  | 0, _, _, _ => rfl
  | _ + 1, _, _, .inl _ => rfl
  | k + 1, _, _, .inr L =>
    req_congr (pe := pe) (K := raggedKit pe (k + 1)) (K' := raggedKit pe k) L.g L.a L.next _ L.fill
      (toFillL_map (liftLeaf pe k) (lift_body k) L.next L.fill)

/-- Lifting keeps `ok`. -/
theorem lift_ok : (k : Nat) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (x : (raggedKit (Φ := Φ) (C := C) pe k).Leaf Γ) → (raggedKit pe k).ok x →
      (raggedKit pe (k + 1)).ok (liftLeaf pe k x)
  | 0, _, _, _, h => h
  | _ + 1, _, _, .inl _, h => h
  | k + 1, _, _, .inr L, h =>
    ⟨h.1, h.2.1, h.2.2.1, mapLeaves_ok (liftLeaf pe k) (lift_ok k) L.next L.fill h.2.2.2⟩

/-- A program at bound `k` is a program at any larger bound, with the same
body and derivation. -/
theorem exists_lift {k m : Nat} (hkm : k ≤ m) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (T : TestTree Φ Δ Γ) (F : T.LFill (raggedKit (C := C) pe k)) (hF : T.LOK _ F) :
    ∃ G : T.LFill (raggedKit (C := C) pe m), T.toFillL _ G = T.toFillL _ F ∧ T.LOK _ G := by
  induction m, hkm using Nat.le_induction with
  | base => exact ⟨F, rfl, hF⟩
  | succ m _ ih =>
    obtain ⟨G, hG, hok⟩ := ih
    exact ⟨T.mapLeaves (liftLeaf pe m) G, (toFillL_map _ (lift_body m) T G).trans hG,
      mapLeaves_ok _ (lift_ok m) T G hok⟩

/-- **Completeness at different bounds.** -/
theorem ragged_iff (hps : PureSum (α := α) (Φ := Φ) pe) (k k' : Nat) (T T' : TestTree Φ Δ Δ)
    (F : T.LFill (raggedKit (C := C) pe k)) (F' : T'.LFill (raggedKit (C := C) pe k'))
    (hP : T.TestsPure pe) (hP' : T'.TestsPure pe) (hF : T.LOK _ F) (hF' : T'.LOK _ F') :
    AbortEquiv pe Γ₀ Δ (T.term (.id Δ) (T.toFillL _ F)) (T'.term (.id Δ) (T'.toFillL _ F')) C ↔
      ValidAt pe (T.derivation (.id Δ) (T.toFillL _ F))
        (T'.derivation (.id Δ) (T'.toFillL _ F')) := by
  obtain ⟨G, hG, hGok⟩ := exists_lift (Nat.le_max_left k k') T F hF
  obtain ⟨G', hG', hGok'⟩ := exists_lift (Nat.le_max_right k k') T' F' hF'
  rw [← hG, ← hG']
  exact ragged_iff_at hps _ T T' G G' hP hP' hGok hGok'

end Lift

section Unroll

omit [HasEff Φ ε] in
theorem let_congr {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Γ (instrSrc (τ := Ty α) g))
    {t₁ t₂ : Tm Empty Φ (n + 1)} {d₁ : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) t₁ C}
    {d₂ : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) t₂ C}
    (h : (⟨t₁, d₁⟩ : LeafBody Φ _ C) = ⟨t₂, d₂⟩) :
    (⟨.let₁ (.op g a.term) t₁, .let₁ (.op (f := g) a.derivation) d₁⟩ : LeafBody Φ Γ C) =
      ⟨.let₁ (.op g a.term) t₂, .let₁ (.op (f := g) a.derivation) d₂⟩ := by
  cases h
  rfl

/-- Unrolling keeps the body and the derivation. -/
theorem unroll_body : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (sp : Spine Φ Δ) →
    (body : Tm Empty Φ sp.size) → (d : Derivation Φ Γ₀ sp.finalCtx body C) →
    (⟨(raggedKit pe sp.depth).term (unroll pe sp body d),
        (raggedKit pe sp.depth).deriv (unroll pe sp body d)⟩ : LeafBody Φ Δ C) =
      ⟨sp.requests body, sp.requestsDerivation d⟩
  | _, _, .done, _, _ => rfl
  | _, _, .step g a rest, body, d => let_congr g a (unroll_body rest body d)

/-- Unrolling keeps `ok`. -/
theorem unroll_ok : {n : Nat} → {Δ : BoundCtx (Ty α) n} → (sp : Spine Φ Δ) →
    (body : Tm Empty Φ sp.size) → (d : Derivation Φ Γ₀ sp.finalCtx body C) →
    sp.Effectful pe → Pure pe body → ProdCalls (α := α) pe body →
      (raggedKit pe sp.depth).ok (unroll pe sp body d)
  | _, _, .done, _, _, _, hp, hc => ⟨hp, hc⟩
  | _, _, .step _ _ rest, body, d, he, hp, hc =>
    ⟨he.1, trivial, (fun _ h => by cases h), unroll_ok rest body d he.2 hp hc⟩

end Unroll

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RaggedProofs
