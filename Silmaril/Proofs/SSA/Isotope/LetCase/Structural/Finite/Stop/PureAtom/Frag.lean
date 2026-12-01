module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure

/-! # Compiling the fragment to control trees

- `compile`: every well-typed term of `Frag` is natively equal to a typed
  control tree with pure case operations, effectful requests and return
  leaves. Cases and requests are translated node for node, and `beta` is
  native `letBeta`.
- `frag_iff`: `AbortEquiv ↔ ValidAt` for any two typed terms of the
  fragment, through `ClosureProofs.ctl_iff`.
- `frag_tree`: a fixed test tree with residuals of a fragment kit is in the
  fragment. The kits of `Ragged`, `Phase`, `DeepSeg` and `SegSpec` are
  fragment kits, so their programs compare across kits and depths
  (`tree_iff`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FragProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

omit [HasEff Φ ε] in
private theorem op_inv {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {X : Ty α}
    (h : HasType Φ Γ₀ Γ t X) {f : Φ} {a : Tm Empty Φ n} (ht : t = .op f a) :
    X = instrTrg (τ := Ty α) f ∧ HasType Φ Γ₀ Γ a (instrSrc (τ := Ty α) f) := by
  cases h <;> cases ht
  exact ⟨rfl, ‹_›⟩

/-- **Compilation.** A typed term of the fragment is natively a typed
control tree with pure cases, effectful requests and returns. -/
theorem compile : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {t : Tm Empty Φ n} → Frag pe Γ t →
    ∀ {C : Ty α}, HasType Φ Γ₀ Γ t C →
      ∃ T : ControlTree Φ Γ, ∃ F : T.Fill C,
        Equiv pe Γ₀ Γ t (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F := by
  intro n Γ t h
  induction h with
  | ret hp hc =>
    intro C ht
    exact ⟨.leaf, ⟨0, Fin.elim0, _, Classical.choice (Derivation.ofHasType ht)⟩, .refl ht, trivial,
      hp, hc⟩
  | @case n Γ f s A B htrg l r hf _ _ ihl ihr =>
    intro C ht
    cases ht with
    | case he hl hr =>
      obtain ⟨hX, _⟩ := op_inv he rfl
      have hAB := hX.trans htrg
      cases hAB
      obtain ⟨Tl, Fl, El, ol, rl⟩ := ihl hl
      obtain ⟨Tr, Fr, Er, or_, rr⟩ := ihr hr
      exact ⟨.node f s htrg Tl Tr, (Fl, Fr), Equiv.case (.refl he) El Er, ⟨hf, ol, or_⟩, rl, rr⟩
  | @req n Γ g s k hg _ ih =>
    intro C ht
    cases ht with
    | let₁ ha hk =>
      obtain ⟨hX, _⟩ := op_inv ha rfl
      subst hX
      obtain ⟨Tk, Fk, Ek, ok, rk⟩ := ih hk
      exact ⟨.req g s Tk, Fk, Equiv.let₁ (.refl ha) Ek, ⟨hg, ok⟩, rk⟩
  | beta hp _ ih =>
    intro C ht
    cases ht with
    | let₁ ha hb =>
      obtain ⟨T, F, E, o, r⟩ := ih (hb.instantiate ha)
      exact ⟨T, F, (Equiv.letBeta hp ha hb).trans E, o, r⟩

/-- **Completeness for the fragment.** -/
theorem frag_iff (hps : PureSum (α := α) (Φ := Φ) pe) {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}
    {t u : Tm Empty Φ d} (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : Frag pe Δ t) (hu : Frag pe Δ u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  obtain ⟨T, F, Et, oT, rT⟩ := compile ht e₁.toHasType
  obtain ⟨U, G, Eu, oU, rU⟩ := compile hu e₂.toHasType
  have valid : ValidAt pe (T.derivation F) (U.derivation G) :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv (T.derivation F) e₁ (.equiv Et.symm)) h)
      (validAt_of_abortEquiv e₂ (U.derivation G) (.equiv Eu))
  have core := (ClosureProofs.ctl_iff hps T U F G oT oU rT rU).mpr valid
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv Et
  have N' : AbortEquiv pe Γ₀ Δ _ _ C := .equiv Eu.symm
  exact N.trans (core.trans N')

section Kits

variable {C : Ty α}

theorem fragKit_ret : FragKit pe (retKit (Φ := Φ) (C := C) pe) := fun _ hx => .ret hx.1 hx.2

theorem frag_spine {n : Nat} {Γ : BoundCtx (Ty α) n} : (sp : Spine Φ Γ) →
    {body : Tm Empty Φ sp.size} → sp.Effectful pe → Pure pe body → ProdCalls (α := α) pe body →
      Frag pe Γ (sp.requests body)
  | .done, _, _, hp, hc => .ret hp hc
  | .step g a rest, _, he, hp, hc => .req g a he.1 (frag_spine rest he.2 hp hc)

theorem fragKit_spine : FragKit pe (spineKit (Φ := Φ) (C := C) pe) :=
  fun x hx => frag_spine x.sp hx.1 hx.2.1 hx.2.2

theorem fragKit_or {K₁ K₂ : LeafKit Φ C} (h₁ : FragKit pe K₁) (h₂ : FragKit pe K₂) :
    FragKit pe (orKit K₁ K₂) := fun x hx =>
  match x, hx with
  | .inl x, hx => h₁ x hx
  | .inr y, hy => h₂ y hy

/-- **A fixed test tree with fragment residuals is in the fragment.** -/
theorem frag_tree {K : LeafKit Φ C} (hK : FragKit pe K) {d : Nat} {Δ : BoundCtx (Ty α) d} :
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) → (W : BoundCtx.Renaming Δ Γ) →
      (F : T.LFill K) → T.TestsPure pe → T.LOK K F → Frag pe Γ (T.term W (T.toFillL K F))
  | _, _, .leaf, _, x, _, hx => hK x hx
  | _, Γ, .node k (A := A) (B := B) htrg l r, W, F, hP, hF =>
    .case k.op (k.arg.rename W) htrg hP.1
      (frag_tree hK l (W.comp (BoundCtx.Renaming.succ Γ A)) F.1 hP.2.1 hF.1)
      (frag_tree hK r (W.comp (BoundCtx.Renaming.succ Γ B)) F.2 hP.2.2 hF.2)

theorem fragKit_step (KO : {n : Nat} → {Δ : BoundCtx (Ty α) (n + 1)} → Query Φ Δ → Prop)
    {K : LeafKit Φ C} (hK : FragKit pe K) : FragKit pe (stepKit pe KO K) := fun L h =>
  .req L.g L.a h.1 (frag_tree hK L.next _ L.fill h.2.1 h.2.2.2)

theorem fragKit_req {K : LeafKit Φ C} (hK : FragKit pe K) : FragKit pe (reqKit pe K) := fun L h =>
  .req L.g L.a h.1 (frag_tree hK L.next _ L.fill h.2.1 h.2.2.2)

theorem fragKit_ragged : (k : Nat) → FragKit pe (raggedKit (Φ := Φ) (C := C) pe k)
  | 0 => fragKit_ret
  | k + 1 => fragKit_or fragKit_ret (fragKit_req (fragKit_ragged k))

theorem fragKit_phase (rk : Φ → Nat) : (d k : Nat) → FragKit pe (phaseKit (Φ := Φ) (C := C) pe rk d k)
  | _, 0 => fragKit_ret
  | d, k + 1 => fragKit_or fragKit_ret (fragKit_step _ (fragKit_phase rk (d + 1) k))

theorem fragKit_seg : (k : Nat) → FragKit pe (segKit (Φ := Φ) (C := C) pe k)
  | 0 => fragKit_spine
  | k + 1 => fragKit_req (fragKit_seg k)

theorem fragKit_one {K0 : LeafKit Φ C} (h0 : FragKit pe K0) : FragKit pe (oneKit K0 pe) :=
  fragKit_or fragKit_ret (fragKit_step _ h0)

/-- **Completeness across kits.** Two fixed-test programs with fragment
residuals, of any kits and depths. -/
theorem tree_iff (hps : PureSum (α := α) (Φ := Φ) pe) {K K' : LeafKit Φ C} (hK : FragKit pe K)
    (hK' : FragKit pe K') {d : Nat} {Δ : BoundCtx (Ty α) d} (T T' : TestTree Φ Δ Δ)
    (F : T.LFill K) (F' : T'.LFill K') (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hF : T.LOK K F) (hF' : T'.LOK K' F') :
    AbortEquiv pe Γ₀ Δ (T.term (.id Δ) (T.toFillL K F)) (T'.term (.id Δ) (T'.toFillL K' F')) C ↔
      ValidAt pe (T.derivation (.id Δ) (T.toFillL K F)) (T'.derivation (.id Δ) (T'.toFillL K' F')) :=
  frag_iff hps _ _ (frag_tree hK T _ F hP hF) (frag_tree hK' T' _ F' hP' hF')

end Kits

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FragProofs
