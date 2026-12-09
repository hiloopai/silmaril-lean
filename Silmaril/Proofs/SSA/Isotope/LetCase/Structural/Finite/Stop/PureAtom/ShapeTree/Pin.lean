module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.FreeReq

/-! # Symbolic pins

`SCtx` is a typed path closure for shape trees whose pins are symbolic: a
declared-pure test `case f(arg) of inl x ⇒ … | inr y ⇒ R` whose payload `x`
is dispatched by shape (`Shape.disp`), entered at one shape `s` of the
payload, pins `f(arg)` to the whole tagged value `inl sym`, where `sym` is
the shape's symbol over its fresh atoms (`pinL`; `pinR` is the same on the
`inr` side). Every unchosen branch is kept: the other shapes `K` and the
other summand. A whole-shape pin (`pin`) enters `let y = f(arg)` dispatched
at every shape of `f`'s result at one shape `s`, and pins `f(arg)` to the
whole symbol of `s`. Request steps (`req`) are as in
`PCtx.shapeS`. Unlike `PCtx`, whose pins are injections of a variable, the
known values here are injections of constructed symbols (pairs, nested
injections).

- `fill_abort`: filling is a congruence.
- `desc`: equal closed runs give equal hole runs at every separated
  environment and admissible choice compatible with the pins (`compat`),
  where a pin answers the reconstructed tagged shape value.
- `known_subst`: under the closure, each known call can be replaced by its
  known symbol anywhere in the hole, natively (up to repair). For the newest
  pin this is `collapse_hole_left` (`_right` for `pinR`) with the payload's dispatch carrying the
  hole, the hole substituted into the old context (`disp_bsubst`) for the
  call, and, for the injection of the dispatched payload, shape by shape
  (`disp_ext`, `disp_reify_sub` at a `relocate`d substitution). Older pins
  are carried through each step by substitution into the old context
  (`disp_hole_inst`). For a whole-shape pin the call is first read as the
  bound variable (`let_cse`, pure common subexpressions) and then as the
  shape's symbol (`pin_localS`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ClosureProofs (upd upd_self upd_ne upd_cases upd_cases₂ upd_typed dispD)
open FreeReqProofs (FQuery fkey liftF fkey_rename)
open MixedProofs (cpullEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- A typed path closure with symbolic pins. -/
inductive SCtx (Φ : Type) [HasTy Φ (Ty α)] [HasEff Φ ε] (pe : ε) (Δ : BoundCtx (Ty α) d) (C : Ty α) :
    {n : Nat} → BoundCtx (Ty α) n → Type where
  | root : SCtx Φ pe Δ C Δ
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (g : Φ)
      (a : Tm Empty Φ n) (ha : HasType Φ Γ₀ Γ a (instrSrc (τ := Ty α) g)) (s : Shape (instrTrg (τ := Ty α) g))
      (K : (s' : Shape (instrTrg (τ := Ty α) g)) → Tm Empty Φ (s'.extend Γ).1)
      (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C) : SCtx Φ pe Δ C (s.extend Γ).2
  | pinL {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (f : Φ)
      (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f)) {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
      (s : Shape A) (K : (s' : Shape A) → Tm Empty Φ (s'.extend Γ).1)
      (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C) (R : Tm Empty Φ (n + 1))
      (dR : HasType Φ Γ₀ (Γ.snoc B) R C) : SCtx Φ pe Δ C (s.extend Γ).2
  | pinR {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (f : Φ)
      (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f)) {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
      (L : Tm Empty Φ (n + 1)) (dL : HasType Φ Γ₀ (Γ.snoc A) L C) (s : Shape B)
      (K : (s' : Shape B) → Tm Empty Φ (s'.extend Γ).1)
      (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C) : SCtx Φ pe Δ C (s.extend Γ).2
  | pin {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (f : Φ)
      (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f)) (s : Shape (instrTrg (τ := Ty α) f))
      (K : (s' : Shape (instrTrg (τ := Ty α) f)) → Tm Empty Φ (s'.extend Γ).1)
      (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C) : SCtx Φ pe Δ C (s.extend Γ).2

/-- A pure call answered by the model, then bound. -/
theorem mrun_let_pinned {ch : Choice α Φ} {n : Nat} {Γ : BoundCtx (Ty α) n} {f : Φ}
    (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f)) {k : Tm Empty Φ (n + 1)} {D : Ty α}
    (dk : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) f)) k D) (ρ : BoundEnv (CVal α Φ) Γ)
    {V : CVal α Φ (instrTrg (τ := Ty α) f)} (hv : (choiceModel pe ch).eval f (arg.eval ρ) = pure V) :
    mrun (choiceModel pe ch) (.let₁ (.op (f := f) arg.derivation) dk) ρ =
      mrun (choiceModel pe ch) dk (ρ.snoc V) := by
  change ((mrun _ arg.derivation ρ >>= (choiceModel pe ch).eval f) >>= _) = _
  rw [FreeReqProofs.mrun_free ch arg ρ]
  erw [pure_bind]
  rw [hv]
  erw [pure_bind]
  rfl

namespace SCtx

@[expose] noncomputable def fill : {n : Nat} → {Γ : BoundCtx (Ty α) n} → SCtx Φ pe Δ C Γ → Tm Empty Φ n → Tm Empty Φ d
  | _, _, .root, t => t
  | _, _, .req (Γ := Γ) c g a _ s K _, t => c.fill (.let₁ (.op g a) (Shape.disp _ Γ (upd K s t)))
  | _, _, .pinL (Γ := Γ) c f arg (A := A) _ s K _ R _, t =>
      c.fill (.case (.op f arg.term) (Shape.disp A Γ (upd K s t)) R)
  | _, _, .pinR (Γ := Γ) c f arg (B := B) _ L _ s K _, t =>
      c.fill (.case (.op f arg.term) L (Shape.disp B Γ (upd K s t)))
  | _, _, .pin (Γ := Γ) c f arg s K _, t => c.fill (.let₁ (.op f arg.term) (Shape.disp _ Γ (upd K s t)))

theorem fill_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : SCtx Φ pe Δ C Γ) → {t : Tm Empty Φ n} →
    HasType Φ Γ₀ Γ t C → HasType Φ Γ₀ Δ (c.fill t) C
  | _, _, .root, _, h => h
  | _, _, .req c _ _ ha s _ dK, _, h =>
    fill_typed c (.let₁ (.op ha) (upd_typed dK s h))
  | _, _, .pinL c _ arg htrg s _ dK _ dR, _, h =>
    fill_typed c (.case (opDerivation htrg arg.derivation).toHasType (upd_typed dK s h) dR)
  | _, _, .pinR c _ arg htrg _ dL s _ dK, _, h =>
    fill_typed c (.case (opDerivation htrg arg.derivation).toHasType dL (upd_typed dK s h))
  | _, _, .pin c _ arg s _ dK, _, h => fill_typed c (.let₁ (.op arg.derivation.toHasType) (upd_typed dK s h))

/-- Pins are declared pure and requests effectful. -/
@[expose] def OK (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → SCtx Φ pe Δ C Γ → Prop
  | _, _, .root => True
  | _, _, .req c g a _ _ _ _ => ¬ IsPure pe g ∧ c.OK pe ∧ Pure pe a ∧ ProdCalls (α := α) pe a
  | _, _, .pinL c f _ _ _ _ _ _ _ => IsPure pe f ∧ c.OK pe
  | _, _, .pinR c f _ _ _ _ _ _ _ => IsPure pe f ∧ c.OK pe
  | _, _, .pin c f _ _ _ _ => IsPure pe f ∧ ¬ ProdTy (instrTrg (τ := Ty α) f) ∧ c.OK pe

/-- Known calls and their symbolic values. -/
@[expose] def kn : {n : Nat} → {Γ : BoundCtx (Ty α) n} → SCtx Φ pe Δ C Γ → List (FQuery Φ pe Γ × Tm Empty Φ n)
  | _, _, .root => []
  | _, _, .req (Γ := Γ) c _ _ _ s _ _ => liftF (s.weaken Γ) c.kn
  | _, _, .pinL (Γ := Γ) c f arg _ s _ _ _ _ =>
      liftF (s.weaken Γ) c.kn ++ [(⟨f, arg.rename (s.weaken Γ)⟩, .inl (s.symbol Γ).term)]
  | _, _, .pinR (Γ := Γ) c f arg _ _ _ s _ _ =>
      liftF (s.weaken Γ) c.kn ++ [(⟨f, arg.rename (s.weaken Γ)⟩, .inr (s.symbol Γ).term)]
  | _, _, .pin (Γ := Γ) c f arg s _ _ =>
      liftF (s.weaken Γ) c.kn ++ [(⟨f, arg.rename (s.weaken Γ)⟩, (s.symbol Γ).term)]

/-- Choices and environments compatible with the pins. -/
@[expose] def compat (pe : ε) (ch : Choice α Φ) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → SCtx Φ pe Δ C Γ →
    BoundEnv (CVal α Φ) Γ → Prop
  | _, _, .root, _ => True
  | _, _, .req (Γ := Γ) c _ _ _ s _ _, ρ => compat pe ch c (cpullEnv (s.weaken Γ) ρ)
  | _, _, .pinL (Γ := Γ) c f arg htrg s _ _ _ _, ρ =>
      compat pe ch c (cpullEnv (s.weaken Γ) ρ) ∧
        ch f (encode (arg.eval (cpullEnv (s.weaken Γ) ρ))) =
          some (cast (congrArg (CVal α Φ) htrg.symm)
            (Sum.inl ((Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Γ)).eval ρ)))
  | _, _, .pinR (Γ := Γ) c f arg htrg _ _ s _ _, ρ =>
      compat pe ch c (cpullEnv (s.weaken Γ) ρ) ∧
        ch f (encode (arg.eval (cpullEnv (s.weaken Γ) ρ))) =
          some (cast (congrArg (CVal α Φ) htrg.symm)
            (Sum.inr ((Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Γ)).eval ρ)))
  | _, _, .pin (Γ := Γ) c f arg s _ _, ρ =>
      compat pe ch c (cpullEnv (s.weaken Γ) ρ) ∧
        ch f (encode (arg.eval (cpullEnv (s.weaken Γ) ρ))) =
          some ((Free.ofSymbol (Φ := Φ) (pe := pe) (s.symbol Γ)).eval ρ)

/-- Filling is a repaired congruence. -/
theorem fill_abort : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : SCtx Φ pe Δ C Γ) →
    {t u : Tm Empty Φ n} → AbortEquiv pe Γ₀ Γ t u C → AbortEquiv pe Γ₀ Δ (c.fill t) (c.fill u) C
  | _, _, .root, _, _, h => h
  | _, _, .req (Γ := Γ) c _ _ ha _ _ dK, _, _, h =>
    fill_abort c (FreeReqProofs.request_congrT ha (ShapeDispProofs.disp_congr _
      (upd_cases₂ (M := fun s' x y => AbortEquiv pe Γ₀ (s'.extend Γ).2 x y C) h
        (fun s' _ => Refinement.refl (dK s')))))
  | _, _, .pinL (Γ := Γ) c _ arg htrg _ _ dK _ dR, _, _, h =>
    fill_abort c (Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType)
      (ShapeDispProofs.disp_congr _
        (upd_cases₂ (M := fun s' x y => AbortEquiv pe Γ₀ (s'.extend Γ).2 x y C) h
          (fun s' _ => Refinement.refl (dK s'))))
      (Refinement.refl dR))
  | _, _, .pinR (Γ := Γ) c _ arg htrg _ dL _ _ dK, _, _, h =>
    fill_abort c (Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType)
      (Refinement.refl dL)
      (ShapeDispProofs.disp_congr _
        (upd_cases₂ (M := fun s' x y => AbortEquiv pe Γ₀ (s'.extend Γ).2 x y C) h
          (fun s' _ => Refinement.refl (dK s')))))
  | _, _, .pin (Γ := Γ) c _ arg _ _ dK, _, _, h =>
    fill_abort c (FreeReqProofs.request_congrT arg.derivation.toHasType (ShapeDispProofs.disp_congr _
      (upd_cases₂ (M := fun s' x y => AbortEquiv pe Γ₀ (s'.extend Γ).2 x y C) h
        (fun s' _ => Refinement.refl (dK s')))))

/-- **Descent.** -/
theorem desc : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : SCtx Φ pe Δ C Γ) → c.OK pe →
    {t u : Tm Empty Φ n} → (e₁ : Derivation Φ Γ₀ Γ t C) → (e₂ : Derivation Φ Γ₀ Γ u C) →
    (D₁ : Derivation Φ Γ₀ Δ (c.fill t) C) → (D₂ : Derivation Φ Γ₀ Δ (c.fill u) C) →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Δ, Separated ρ →
      mrun (choiceModel pe ch) D₁ ρ = mrun (choiceModel pe ch) D₂ ρ) →
    ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe ch c ρ → mrun (choiceModel pe ch) e₁ ρ = mrun (choiceModel pe ch) e₂ ρ
  | _, _, .root, _, _, _, e₁, e₂, D₁, D₂, H, ch, htot, ρ, sep, _ =>
    (runs_eq e₁ D₁ ch htot ρ sep).trans ((H ch htot ρ sep).trans (runs_eq D₂ e₂ ch htot ρ sep))
  | _, _, .req (Γ := Γ) c g a ha s K dK, hc, _, _, e₁, e₂, D₁, D₂, H, ch, htot, ρ, sep, hcp => by
    let da : Derivation Φ Γ₀ Γ a _ := Classical.choice (Derivation.ofHasType ha)
    have run := desc c hc.2.1 (.let₁ (.op (f := g) da) (dispD K dK s e₁))
      (.let₁ (.op (f := g) da) (dispD K dK s e₂)) D₁ D₂ H ch htot _
      (MixedProofs.separated_pull _ (Shape.weaken_injective s Γ) sep) hcp
    exact FreeReqProofs.shape_runsT htot hc.1 da hc.2.2.1 hc.2.2.2
      (upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend Γ).2 x C) e₁.toHasType (fun s' _ => dK s'))
      (upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend Γ).2 x C) e₂.toHasType (fun s' _ => dK s'))
      (dispD K dK s e₁) (dispD K dK s e₂) s e₁ e₂ (upd_self K s _) (upd_self K s _) ρ sep run
  | _, _, .pinL (Γ := Γ) c f arg (A := A) htrg s K dK R dR, hc, _, _, e₁, e₂, D₁, D₂, H, ch, htot, ρ, sep,
      hcp => by
    obtain ⟨hcp, hpin⟩ := hcp
    let dR' : Derivation Φ Γ₀ _ R C := Classical.choice (Derivation.ofHasType dR)
    have run := desc c hc.2 (.case (opDerivation htrg arg.derivation) (dispD K dK s e₁) dR')
      (.case (opDerivation htrg arg.derivation) (dispD K dK s e₂) dR') D₁ D₂ H ch htot _
      (MixedProofs.separated_pull _ (Shape.weaken_injective s Γ) sep) hcp
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hc.1 hnot _ hpin
    rw [FreeReqProofs.mrun_query_inlF htrg arg _ dR' _ pinned,
      FreeReqProofs.mrun_query_inlF htrg arg _ dR' _ pinned] at run
    have hk₁ := upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend Γ).2 x C) e₁.toHasType (fun s' _ => dK s')
    have hk₂ := upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend Γ).2 x C) e₂.toHasType (fun s' _ => dK s')
    let o₁ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp A Γ (upd K s _))) C :=
      Classical.choice (Derivation.ofHasType (s.open_typed (dispD K dK s e₁).toHasType))
    let o₂ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp A Γ (upd K s _))) C :=
      Classical.choice (Derivation.ofHasType (s.open_typed (dispD K dK s e₂).toHasType))
    have p₁ := ShapeReplyProofs.mrun_open_pull htot s (dispD K dK s e₁) o₁ ρ sep
    have p₂ := ShapeReplyProofs.mrun_open_pull htot s (dispD K dK s e₂) o₂ ρ sep
    have r₁ := ShapeDispProofs.disp_reify (pe := pe) A hk₁ s
    have r₂ := ShapeDispProofs.disp_reify (pe := pe) A hk₂ s
    rw [upd_self] at r₁ r₂
    exact (ReplyQueryProofs.choiceRuns_of_abortEquiv e₁ o₁ (.equiv r₁.symm) ch htot ρ sep).trans
      (p₁.trans (run.trans (p₂.symm.trans
        (ReplyQueryProofs.choiceRuns_of_abortEquiv o₂ e₂ (.equiv r₂) ch htot ρ sep))))

  | _, _, .pinR (Γ := Γ) c f arg (B := B) htrg L dL s K dK, hc, _, _, e₁, e₂, D₁, D₂, H, ch, htot, ρ, sep,
      hcp => by
    obtain ⟨hcp, hpin⟩ := hcp
    let dL' : Derivation Φ Γ₀ _ L C := Classical.choice (Derivation.ofHasType dL)
    have run := desc c hc.2 (.case (opDerivation htrg arg.derivation) dL' (dispD K dK s e₁))
      (.case (opDerivation htrg arg.derivation) dL' (dispD K dK s e₂)) D₁ D₂ H ch htot _
      (MixedProofs.separated_pull _ (Shape.weaken_injective s Γ) sep) hcp
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hc.1 hnot _ hpin
    rw [FreeReqProofs.mrun_query_inrF htrg arg dL' _ _ pinned,
      FreeReqProofs.mrun_query_inrF htrg arg dL' _ _ pinned] at run
    have hk₁ := upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend Γ).2 x C) e₁.toHasType (fun s' _ => dK s')
    have hk₂ := upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend Γ).2 x C) e₂.toHasType (fun s' _ => dK s')
    let o₁ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp B Γ (upd K s _))) C :=
      Classical.choice (Derivation.ofHasType (s.open_typed (dispD K dK s e₁).toHasType))
    let o₂ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp B Γ (upd K s _))) C :=
      Classical.choice (Derivation.ofHasType (s.open_typed (dispD K dK s e₂).toHasType))
    have p₁ := ShapeReplyProofs.mrun_open_pull htot s (dispD K dK s e₁) o₁ ρ sep
    have p₂ := ShapeReplyProofs.mrun_open_pull htot s (dispD K dK s e₂) o₂ ρ sep
    have r₁ := ShapeDispProofs.disp_reify (pe := pe) B hk₁ s
    have r₂ := ShapeDispProofs.disp_reify (pe := pe) B hk₂ s
    rw [upd_self] at r₁ r₂
    exact (ReplyQueryProofs.choiceRuns_of_abortEquiv e₁ o₁ (.equiv r₁.symm) ch htot ρ sep).trans
      (p₁.trans (run.trans (p₂.symm.trans
        (ReplyQueryProofs.choiceRuns_of_abortEquiv o₂ e₂ (.equiv r₂) ch htot ρ sep))))
  | _, _, .pin (Γ := Γ) c f arg s K dK, hc, _, _, e₁, e₂, D₁, D₂, H, ch, htot, ρ, sep, hcp => by
    obtain ⟨hcp, hpin⟩ := hcp
    have run := desc c hc.2.2 (.let₁ (.op (f := f) arg.derivation) (dispD K dK s e₁))
      (.let₁ (.op (f := f) arg.derivation) (dispD K dK s e₂)) D₁ D₂ H ch htot _
      (MixedProofs.separated_pull _ (Shape.weaken_injective s Γ) sep) hcp
    have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hc.1 hc.2.1 _ hpin
    rw [mrun_let_pinned arg _ _ pinned, mrun_let_pinned arg _ _ pinned] at run
    have hk₁ := upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend Γ).2 x C) e₁.toHasType (fun s' _ => dK s')
    have hk₂ := upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend Γ).2 x C) e₂.toHasType (fun s' _ => dK s')
    let o₁ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp _ Γ (upd K s _))) C :=
      Classical.choice (Derivation.ofHasType (s.open_typed (dispD K dK s e₁).toHasType))
    let o₂ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp _ Γ (upd K s _))) C :=
      Classical.choice (Derivation.ofHasType (s.open_typed (dispD K dK s e₂).toHasType))
    have p₁ := ShapeReplyProofs.mrun_open_pull htot s (dispD K dK s e₁) o₁ ρ sep
    have p₂ := ShapeReplyProofs.mrun_open_pull htot s (dispD K dK s e₂) o₂ ρ sep
    have r₁ := ShapeDispProofs.disp_reify (pe := pe) _ hk₁ s
    have r₂ := ShapeDispProofs.disp_reify (pe := pe) _ hk₂ s
    rw [upd_self] at r₁ r₂
    exact (ReplyQueryProofs.choiceRuns_of_abortEquiv e₁ o₁ (.equiv r₁.symm) ch htot ρ sep).trans
      (p₁.trans (run.trans (p₂.symm.trans
        (ReplyQueryProofs.choiceRuns_of_abortEquiv o₂ e₂ (.equiv r₂) ch htot ρ sep))))

end SCtx

section Read

/-- The hole slot of a shape's context over a base with one more older slot. -/
@[expose] def holeRen {R : Ty α} (s : Shape R) {n : Nat} (Γ : BoundCtx (Ty α) n) (X : Ty α) :
    BoundCtx.Renaming ((s.extend Γ).2.snoc X) (s.extend (Γ.snoc X)).2 :=
  ⟨Fin.cases ((s.weaken (Γ.snoc X)).toFun 0) (s.extendRen (BoundCtx.Renaming.succ Γ X)).toFun, fun i => by
    cases i using Fin.cases with
    | zero => exact (s.weaken (Γ.snoc X)).typed 0
    | succ i => exact (s.extendRen (BoundCtx.Renaming.succ Γ X)).typed i⟩

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Substituting into the old context through a dispatch with a hole.** -/
theorem disp_hole_inst {R : Ty α} {n : Nat} (Γ : BoundCtx (Ty α) n) (X : Ty α) (s : Shape R)
    (K : (s' : Shape R) → Tm Empty Φ (s'.extend Γ).1) (Z : Tm Empty Φ ((s.extend Γ).1 + 1))
    (z : Tm Empty Φ n) :
    (Shape.disp R (Γ.snoc X) (upd (fun s' => (K s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ X)).toFun) s
      (Z.rename (holeRen s Γ X).toFun))).bsubst (Tm.upSub (Fin.cases z Tm.bv)) =
    Shape.disp R Γ (upd K s (Z.instantiate (z.rename (s.weaken Γ).toFun))) := by
  rw [ShapeDispProofs.disp_bsubst]
  congr 1
  funext s'
  by_cases hs : s = s'
  · subst hs
    rw [upd_self, upd_self, Tm.bsubst_rename]
    unfold Tm.instantiate
    refine Tm.bsubst_congr (fun i => ?_) Z
    cases i using Fin.cases with
    | zero => exact ShapeDispProofs.extSub_weaken s (Γ.snoc X) Γ (Fin.cases z Tm.bv) 0
    | succ i => exact ClosureProofs.PCtx.extSub_succ s Γ X z i
  · rw [upd_ne _ _ hs, upd_ne _ _ hs, Tm.bsubst_rename]
    exact (Tm.bsubst_congr (fun x => ClosureProofs.PCtx.extSub_succ s' Γ X z x) _).trans (Tm.bsubst_id _)

omit [HasEff Φ ε] in
theorem hole_typed {R : Ty α} {n : Nat} {Γ : BoundCtx (Ty α) n} (X : Ty α) (s : Shape R)
    {K : (s' : Shape R) → Tm Empty Φ (s'.extend Γ).1} (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C)
    {Z : Tm Empty Φ ((s.extend Γ).1 + 1)} (hZ : HasType Φ Γ₀ ((s.extend Γ).2.snoc X) Z C) :
    HasType Φ Γ₀ ((Γ.snoc X).snoc R)
      (Shape.disp R (Γ.snoc X) (upd (fun s' => (K s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ X)).toFun) s
        (Z.rename (holeRen s Γ X).toFun))) C :=
  upd_typed (fun s' => (dK s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ X))) s (hZ.rename (holeRen s Γ X))

/-- Swap the two newest slots. -/
@[expose] def swapRen {n : Nat} (Γ : BoundCtx (Ty α) n) (X Y : Ty α) :
    BoundCtx.Renaming ((Γ.snoc X).snoc Y) ((Γ.snoc Y).snoc X) :=
  ⟨Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ)), fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i => rfl⟩

/-- **The newest symbolic pin, read under its own test.** In the branch of
`case f(arg)` that dispatches the payload, a hole filled with the call is
natively the hole filled with `inl` of the shape's symbol. -/
theorem pin_local {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) (hf : IsPure pe f) (s : Shape A)
    {K : (s' : Shape A) → Tm Empty Φ (s'.extend Γ).1} (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C)
    {R : Tm Empty Φ (n + 1)} (dR : HasType Φ Γ₀ (Γ.snoc B) R C) {Z : Tm Empty Φ ((s.extend Γ).1 + 1)}
    (hZ : HasType Φ Γ₀ ((s.extend Γ).2.snoc (.coprod A B)) Z C) :
    AbortEquiv pe Γ₀ Γ
      (.case (.op f arg.term) (Shape.disp A Γ (upd K s (Z.instantiate (.op f (arg.rename (s.weaken Γ)).term)))) R)
      (.case (.op f arg.term) (Shape.disp A Γ (upd K s (Z.instantiate (.inl (s.symbol Γ).term)))) R) C := by
  let H : Ty α := .coprod A B
  have he : HasType Φ Γ₀ Γ (.op f arg.term) H := (opDerivation htrg arg.derivation).toHasType
  have pe' : Pure pe (Tm.op f arg.term : Tm Empty Φ n) := .op hf (PureAtomProofs.free_pure arg)
  let K₁ : (s' : Shape A) → Tm Empty Φ (s'.extend (Γ.snoc H)).1 :=
    fun s' => (K s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ H)).toFun
  let L₀ := Shape.disp A (Γ.snoc H) (upd K₁ s (Z.rename (holeRen s Γ H).toFun))
  have tL₀ : HasType Φ Γ₀ ((Γ.snoc H).snoc A) L₀ C := hole_typed H s dK hZ
  let L := L₀.rename (swapRen Γ H A).toFun
  have tL : HasType Φ Γ₀ ((Γ.snoc A).snoc H) L C := tL₀.rename (swapRen Γ H A)
  -- the call, substituted into the old context
  have i₁ : L.instantiate ((Tm.op f arg.term).rename Fin.succ) =
      Shape.disp A Γ (upd K s (Z.instantiate (.op f (arg.rename (s.weaken Γ)).term))) := by
    unfold Tm.instantiate
    rw [Tm.bsubst_rename, show (fun i => Fin.cases ((Tm.op f arg.term).rename Fin.succ) Tm.bv
        ((swapRen Γ H A).toFun i)) = Tm.upSub (Fin.cases (Tm.op f arg.term) Tm.bv) from
      funext fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => rfl]
    rw [disp_hole_inst, MixedProofs.Free.rename_term]
    rfl
  -- the injection of the dispatched payload, shape by shape
  have hU : HasType Φ Γ₀ (Γ.snoc A) (Shape.disp A Γ (upd K s (Z.instantiate (.inl (s.symbol Γ).term)))) C :=
    upd_typed dK s (hZ.instantiate (.inl (s.symbol Γ).derivation.toHasType))
  have i₂ : AbortEquiv pe Γ₀ (Γ.snoc A) (L.instantiate (.inl (.bv 0)))
      (Shape.disp A Γ (upd K s (Z.instantiate (.inl (s.symbol Γ).term)))) C := by
    refine ShapeDispProofs.disp_ext A (tL.instantiate (.inl .bv)) hU (fun s' => ?_)
    let fθ : Fin (n + 1) → Tm Empty Φ (s'.extend Γ).1 :=
      Fin.cases (.inl (s'.symbol Γ).term) (fun i => .bv ((s'.weaken Γ).toFun i))
    let θ := ShapeDispProofs.relocate s' Γ (Γ.snoc H) fθ Tm.bv
    have hθ : LocallyNameless.PureTypedSubst pe Γ₀ (s'.extend (Γ.snoc H)).2 (s'.extend Γ).2 θ := by
      refine ShapeDispProofs.relocate_pts s' ⟨fun i => ?_, fun i => ?_⟩ ⟨fun i => .bv, fun _ => .bv⟩
      · cases i using Fin.cases with
        | zero => exact .inl (s'.symbol Γ).derivation.toHasType
        | succ i =>
          have := ((s'.weaken Γ).typed i)
          exact this ▸ .bv
      · cases i using Fin.cases with
        | zero => exact .inl (Bool.BoolProofs.symbol_pure _)
        | succ i => exact .bv
    have hk₁ : ∀ s'', HasType Φ Γ₀ (s''.extend (Γ.snoc H)).2 (upd K₁ s (Z.rename (holeRen s Γ H).toFun) s'') C :=
      upd_cases (M := fun s'' x => HasType Φ Γ₀ (s''.extend (Γ.snoc H)).2 x C) (hZ.rename (holeRen s Γ H))
        (fun s'' _ => (dK s'').rename (s''.extendRen (BoundCtx.Renaming.succ Γ H)))
    have R₁ := ShapeDispProofs.disp_reify_sub (pe := pe) A hk₁ s' θ hθ
    have eqL : s'.open Γ (L.instantiate (.inl (.bv 0))) =
        L₀.bsubst (Fin.cases ((s'.symbol (Γ.snoc H)).term.bsubst θ)
          (fun i => θ ((s'.weaken (Γ.snoc H)).toFun i))) := by
      unfold Shape.open Tm.instantiate
      rw [Tm.bsubst_rename, Tm.bsubst_comp]
      refine Tm.bsubst_congr (fun i => ?_) L₀
      cases i using Fin.cases with
      | zero =>
        exact ((ShapeDispProofs.relocate_symbol s' Γ (Γ.snoc H) fθ Tm.bv).trans (Tm.bsubst_id _)).symm
      | succ i =>
        cases i using Fin.cases with
        | zero => exact (ShapeDispProofs.relocate_weaken s' Γ (Γ.snoc H) fθ Tm.bv 0).symm
        | succ i => exact (ShapeDispProofs.relocate_weaken s' Γ (Γ.snoc H) fθ Tm.bv i.succ).symm
    have eqK : (upd K₁ s (Z.rename (holeRen s Γ H).toFun) s').bsubst θ =
        upd K s (Z.instantiate (.inl (s.symbol Γ).term)) s' := by
      have back : ∀ x, θ ((s'.extendRen (BoundCtx.Renaming.succ Γ H)).toFun x) = .bv x :=
        ShapeDispProofs.relocate_extendRen s' (BoundCtx.Renaming.succ Γ H) fθ Tm.bv (fun _ => rfl)
      by_cases hs : s = s'
      · subst hs
        rw [upd_self, upd_self, Tm.bsubst_rename]
        unfold Tm.instantiate
        refine Tm.bsubst_congr (fun i => ?_) Z
        cases i using Fin.cases with
        | zero => exact ShapeDispProofs.relocate_weaken s Γ (Γ.snoc H) fθ Tm.bv 0
        | succ i => exact back i
      · rw [upd_ne _ _ hs, upd_ne _ _ hs, Tm.bsubst_rename]
        exact (Tm.bsubst_congr (fun x => back x) _).trans (Tm.bsubst_id _)
    rw [eqL]
    rw [eqK] at R₁
    have R₂ := ShapeDispProofs.disp_reify (pe := pe) A
      (upd_cases (M := fun s'' x => HasType Φ Γ₀ (s''.extend Γ).2 x C)
        (hZ.instantiate (.inl (s.symbol Γ).derivation.toHasType)) (fun s'' _ => dK s'')) s'
    exact .equiv (R₁.trans R₂.symm)
  have E := AdaptiveMixedProofs.collapse_hole_left pe' he tL dR
  rw [i₁] at E
  exact (Refinement.equiv E).trans (Refinement.case (Refinement.refl he) i₂ (Refinement.refl dR))

/-- The newest right symbolic pin, read under its own test. -/
theorem pin_localR {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) (hf : IsPure pe f) (s : Shape B)
    {K : (s' : Shape B) → Tm Empty Φ (s'.extend Γ).1} (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C)
    {M : Tm Empty Φ (n + 1)} (dM : HasType Φ Γ₀ (Γ.snoc A) M C) {Z : Tm Empty Φ ((s.extend Γ).1 + 1)}
    (hZ : HasType Φ Γ₀ ((s.extend Γ).2.snoc (.coprod A B)) Z C) :
    AbortEquiv pe Γ₀ Γ
      (.case (.op f arg.term) M (Shape.disp B Γ (upd K s (Z.instantiate (.op f (arg.rename (s.weaken Γ)).term)))))
      (.case (.op f arg.term) M (Shape.disp B Γ (upd K s (Z.instantiate (.inr (s.symbol Γ).term))))) C := by
  let H : Ty α := .coprod A B
  have he : HasType Φ Γ₀ Γ (.op f arg.term) H := (opDerivation htrg arg.derivation).toHasType
  have pe' : Pure pe (Tm.op f arg.term : Tm Empty Φ n) := .op hf (PureAtomProofs.free_pure arg)
  let K₁ : (s' : Shape B) → Tm Empty Φ (s'.extend (Γ.snoc H)).1 :=
    fun s' => (K s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ H)).toFun
  let L₀ := Shape.disp B (Γ.snoc H) (upd K₁ s (Z.rename (holeRen s Γ H).toFun))
  have tL₀ : HasType Φ Γ₀ ((Γ.snoc H).snoc B) L₀ C := hole_typed H s dK hZ
  let L := L₀.rename (swapRen Γ H B).toFun
  have tL : HasType Φ Γ₀ ((Γ.snoc B).snoc H) L C := tL₀.rename (swapRen Γ H B)
  -- the call, substituted into the old context
  have i₁ : L.instantiate ((Tm.op f arg.term).rename Fin.succ) =
      Shape.disp B Γ (upd K s (Z.instantiate (.op f (arg.rename (s.weaken Γ)).term))) := by
    unfold Tm.instantiate
    rw [Tm.bsubst_rename, show (fun i => Fin.cases ((Tm.op f arg.term).rename Fin.succ) Tm.bv
        ((swapRen Γ H B).toFun i)) = Tm.upSub (Fin.cases (Tm.op f arg.term) Tm.bv) from
      funext fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => rfl]
    rw [disp_hole_inst, MixedProofs.Free.rename_term]
    rfl
  -- the injection of the dispatched payload, shape by shape
  have hU : HasType Φ Γ₀ (Γ.snoc B) (Shape.disp B Γ (upd K s (Z.instantiate (.inr (s.symbol Γ).term)))) C :=
    upd_typed dK s (hZ.instantiate (.inr (s.symbol Γ).derivation.toHasType))
  have i₂ : AbortEquiv pe Γ₀ (Γ.snoc B) (L.instantiate (.inr (.bv 0)))
      (Shape.disp B Γ (upd K s (Z.instantiate (.inr (s.symbol Γ).term)))) C := by
    refine ShapeDispProofs.disp_ext B (tL.instantiate (.inr .bv)) hU (fun s' => ?_)
    let fθ : Fin (n + 1) → Tm Empty Φ (s'.extend Γ).1 :=
      Fin.cases (.inr (s'.symbol Γ).term) (fun i => .bv ((s'.weaken Γ).toFun i))
    let θ := ShapeDispProofs.relocate s' Γ (Γ.snoc H) fθ Tm.bv
    have hθ : LocallyNameless.PureTypedSubst pe Γ₀ (s'.extend (Γ.snoc H)).2 (s'.extend Γ).2 θ := by
      refine ShapeDispProofs.relocate_pts s' ⟨fun i => ?_, fun i => ?_⟩ ⟨fun i => .bv, fun _ => .bv⟩
      · cases i using Fin.cases with
        | zero => exact .inr (s'.symbol Γ).derivation.toHasType
        | succ i =>
          have := ((s'.weaken Γ).typed i)
          exact this ▸ .bv
      · cases i using Fin.cases with
        | zero => exact .inr (Bool.BoolProofs.symbol_pure _)
        | succ i => exact .bv
    have hk₁ : ∀ s'', HasType Φ Γ₀ (s''.extend (Γ.snoc H)).2 (upd K₁ s (Z.rename (holeRen s Γ H).toFun) s'') C :=
      upd_cases (M := fun s'' x => HasType Φ Γ₀ (s''.extend (Γ.snoc H)).2 x C) (hZ.rename (holeRen s Γ H))
        (fun s'' _ => (dK s'').rename (s''.extendRen (BoundCtx.Renaming.succ Γ H)))
    have R₁ := ShapeDispProofs.disp_reify_sub (pe := pe) B hk₁ s' θ hθ
    have eqL : s'.open Γ (L.instantiate (.inr (.bv 0))) =
        L₀.bsubst (Fin.cases ((s'.symbol (Γ.snoc H)).term.bsubst θ)
          (fun i => θ ((s'.weaken (Γ.snoc H)).toFun i))) := by
      unfold Shape.open Tm.instantiate
      rw [Tm.bsubst_rename, Tm.bsubst_comp]
      refine Tm.bsubst_congr (fun i => ?_) L₀
      cases i using Fin.cases with
      | zero =>
        exact ((ShapeDispProofs.relocate_symbol s' Γ (Γ.snoc H) fθ Tm.bv).trans (Tm.bsubst_id _)).symm
      | succ i =>
        cases i using Fin.cases with
        | zero => exact (ShapeDispProofs.relocate_weaken s' Γ (Γ.snoc H) fθ Tm.bv 0).symm
        | succ i => exact (ShapeDispProofs.relocate_weaken s' Γ (Γ.snoc H) fθ Tm.bv i.succ).symm
    have eqK : (upd K₁ s (Z.rename (holeRen s Γ H).toFun) s').bsubst θ =
        upd K s (Z.instantiate (.inr (s.symbol Γ).term)) s' := by
      have back : ∀ x, θ ((s'.extendRen (BoundCtx.Renaming.succ Γ H)).toFun x) = .bv x :=
        ShapeDispProofs.relocate_extendRen s' (BoundCtx.Renaming.succ Γ H) fθ Tm.bv (fun _ => rfl)
      by_cases hs : s = s'
      · subst hs
        rw [upd_self, upd_self, Tm.bsubst_rename]
        unfold Tm.instantiate
        refine Tm.bsubst_congr (fun i => ?_) Z
        cases i using Fin.cases with
        | zero => exact ShapeDispProofs.relocate_weaken s Γ (Γ.snoc H) fθ Tm.bv 0
        | succ i => exact back i
      · rw [upd_ne _ _ hs, upd_ne _ _ hs, Tm.bsubst_rename]
        exact (Tm.bsubst_congr (fun x => back x) _).trans (Tm.bsubst_id _)
    rw [eqL]
    rw [eqK] at R₁
    have R₂ := ShapeDispProofs.disp_reify (pe := pe) B
      (upd_cases (M := fun s'' x => HasType Φ Γ₀ (s''.extend Γ).2 x C)
        (hZ.instantiate (.inr (s.symbol Γ).derivation.toHasType)) (fun s'' _ => dK s'')) s'
    exact .equiv (R₁.trans R₂.symm)
  have E := AdaptiveMixedProofs.collapse_hole_right pe' he dM tL
  rw [i₁] at E
  exact (Refinement.equiv E).trans (Refinement.case (Refinement.refl he) (Refinement.refl dM) i₂)

/-- **Pure common subexpressions under a let.** Inside `let y = e in …`, a
pure `e` may be read as `y`. -/
theorem let_cse {n : Nat} {Γ : BoundCtx (Ty α) n} {e : Tm Empty Φ n} {T D : Ty α} (hp : Pure pe e)
    (he : HasType Φ Γ₀ Γ e T) {L : Tm Empty Φ (n + 2)} (tL : HasType Φ Γ₀ ((Γ.snoc T).snoc T) L D) :
    Equiv pe Γ₀ Γ (.let₁ e (L.instantiate (e.rename Fin.succ))) (.let₁ e (L.instantiate (.bv 0))) D := by
  have eq : (L.instantiate (e.rename Fin.succ)).instantiate e = (L.instantiate (.bv 0)).instantiate e := by
    unfold Tm.instantiate
    rw [Tm.bsubst_comp, Tm.bsubst_comp]
    refine Tm.bsubst_congr (fun i => ?_) L
    cases i using Fin.cases with
    | zero => exact ShapeDispProofs.lift_inst e e
    | succ i => rfl
  have h₁ : Equiv pe Γ₀ Γ (.let₁ e (L.instantiate (e.rename Fin.succ)))
      ((L.instantiate (e.rename Fin.succ)).instantiate e) D :=
    Equiv.letBeta hp he (tL.instantiate (he.rename (BoundCtx.Renaming.succ Γ T)))
  have h₂ := Equiv.letBeta hp he (tL.instantiate (.bv : HasType Φ Γ₀ (Γ.snoc T) (.bv 0) T))
  rw [eq] at h₁
  exact h₁.trans h₂.symm

/-- **The newest whole-shape pin, read under its own dispatch.** In the
branch of `let y = f(arg)` that dispatches `y` at shape `s`, a hole filled
with the call is natively the hole filled with the shape's symbol. -/
theorem pin_localS {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f))
    (hf : IsPure pe f) (s : Shape (instrTrg (τ := Ty α) f))
    {K : (s' : Shape (instrTrg (τ := Ty α) f)) → Tm Empty Φ (s'.extend Γ).1}
    (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C) {Z : Tm Empty Φ ((s.extend Γ).1 + 1)}
    (hZ : HasType Φ Γ₀ ((s.extend Γ).2.snoc (instrTrg (τ := Ty α) f)) Z C) :
    AbortEquiv pe Γ₀ Γ
      (.let₁ (.op f arg.term) (Shape.disp _ Γ (upd K s (Z.instantiate (.op f (arg.rename (s.weaken Γ)).term)))))
      (.let₁ (.op f arg.term) (Shape.disp _ Γ (upd K s (Z.instantiate (s.symbol Γ).term)))) C := by
  let H : Ty α := instrTrg (τ := Ty α) f
  have he : HasType Φ Γ₀ Γ (.op f arg.term) H := .op arg.derivation.toHasType
  have pe' : Pure pe (Tm.op f arg.term : Tm Empty Φ n) := .op hf (PureAtomProofs.free_pure arg)
  let K₁ : (s' : Shape H) → Tm Empty Φ (s'.extend (Γ.snoc H)).1 :=
    fun s' => (K s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ H)).toFun
  let L₀ := Shape.disp H (Γ.snoc H) (upd K₁ s (Z.rename (holeRen s Γ H).toFun))
  have tL₀ : HasType Φ Γ₀ ((Γ.snoc H).snoc H) L₀ C := hole_typed H s dK hZ
  let L := L₀.rename (swapRen Γ H H).toFun
  have tL : HasType Φ Γ₀ ((Γ.snoc H).snoc H) L C := tL₀.rename (swapRen Γ H H)
  have i₁ : L.instantiate ((Tm.op f arg.term).rename Fin.succ) =
      Shape.disp H Γ (upd K s (Z.instantiate (.op f (arg.rename (s.weaken Γ)).term))) := by
    unfold Tm.instantiate
    rw [Tm.bsubst_rename, show (fun i => Fin.cases ((Tm.op f arg.term).rename Fin.succ) Tm.bv
        ((swapRen Γ H H).toFun i)) = Tm.upSub (Fin.cases (Tm.op f arg.term) Tm.bv) from
      funext fun i => by
        cases i using Fin.cases with
        | zero => rfl
        | succ i =>
          cases i using Fin.cases with
          | zero => rfl
          | succ i => rfl]
    rw [disp_hole_inst, MixedProofs.Free.rename_term]
    rfl
  have hU : HasType Φ Γ₀ (Γ.snoc H) (Shape.disp H Γ (upd K s (Z.instantiate (s.symbol Γ).term))) C :=
    upd_typed dK s (hZ.instantiate (s.symbol Γ).derivation.toHasType)
  have i₂ : AbortEquiv pe Γ₀ (Γ.snoc H) (L.instantiate (.bv 0))
      (Shape.disp H Γ (upd K s (Z.instantiate (s.symbol Γ).term))) C := by
    refine ShapeDispProofs.disp_ext H (tL.instantiate .bv) hU (fun s' => ?_)
    let fθ : Fin (n + 1) → Tm Empty Φ (s'.extend Γ).1 :=
      Fin.cases (s'.symbol Γ).term (fun i => .bv ((s'.weaken Γ).toFun i))
    let θ := ShapeDispProofs.relocate s' Γ (Γ.snoc H) fθ Tm.bv
    have hθ : LocallyNameless.PureTypedSubst pe Γ₀ (s'.extend (Γ.snoc H)).2 (s'.extend Γ).2 θ := by
      refine ShapeDispProofs.relocate_pts s' ⟨fun i => ?_, fun i => ?_⟩ ⟨fun i => .bv, fun _ => .bv⟩
      · cases i using Fin.cases with
        | zero => exact (s'.symbol Γ).derivation.toHasType
        | succ i =>
          have := ((s'.weaken Γ).typed i)
          exact this ▸ .bv
      · cases i using Fin.cases with
        | zero => exact Bool.BoolProofs.symbol_pure _
        | succ i => exact .bv
    have hk₁ : ∀ s'', HasType Φ Γ₀ (s''.extend (Γ.snoc H)).2 (upd K₁ s (Z.rename (holeRen s Γ H).toFun) s'') C :=
      upd_cases (M := fun s'' x => HasType Φ Γ₀ (s''.extend (Γ.snoc H)).2 x C) (hZ.rename (holeRen s Γ H))
        (fun s'' _ => (dK s'').rename (s''.extendRen (BoundCtx.Renaming.succ Γ H)))
    have R₁ := ShapeDispProofs.disp_reify_sub (pe := pe) H hk₁ s' θ hθ
    have eqL : s'.open Γ (L.instantiate (.bv 0)) =
        L₀.bsubst (Fin.cases ((s'.symbol (Γ.snoc H)).term.bsubst θ)
          (fun i => θ ((s'.weaken (Γ.snoc H)).toFun i))) := by
      unfold Shape.open Tm.instantiate
      rw [Tm.bsubst_rename, Tm.bsubst_comp]
      refine Tm.bsubst_congr (fun i => ?_) L₀
      cases i using Fin.cases with
      | zero =>
        exact ((ShapeDispProofs.relocate_symbol s' Γ (Γ.snoc H) fθ Tm.bv).trans (Tm.bsubst_id _)).symm
      | succ i =>
        cases i using Fin.cases with
        | zero => exact (ShapeDispProofs.relocate_weaken s' Γ (Γ.snoc H) fθ Tm.bv 0).symm
        | succ i => exact (ShapeDispProofs.relocate_weaken s' Γ (Γ.snoc H) fθ Tm.bv i.succ).symm
    have eqK : (upd K₁ s (Z.rename (holeRen s Γ H).toFun) s').bsubst θ =
        upd K s (Z.instantiate (s.symbol Γ).term) s' := by
      have back : ∀ x, θ ((s'.extendRen (BoundCtx.Renaming.succ Γ H)).toFun x) = .bv x :=
        ShapeDispProofs.relocate_extendRen s' (BoundCtx.Renaming.succ Γ H) fθ Tm.bv (fun _ => rfl)
      by_cases hs : s = s'
      · subst hs
        rw [upd_self, upd_self, Tm.bsubst_rename]
        unfold Tm.instantiate
        refine Tm.bsubst_congr (fun i => ?_) Z
        cases i using Fin.cases with
        | zero => exact ShapeDispProofs.relocate_weaken s Γ (Γ.snoc H) fθ Tm.bv 0
        | succ i => exact back i
      · rw [upd_ne _ _ hs, upd_ne _ _ hs, Tm.bsubst_rename]
        exact (Tm.bsubst_congr (fun x => back x) _).trans (Tm.bsubst_id _)
    rw [eqL]
    rw [eqK] at R₁
    have R₂ := ShapeDispProofs.disp_reify (pe := pe) H
      (upd_cases (M := fun s'' x => HasType Φ Γ₀ (s''.extend Γ).2 x C)
        (hZ.instantiate (s.symbol Γ).derivation.toHasType) (fun s'' _ => dK s'')) s'
    exact .equiv (R₁.trans R₂.symm)
  have E := let_cse pe' he tL
  rw [i₁] at E
  exact (Refinement.equiv E).trans (Refinement.let₁ (Refinement.refl he) i₂)

/-- **Reading a symbolic pin under the closure.** Every known call can be
replaced by its known symbol in the hole, natively up to repair. -/
theorem known_subst : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : SCtx Φ pe Δ C Γ) → c.OK pe →
    {k : FQuery Φ pe Γ} → {v : Tm Empty Φ n} → (k, v) ∈ c.kn → {Z : Tm Empty Φ (n + 1)} →
    HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) k.op)) Z C →
      AbortEquiv pe Γ₀ Δ (c.fill (Z.instantiate (fkey k))) (c.fill (Z.instantiate v)) C
  | _, _, .root, _, _, _, h, _, _ => by cases h
  | _, _, .req (Γ := Γ) c g a ha s K dK, hc, k, v, h, Z, hZ => by
    simp only [SCtx.kn, liftF, List.mem_map] at h
    obtain ⟨⟨k₀, v₀⟩, h₀, he⟩ := h
    cases he
    let Kt := instrTrg (τ := Ty α) k₀.op
    let Z' : Tm Empty Φ (_ + 1) := .let₁ (.op g (a.rename (BoundCtx.Renaming.succ Γ Kt).toFun))
      (Shape.disp _ (Γ.snoc Kt)
        (upd (fun s' => (K s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ Kt)).toFun) s
          (Z.rename (holeRen s Γ Kt).toFun)))
    have hZ' : HasType Φ Γ₀ (Γ.snoc Kt) Z' C :=
      .let₁ (.op (ha.rename (BoundCtx.Renaming.succ Γ Kt))) (hole_typed Kt s dK hZ)
    have inst : ∀ z : Tm Empty Φ _, Z'.instantiate z =
        .let₁ (.op g a) (Shape.disp _ Γ (upd K s (Z.instantiate (z.rename (s.weaken Γ).toFun)))) := by
      intro z
      unfold Tm.instantiate
      change Tm.let₁ (Tm.op g ((a.rename (BoundCtx.Renaming.succ Γ Kt).toFun).bsubst
        (Fin.cases z Tm.bv))) ((Shape.disp _ (Γ.snoc Kt) _).bsubst (Tm.upSub (Fin.cases z Tm.bv))) = _
      rw [disp_hole_inst, Tm.bsubst_rename]
      congr 2
      exact Tm.bsubst_id _
    have E := known_subst c hc.2.1 h₀ hZ'
    rw [inst, inst] at E
    have hk : (fkey k₀ : Tm Empty Φ _).rename (s.weaken Γ).toFun = fkey (k₀.rename (s.weaken Γ)) :=
      fkey_rename _ _
    rw [hk] at E
    exact E
  | _, _, .pinL (Γ := Γ) c f arg (A := A) (B := B) htrg s K dK R dR, hc, k, v, h, Z, hZ => by
    rcases List.mem_append.mp h with h | h
    · simp only [liftF, List.mem_map] at h
      obtain ⟨⟨k₀, v₀⟩, h₀, he⟩ := h
      cases he
      let Kt := instrTrg (τ := Ty α) k₀.op
      let Z' : Tm Empty Φ (_ + 1) := .case (.op f (arg.rename (BoundCtx.Renaming.succ Γ Kt)).term)
        (Shape.disp A (Γ.snoc Kt)
          (upd (fun s' => (K s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ Kt)).toFun) s
            (Z.rename (holeRen s Γ Kt).toFun)))
        (R.rename ((BoundCtx.Renaming.succ Γ Kt).up B).toFun)
      have hZ' : HasType Φ Γ₀ (Γ.snoc Kt) Z' C :=
        .case (opDerivation htrg (arg.rename (BoundCtx.Renaming.succ Γ Kt)).derivation).toHasType
          (hole_typed Kt s dK hZ) (dR.rename ((BoundCtx.Renaming.succ Γ Kt).up B))
      have inst : ∀ z : Tm Empty Φ _, Z'.instantiate z =
          .case (.op f arg.term) (Shape.disp A Γ (upd K s (Z.instantiate (z.rename (s.weaken Γ).toFun)))) R := by
        intro z
        unfold Tm.instantiate
        change Tm.case (Tm.op f (((arg.rename (BoundCtx.Renaming.succ Γ Kt)).term : Tm Empty Φ _).bsubst
          (Fin.cases z Tm.bv))) ((Shape.disp A (Γ.snoc Kt) _).bsubst (Tm.upSub (Fin.cases z Tm.bv)))
          ((R.rename ((BoundCtx.Renaming.succ Γ Kt).up B).toFun).bsubst (Tm.upSub (Fin.cases z Tm.bv))) = _
        rw [disp_hole_inst, MixedProofs.Free.rename_term, Tm.bsubst_rename, Tm.bsubst_rename]
        congr 2
        · exact Tm.bsubst_id _
        · exact (Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) R).trans (Tm.bsubst_id R)
      have E := known_subst c hc.2 h₀ hZ'
      rw [inst, inst] at E
      have hk : (fkey k₀ : Tm Empty Φ _).rename (s.weaken Γ).toFun = fkey (k₀.rename (s.weaken Γ)) :=
      fkey_rename _ _
      rw [hk] at E
      exact E
    · rw [List.mem_singleton] at h
      cases h
      have hZ₂ : HasType Φ Γ₀ ((s.extend Γ).2.snoc (.coprod A B)) Z C := by
        have := hZ
        change HasType Φ Γ₀ ((s.extend Γ).2.snoc (instrTrg (τ := Ty α) f)) Z C at this
        rw [htrg] at this
        exact this
      exact SCtx.fill_abort c (pin_local f arg htrg hc.1 s dK dR hZ₂)

  | _, _, .pinR (Γ := Γ) c f arg (A := A) (B := B) htrg L dL s K dK, hc, k, v, h, Z, hZ => by
    rcases List.mem_append.mp h with h | h
    · simp only [liftF, List.mem_map] at h
      obtain ⟨⟨k₀, v₀⟩, h₀, he⟩ := h
      cases he
      let Kt := instrTrg (τ := Ty α) k₀.op
      let Z' : Tm Empty Φ (_ + 1) := .case (.op f (arg.rename (BoundCtx.Renaming.succ Γ Kt)).term)
        (L.rename ((BoundCtx.Renaming.succ Γ Kt).up A).toFun)
        (Shape.disp B (Γ.snoc Kt)
          (upd (fun s' => (K s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ Kt)).toFun) s
            (Z.rename (holeRen s Γ Kt).toFun)))
      have hZ' : HasType Φ Γ₀ (Γ.snoc Kt) Z' C :=
        .case (opDerivation htrg (arg.rename (BoundCtx.Renaming.succ Γ Kt)).derivation).toHasType
          (dL.rename ((BoundCtx.Renaming.succ Γ Kt).up A)) (hole_typed Kt s dK hZ)
      have inst : ∀ z : Tm Empty Φ _, Z'.instantiate z =
          .case (.op f arg.term) L (Shape.disp B Γ (upd K s (Z.instantiate (z.rename (s.weaken Γ).toFun)))) := by
        intro z
        unfold Tm.instantiate
        change Tm.case (Tm.op f (((arg.rename (BoundCtx.Renaming.succ Γ Kt)).term : Tm Empty Φ _).bsubst
          (Fin.cases z Tm.bv)))
          ((L.rename ((BoundCtx.Renaming.succ Γ Kt).up A).toFun).bsubst (Tm.upSub (Fin.cases z Tm.bv)))
          ((Shape.disp B (Γ.snoc Kt) _).bsubst (Tm.upSub (Fin.cases z Tm.bv))) = _
        rw [disp_hole_inst, MixedProofs.Free.rename_term, Tm.bsubst_rename, Tm.bsubst_rename]
        congr 2
        · exact Tm.bsubst_id _
        · exact (Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) L).trans (Tm.bsubst_id L)
      have E := known_subst c hc.2 h₀ hZ'
      rw [inst, inst] at E
      have hk : (fkey k₀ : Tm Empty Φ _).rename (s.weaken Γ).toFun = fkey (k₀.rename (s.weaken Γ)) :=
      fkey_rename _ _
      rw [hk] at E
      exact E
    · rw [List.mem_singleton] at h
      cases h
      have hZ₂ : HasType Φ Γ₀ ((s.extend Γ).2.snoc (.coprod A B)) Z C := by
        have := hZ
        change HasType Φ Γ₀ ((s.extend Γ).2.snoc (instrTrg (τ := Ty α) f)) Z C at this
        rw [htrg] at this
        exact this
      exact SCtx.fill_abort c (pin_localR f arg htrg hc.1 s dK dL hZ₂)
  | _, _, .pin (Γ := Γ) c f arg s K dK, hc, k, v, h, Z, hZ => by
    rcases List.mem_append.mp h with h | h
    · simp only [liftF, List.mem_map] at h
      obtain ⟨⟨k₀, v₀⟩, h₀, he⟩ := h
      cases he
      let Kt := instrTrg (τ := Ty α) k₀.op
      let Z' : Tm Empty Φ (_ + 1) := .let₁ (.op f (arg.rename (BoundCtx.Renaming.succ Γ Kt)).term)
        (Shape.disp _ (Γ.snoc Kt)
          (upd (fun s' => (K s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ Kt)).toFun) s
            (Z.rename (holeRen s Γ Kt).toFun)))
      have hZ' : HasType Φ Γ₀ (Γ.snoc Kt) Z' C :=
        .let₁ (.op (arg.rename (BoundCtx.Renaming.succ Γ Kt)).derivation.toHasType) (hole_typed Kt s dK hZ)
      have inst : ∀ z : Tm Empty Φ _, Z'.instantiate z =
          .let₁ (.op f arg.term) (Shape.disp _ Γ (upd K s (Z.instantiate (z.rename (s.weaken Γ).toFun)))) := by
        intro z
        unfold Tm.instantiate
        change Tm.let₁ (Tm.op f (((arg.rename (BoundCtx.Renaming.succ Γ Kt)).term : Tm Empty Φ _).bsubst
          (Fin.cases z Tm.bv))) ((Shape.disp _ (Γ.snoc Kt) _).bsubst (Tm.upSub (Fin.cases z Tm.bv))) = _
        rw [disp_hole_inst, MixedProofs.Free.rename_term, Tm.bsubst_rename]
        congr 2
        exact Tm.bsubst_id _
      have E := known_subst c hc.2.2 h₀ hZ'
      rw [inst, inst] at E
      have hk : (fkey k₀ : Tm Empty Φ _).rename (s.weaken Γ).toFun = fkey (k₀.rename (s.weaken Γ)) :=
        fkey_rename _ _
      rw [hk] at E
      exact E
    · rw [List.mem_singleton] at h
      cases h
      exact SCtx.fill_abort c (pin_localS f arg hc.1 s dK hZ)

end Read

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeProofs
