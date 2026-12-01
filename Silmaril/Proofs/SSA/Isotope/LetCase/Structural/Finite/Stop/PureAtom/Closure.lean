module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Subst
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Defs

/-! # Reflection under a typed path closure

A path closure `c : PCtx Φ Δ C Γ` is the enclosing program from the root
context `Δ` down to a hole at `Γ`:
- case steps, each keeping its other branch, typed;
- request steps, each keeping the reply binder;
- pair request steps, each keeping the two component binders;
- sum request steps into one branch, each keeping the reply payload binder
  and the other branch, typed. No key is pinned: the reply is an effectful
  observation, so `c.kn` is only weakened.
Its path `c.path` records the pinned keys, and `c.kn` their known values
(`inl`/`inr` of the payload slot), synchronized with the path.

- `fill_equiv`, `fill_abort`: filling is a congruence.
- `read`: under a closure with distinct pins, a subtree is natively its
  reading through the closure's known keys. So whole-program pruning of a
  subtree at the pins of its path is native.
- `desc`: whole-program run equality descends to the hole, under every
  admissible choice compatible with the path.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ClosureProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open SumTreeProofs (tail compat Distinct build separated_tail)
open TreeRepeatProofs (liftK lookupK lookupK_mem liftK_keys known_left_typed known_right_typed
  liftK_typed TypedK keyTerm)
open TreePruneProofs (shape_left shape_right ShapeK scrut)
open ControlNormalProofs (rnd rndF termP termQ termP_nil termP_termQ termQ_rnd shape_lift)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}

/-- A typed path closure from the root `Δ` to a hole at `Γ`. -/
inductive PCtx (Φ : Type) [HasTy Φ (Ty α)] (Δ : BoundCtx (Ty α) d) (C : Ty α) :
    {n : Nat} → BoundCtx (Ty α) n → Type where
  | root : PCtx Φ Δ C Δ
  | left {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (f : Φ)
      (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) f = .coprod A B) (R : Tm Empty Φ (n + 1))
      (dR : Derivation Φ Γ₀ (Γ.snoc B) R C) : PCtx Φ Δ C (Γ.snoc A)
  | right {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (f : Φ)
      (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) f = .coprod A B) (L : Tm Empty Φ (n + 1))
      (dL : Derivation Φ Γ₀ (Γ.snoc A) L C) : PCtx Φ Δ C (Γ.snoc B)
  | req {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (g : Φ)
      (a : Symbol Γ (instrSrc (τ := Ty α) g)) : PCtx Φ Δ C (Γ.snoc (instrTrg (τ := Ty α) g))
  | pair {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (g : Φ)
      (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) g = .product A B) : PCtx Φ Δ C ((Γ.snoc A).snoc B)
  | sumL {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (g : Φ)
      (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) g = .coprod A B) (R : Tm Empty Φ (n + 1))
      (dR : Derivation Φ Γ₀ (Γ.snoc B) R C) : PCtx Φ Δ C (Γ.snoc A)
  | sumR {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (g : Φ)
      (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
      (htrg : instrTrg (τ := Ty α) g = .coprod A B) (L : Tm Empty Φ (n + 1))
      (dL : Derivation Φ Γ₀ (Γ.snoc A) L C) : PCtx Φ Δ C (Γ.snoc B)

namespace PCtx

/-- The whole program with `t` in the hole. -/
@[expose] def fill : {n : Nat} → {Γ : BoundCtx (Ty α) n} → PCtx Φ Δ C Γ → Tm Empty Φ n → Tm Empty Φ d
  | _, _, .root, t => t
  | _, _, .left c f arg _ R _, t => c.fill (.case (.op f arg.term) t R)
  | _, _, .right c f arg _ L _, t => c.fill (.case (.op f arg.term) L t)
  | _, _, .req c g a, t => c.fill (.let₁ (.op g a.term) t)
  | _, _, .pair c g a _, t => c.fill (.let₂ (.op g a.term) t)
  | _, _, .sumL c g a _ R _, t => c.fill (.case (.op g a.term) t R)
  | _, _, .sumR c g a _ L _, t => c.fill (.case (.op g a.term) L t)

@[expose] def fillD : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) → {t : Tm Empty Φ n} →
    Derivation Φ Γ₀ Γ t C → Derivation Φ Γ₀ Δ (c.fill t) C
  | _, _, .root, _, e => e
  | _, _, .left c _ arg htrg _ dR, _, e => c.fillD (.case (opDerivation htrg arg.derivation) e dR)
  | _, _, .right c _ arg htrg _ dL, _, e => c.fillD (.case (opDerivation htrg arg.derivation) dL e)
  | _, _, .req c g a, _, e => c.fillD (.let₁ (.op (f := g) a.derivation) e)
  | _, _, .pair c _ a htrg, _, e => c.fillD (.let₂ (opDerivation htrg a.derivation) e)
  | _, _, .sumL c _ a htrg _ dR, _, e => c.fillD (.case (opDerivation htrg a.derivation) e dR)
  | _, _, .sumR c _ a htrg _ dL, _, e => c.fillD (.case (opDerivation htrg a.derivation) dL e)

/-- The pinned keys of the closure. -/
@[expose] def path : {n : Nat} → {Γ : BoundCtx (Ty α) n} → PCtx Φ Δ C Γ → TreePath Φ Γ
  | _, _, .root => .root
  | _, _, .left c f arg htrg _ _ => c.path.left f arg htrg
  | _, _, .right c f arg htrg _ _ => c.path.right f arg htrg
  | _, _, .req c g _ => c.path.req (instrTrg (τ := Ty α) g)
  | _, _, .pair c _ _ (A := A) (B := B) _ => (c.path.req A).req B
  | _, _, .sumL c _ _ (A := A) _ _ _ => c.path.req A
  | _, _, .sumR c _ _ (B := B) _ _ _ => c.path.req B

/-- The known values of the pinned keys. -/
@[expose] def kn : {n : Nat} → {Γ : BoundCtx (Ty α) n} → PCtx Φ Δ C Γ → List (Query Φ Γ × Tm Empty Φ n)
  | _, _, .root => []
  | _, _, .left c f arg (A := A) _ _ _ =>
      liftK A c.kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))]
  | _, _, .right c f arg (B := B) _ _ _ =>
      liftK B c.kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))]
  | _, _, .req c g _ => liftK (instrTrg (τ := Ty α) g) c.kn
  | _, _, .pair c _ _ (A := A) (B := B) _ => liftK B (liftK A c.kn)
  | _, _, .sumL c _ _ (A := A) _ _ _ => liftK A c.kn
  | _, _, .sumR c _ _ (B := B) _ _ _ => liftK B c.kn

/-- Case keys are declared pure and requests are effectful. -/
@[expose] def OK (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → PCtx Φ Δ C Γ → Prop
  | _, _, .root => True
  | _, _, .left c f _ _ _ _ => IsPure pe f ∧ c.OK pe
  | _, _, .right c f _ _ _ _ => IsPure pe f ∧ c.OK pe
  | _, _, .req c g _ => ¬ IsPure pe g ∧ c.OK pe
  | _, _, .pair c g _ _ => ¬ IsPure pe g ∧ c.OK pe
  | _, _, .sumL c g _ _ _ _ => ¬ IsPure pe g ∧ c.OK pe
  | _, _, .sumR c g _ _ _ _ => ¬ IsPure pe g ∧ c.OK pe

omit [HasEff Φ ε] in
theorem kn_keys : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) →
    c.kn.map Prod.fst = c.path.keys
  | _, _, .root => rfl
  | _, _, .left c _ _ _ _ _ => by
    change (liftK _ c.kn ++ [_]).map Prod.fst = c.path.keys.map _ ++ [_]
    rw [List.map_append, liftK_keys, kn_keys c]
    rfl
  | _, _, .right c _ _ _ _ _ => by
    change (liftK _ c.kn ++ [_]).map Prod.fst = c.path.keys.map _ ++ [_]
    rw [List.map_append, liftK_keys, kn_keys c]
    rfl
  | _, _, .req c _ _ => by
    change (liftK _ c.kn).map Prod.fst = c.path.keys.map _
    rw [liftK_keys, kn_keys c]
  | _, _, .pair c _ _ _ => by
    change (liftK _ (liftK _ c.kn)).map Prod.fst = (c.path.keys.map _).map _
    rw [liftK_keys, liftK_keys, kn_keys c]
  | _, _, .sumL c _ _ _ _ _ => by
    change (liftK _ c.kn).map Prod.fst = c.path.keys.map _
    rw [liftK_keys, kn_keys c]
  | _, _, .sumR c _ _ _ _ _ => by
    change (liftK _ c.kn).map Prod.fst = c.path.keys.map _
    rw [liftK_keys, kn_keys c]

omit [HasEff Φ ε] in
theorem kn_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) → TypedK c.kn
  | _, _, .root => fun _ h => by cases h
  | _, _, .left c _ arg htrg _ _ => known_left_typed htrg arg (kn_typed c)
  | _, _, .right c _ arg htrg _ _ => known_right_typed htrg arg (kn_typed c)
  | _, _, .req c _ _ => liftK_typed _ (kn_typed c)
  | _, _, .pair c _ _ _ => liftK_typed _ (liftK_typed _ (kn_typed c))
  | _, _, .sumL c _ _ _ _ _ => liftK_typed _ (kn_typed c)
  | _, _, .sumR c _ _ _ _ _ => liftK_typed _ (kn_typed c)

omit [HasEff Φ ε] in
theorem kn_shape : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) → ShapeK c.kn
  | _, _, .root => fun _ h => by cases h
  | _, _, .left c _ arg htrg _ _ => shape_left htrg arg (kn_shape c)
  | _, _, .right c _ arg htrg _ _ => shape_right htrg arg (kn_shape c)
  | _, _, .req c _ _ => shape_lift _ (kn_shape c)
  | _, _, .pair c _ _ _ => shape_lift _ (shape_lift _ (kn_shape c))
  | _, _, .sumL c _ _ _ _ _ => shape_lift _ (kn_shape c)
  | _, _, .sumR c _ _ _ _ _ => shape_lift _ (kn_shape c)

/-- Filling is a native congruence. -/
theorem fill_equiv : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) →
    {t u : Tm Empty Φ n} → Equiv pe Γ₀ Γ t u C → Equiv pe Γ₀ Δ (c.fill t) (c.fill u) C
  | _, _, .root, _, _, h => h
  | _, _, .left c _ arg htrg _ dR, _, _, h =>
    fill_equiv c (Equiv.case (.refl (opDerivation htrg arg.derivation).toHasType) h (.refl dR.toHasType))
  | _, _, .right c _ arg htrg _ dL, _, _, h =>
    fill_equiv c (Equiv.case (.refl (opDerivation htrg arg.derivation).toHasType) (.refl dL.toHasType) h)
  | _, _, .req c g a, _, _, h =>
    fill_equiv c (Equiv.let₁ (.refl (ControlLeavesProofs.reqTyped g a)) h)
  | _, _, .pair c g a htrg, _, _, h =>
    fill_equiv c (Equiv.let₂ (.refl (ControlLeavesProofs.pairTyped g a htrg)) h)
  | _, _, .sumL c _ a htrg _ dR, _, _, h =>
    fill_equiv c (Equiv.case (.refl (opDerivation htrg a.derivation).toHasType) h (.refl dR.toHasType))
  | _, _, .sumR c _ a htrg _ dL, _, _, h =>
    fill_equiv c (Equiv.case (.refl (opDerivation htrg a.derivation).toHasType) (.refl dL.toHasType) h)

theorem fill_abort : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) →
    {t u : Tm Empty Φ n} → AbortEquiv pe Γ₀ Γ t u C → AbortEquiv pe Γ₀ Δ (c.fill t) (c.fill u) C
  | _, _, .root, _, _, h => h
  | _, _, .left c _ arg htrg _ dR, _, _, h =>
    fill_abort c (Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType) h
      (Refinement.refl dR.toHasType))
  | _, _, .right c _ arg htrg _ dL, _, _, h =>
    fill_abort c (Refinement.case (Refinement.refl (opDerivation htrg arg.derivation).toHasType)
      (Refinement.refl dL.toHasType) h)
  | _, _, .req c _ a, _, _, h => fill_abort c (ReplyQueryProofs.request_congr a h)
  | _, _, .pair c _ a htrg, _, _, h => fill_abort c (ControlTreeProofs.pair_congr a htrg h)
  | _, _, .sumL c _ a htrg _ dR, _, _, h =>
    fill_abort c (ControlTreeProofs.sum_congr a htrg h (Refinement.refl dR.toHasType))
  | _, _, .sumR c _ a htrg _ dL, _, _, h =>
    fill_abort c (ControlTreeProofs.sum_congr a htrg (Refinement.refl dL.toHasType) h)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) : ρ = BoundEnv.snoc (tail ρ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

/-- **Descent.** Equal runs of the closed programs, at every separated root
environment and admissible choice, give equal runs of the holes at every
separated environment compatible with the path. -/
theorem desc : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) → c.OK pe →
    {t u : Tm Empty Φ n} → (e₁ : Derivation Φ Γ₀ Γ t C) → (e₂ : Derivation Φ Γ₀ Γ u C) →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Δ, Separated ρ →
      mrun (choiceModel pe ch) (c.fillD e₁) ρ = mrun (choiceModel pe ch) (c.fillD e₂) ρ) →
    ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe c.path ch ρ → mrun (choiceModel pe ch) e₁ ρ = mrun (choiceModel pe ch) e₂ ρ
  | _, _, .root, _, _, _, _, _, H, ch, htot, ρ, sep, _ => H ch htot ρ sep
  | _, _, .left c f arg htrg R dR, hc, _, _, e₁, e₂, H, ch, htot, ρ, sep, hcp => by
    obtain ⟨hcp, hpin⟩ := hcp
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have run := desc c hc.2 (.case (opDerivation htrg arg.derivation) e₁ dR)
      (.case (opDerivation htrg arg.derivation) e₂ dR) H ch htot (tail ρ) (separated_tail sep) hcp
    have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hc.1 hnot
      ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
    rw [env_snoc_eta ρ]
    exact (SumPayloadProofs.mrun_query_inl htrg arg e₁ dR (tail ρ) pinned).symm.trans
      (run.trans (SumPayloadProofs.mrun_query_inl htrg arg e₂ dR (tail ρ) pinned))
  | _, _, .right c f arg htrg L dL, hc, _, _, e₁, e₂, H, ch, htot, ρ, sep, hcp => by
    obtain ⟨hcp, hpin⟩ := hcp
    have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
    have run := desc c hc.2 (.case (opDerivation htrg arg.derivation) dL e₁)
      (.case (opDerivation htrg arg.derivation) dL e₂) H ch htot (tail ρ) (separated_tail sep) hcp
    have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hc.1 hnot
      ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
    rw [env_snoc_eta ρ]
    exact (SumPayloadProofs.mrun_query_inr htrg arg dL e₁ (tail ρ) pinned).symm.trans
      (run.trans (SumPayloadProofs.mrun_query_inr htrg arg dL e₂ (tail ρ) pinned))
  | _, _, .req c g a, hc, _, _, e₁, e₂, H, ch, htot, ρ, sep, hcp => by
    have run := desc c hc.2 (.let₁ (.op (f := g) a.derivation) e₁) (.let₁ (.op (f := g) a.derivation) e₂)
      H ch htot (tail ρ) (separated_tail sep) hcp
    rw [ReplyQueryProofs.mrun_request hc.1, ReplyQueryProofs.mrun_request hc.1] at run
    rw [env_snoc_eta ρ]
    exact ReplyQueryProofs.pending_cancel run (ρ 0)
  | _, _, .pair c g a htrg, hc, _, _, e₁, e₂, H, ch, htot, ρ, sep, hcp =>
    ControlTreeProofs.pair_child hc.1 a htrg e₁ e₂ ρ
      (desc c hc.2 (.let₂ (opDerivation htrg a.derivation) e₁)
        (.let₂ (opDerivation htrg a.derivation) e₂) H ch htot (tail (tail ρ))
        (separated_tail (separated_tail sep)) hcp)
  | _, _, .sumL c g a htrg R dR, hc, _, _, e₁, e₂, H, ch, htot, ρ, sep, hcp =>
    ControlTreeProofs.sum_left hc.1 a htrg e₁ e₂ dR dR ρ
      (desc c hc.2 (.case (opDerivation htrg a.derivation) e₁ dR)
        (.case (opDerivation htrg a.derivation) e₂ dR) H ch htot (tail ρ) (separated_tail sep) hcp)
  | _, _, .sumR c g a htrg L dL, hc, _, _, e₁, e₂, H, ch, htot, ρ, sep, hcp =>
    ControlTreeProofs.sum_right hc.1 a htrg dL dL e₁ e₂ ρ
      (desc c hc.2 (.case (opDerivation htrg a.derivation) dL e₁)
        (.case (opDerivation htrg a.derivation) dL e₂) H ch htot (tail ρ) (separated_tail sep) hcp)

/-- Native equality under the closure gives equal hole runs on the path. -/
theorem desc_abort {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (hc : c.OK pe)
    {t u : Tm Empty Φ n} (e₁ : Derivation Φ Γ₀ Γ t C) (e₂ : Derivation Φ Γ₀ Γ u C)
    (h : AbortEquiv pe Γ₀ Δ (c.fill t) (c.fill u) C) :
    ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe c.path ch ρ → mrun (choiceModel pe ch) e₁ ρ = mrun (choiceModel pe ch) e₂ ρ :=
  desc c hc e₁ e₂ (ReplyQueryProofs.choiceRuns_of_abortEquiv (c.fillD e₁) (c.fillD e₂) h)

omit [HasEff Φ ε] in
private theorem scrut_fresh {n : Nat} {Γ : BoundCtx (Ty α) n} {Kn : List (Query Φ Γ × Tm Empty Φ n)}
    {x : Query Φ Γ} (hx : x ∉ Kn.map Prod.fst) : scrut Kn x = keyTerm x := by
  change (lookupK Kn x).getD (keyTerm x) = keyTerm x
  rcases hlk : lookupK Kn x with _ | v
  · rfl
  · exact absurd (List.mem_map_of_mem (f := Prod.fst) (lookupK_mem hlk)) hx

/-- **Reading under the closure.** With distinct pins, a subtree is natively
its reading through the closure's known keys. -/
theorem read : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) → c.OK pe →
    Distinct c.path → (T : ControlTree Φ Γ) → (F : T.Fill C) →
      Equiv pe Γ₀ Δ (c.fill (T.term F)) (c.fill (termP T F c.kn)) C
  | _, _, .root, _, _, T, F => by
    change LocallyNameless.Equiv pe Γ₀ Δ (T.term F) (termP T F []) C
    rw [termP_nil]
    exact .refl (T.derivation F).toHasType
  | _, _, .left c f arg htrg R dR, hc, hd, T, F => by
    obtain ⟨hnew, hd⟩ := hd
    let S : ControlTree Φ _ := .node f arg htrg T .leaf
    let G : S.Fill C := (F, (⟨0, Fin.elim0, R, dR⟩ : LeafFill Φ _ C))
    have ih := read c hc.2 hd S G
    have hs : scrut c.kn ⟨f, arg⟩ = keyTerm ⟨f, arg⟩ := scrut_fresh (by rw [kn_keys]; exact hnew)
    change Equiv pe Γ₀ _ (c.fill (.case (.op f arg.term) (T.term F) R))
      (c.fill (.case (scrut c.kn ⟨f, arg⟩) (termP T F (liftK _ c.kn)) R)) C at ih
    rw [hs] at ih
    exact ih.trans (fill_equiv c (ControlNormalProofs.nodeP_left hc.1 htrg arg T F (kn_typed c)
      dR.toHasType))
  | _, _, .right c f arg htrg L dL, hc, hd, T, F => by
    obtain ⟨hnew, hd⟩ := hd
    let S : ControlTree Φ _ := .node f arg htrg .leaf T
    let G : S.Fill C := ((⟨0, Fin.elim0, L, dL⟩ : LeafFill Φ _ C), F)
    have ih := read c hc.2 hd S G
    have hs : scrut c.kn ⟨f, arg⟩ = keyTerm ⟨f, arg⟩ := scrut_fresh (by rw [kn_keys]; exact hnew)
    change Equiv pe Γ₀ _ (c.fill (.case (.op f arg.term) L (T.term F)))
      (c.fill (.case (scrut c.kn ⟨f, arg⟩) L (termP T F (liftK _ c.kn)))) C at ih
    rw [hs] at ih
    exact ih.trans (fill_equiv c (ControlNormalProofs.nodeP_right hc.1 htrg arg T F (kn_typed c)
      dL.toHasType))
  | _, _, .req c g a, hc, hd, T, F => read c hc.2 hd (.req g a T) F
  | _, _, .pair c g a htrg, hc, hd, T, F => read c hc.2 hd (.pair g a htrg T) F
  | _, _, .sumL c g a htrg R dR, hc, hd, T, F =>
    read c hc.2 hd (.sum g a htrg T .leaf) (F, (⟨0, Fin.elim0, R, dR⟩ : LeafFill Φ _ C))
  | _, _, .sumR c g a htrg L dL, hc, hd, T, F =>
    read c hc.2 hd (.sum g a htrg .leaf T) ((⟨0, Fin.elim0, L, dL⟩ : LeafFill Φ _ C), F)

/-- **Pruning under the closure.** -/
theorem prune {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (hc : c.OK pe)
    (hd : Distinct c.path) (T : ControlTree Φ Γ) (F : T.Fill C) (hT : T.OpsOK pe) :
    Equiv pe Γ₀ Δ (c.fill (T.term F)) (c.fill ((rnd T c.kn).term (rndF T c.kn F))) C :=
  (read c hc hd T F).trans (fill_equiv c
    ((termP_termQ T F (kn_typed c) hT).trans (termQ_rnd T F (kn_typed c) (kn_shape c))))

end PCtx


section Main

open PCtx

open ControlNormalProofs (treeRename fillRename size size_rename size_rnd_le keysOK_of_size opsOK_rnd
  opsOK_rename term_rename nodeStep fillStep)
open TreePruneProofs (upR leafRename asInj)

/-- The number of request nodes. -/
@[expose] def reqs : {n : Nat} → {Γ : BoundCtx (Ty α) n} → ControlTree Φ Γ → Nat
  | _, _, .leaf => 0
  | _, _, .node _ _ _ l r => reqs l + reqs r
  | _, _, .req _ _ t => reqs t + 1
  | _, _, .pair _ _ _ t => reqs t + 1
  | _, _, .sum _ _ _ l r => reqs l + reqs r + 1

theorem retLeaf_rename {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') (F : LeafFill Φ Γ C) (h : RetLeaf pe F) :
    RetLeaf pe (leafRename W F) := by
  obtain ⟨k, q, b, e⟩ := F
  cases k with
  | zero => exact ⟨h.1.rename _, QueryReplayProofs.prodCalls_rename _ h.2⟩
  | succ k => exact h.elim

theorem retOK_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → (F : T.Fill C) → ControlTree.RetOK pe T F →
      ControlTree.RetOK pe (treeRename T W) (fillRename T W F)
  | _, _, _, _, .leaf, W, F, h => retLeaf_rename W F h
  | _, _, _, _, .node _ _ _ l r, _, F, h => ⟨retOK_rename l _ F.1 h.1, retOK_rename r _ F.2 h.2⟩
  | _, _, _, _, .req _ _ t, _, F, h => retOK_rename t _ F h
  | _, _, _, _, .pair _ _ _ t, _, F, h => retOK_rename t _ F h
  | _, _, _, _, .sum _ _ _ l r, _, F, h => ⟨retOK_rename l _ F.1 h.1, retOK_rename r _ F.2 h.2⟩

theorem retOK_rnd : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) → (F : T.Fill C) → ControlTree.RetOK pe T F →
      ControlTree.RetOK pe (rnd T Kn) (rndF T Kn F)
  | _, _, .leaf, _, _, h => h
  | _, _, .node f arg (A := A) (B := B) htrg l r, Kn, F, h => by
    have il := retOK_rnd l (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))]) F.1 h.1
    have ir := retOK_rnd r (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))]) F.2 h.2
    change ControlTree.RetOK pe (nodeStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _)
      (fillStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _ _ _)
    generalize asInj A B (lookupK Kn ⟨f, arg⟩) = o
    rcases o with _ | ⟨_ | _, j, hj⟩
    · exact ⟨il, ir⟩
    · exact retOK_rename _ _ _ ir
    · exact retOK_rename _ _ _ il
  | _, _, .req g _ t, Kn, F, h => retOK_rnd t _ F h
  | _, _, .pair _ _ _ t, Kn, F, h => retOK_rnd t _ F h
  | _, _, .sum _ _ (A := A) (B := B) _ l r, Kn, F, h =>
    ⟨retOK_rnd l (liftK A Kn) F.1 h.1, retOK_rnd r (liftK B Kn) F.2 h.2⟩

section Eta

open ControlSubstProofs (SymSub treeSubst fillSubst treeSubst_term)

theorem size_subst : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (σ : Fin n → Tm Empty Φ m) → (h : SymSub pe Γ Γ' σ) →
      size (treeSubst T σ h) = size T
  | _, _, _, _, .leaf, _, _ => rfl
  | _, _, _, _, .node _ _ _ l r, _, _ => by
    simp only [treeSubst, size, size_subst l, size_subst r]
  | _, _, _, _, .req _ _ t, _, _ => by simp only [treeSubst, size, size_subst t]
  | _, _, _, _, .pair _ _ _ t, _, _ => by simp only [treeSubst, size, size_subst t]
  | _, _, _, _, .sum _ _ _ l r, _, _ => by
    simp only [treeSubst, size, size_subst l, size_subst r]

theorem reqs_subst : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (σ : Fin n → Tm Empty Φ m) → (h : SymSub pe Γ Γ' σ) →
      reqs (treeSubst T σ h) = reqs T
  | _, _, _, _, .leaf, _, _ => rfl
  | _, _, _, _, .node _ _ _ l r, _, _ => by
    simp only [treeSubst, reqs, reqs_subst l, reqs_subst r]
  | _, _, _, _, .req _ _ t, _, _ => by simp only [treeSubst, reqs, reqs_subst t]
  | _, _, _, _, .pair _ _ _ t, _, _ => by simp only [treeSubst, reqs, reqs_subst t]
  | _, _, _, _, .sum _ _ _ l r, _, _ => by
    simp only [treeSubst, reqs, reqs_subst l, reqs_subst r]

/-- Destructuring a whole reply: the reply slot becomes the pair of the two
component slots. -/
@[expose] def etaSub (n : Nat) : Fin (n + 1) → Tm Empty Φ (n + 2) :=
  Fin.cases (.pair (.bv 1) (.bv 0)) (fun i => .bv i.succ.succ)

theorem etaSub_ok {n : Nat} {Γ : BoundCtx (Ty α) n} {R A B : Ty α} (hR : R = .product A B) :
    SymSub pe (Γ.snoc R) ((Γ.snoc A).snoc B) (etaSub (Φ := Φ) n) := by
  subst hR
  refine ⟨fun i a hi => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · cases i using Fin.cases with
    | zero => cases hi
    | succ i => exact ⟨i.succ.succ, rfl, hi⟩
  · cases i using Fin.cases with
    | zero => exact .pair .bv .bv
    | succ i => exact .bv
  · cases i using Fin.cases with
    | zero => exact ⟨trivial, trivial⟩
    | succ i => trivial
  · cases i using Fin.cases with
    | zero => exact .pair .bv .bv
    | succ i => exact .bv

/-- **Reply eta.** A request whose reply is a pair, bound whole, is natively
the pair request whose continuation reads the reply as the pair of its
components: `pairEta`, `bindLetPair` and `letBeta`. -/
theorem req_eta {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Γ (instrSrc (τ := Ty α) g))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) g = .product A B) {T : Tm Empty Φ (n + 1)} {D : Ty α}
    (hT : HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) T D) :
    Equiv pe Γ₀ Γ (.let₁ (.op g a.term) T) (.let₂ (.op g a.term) (T.bsubst (etaSub n))) D := by
  have ho := ControlLeavesProofs.pairTyped g a htrg
  rw [htrg] at hT
  have hp : HasType Φ Γ₀ ((Γ.snoc A).snoc B) (.pair (.bv 1) (.bv 0)) (.product A B) := .pair .bv .bv
  have hbeta : Tm.instantiate (Tm.underBinder (Tm.underBinder T)) (.pair (.bv 1) (.bv 0)) =
      T.bsubst (etaSub n) := by
    unfold Tm.instantiate Tm.underBinder
    rw [Tm.bsubst_rename, Tm.bsubst_rename]
    exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) T
  rw [← hbeta]
  exact ((Equiv.let₁ (Equiv.pairEta ho).symm (.refl hT)).trans (Equiv.bindLetPair ho hp hT)).trans
    (Equiv.let₂ (.refl ho) (Equiv.letBeta (.pair .bv .bv) hp hT.underBinder.underBinder))

/-- Inspecting a whole sum reply on its `inl` branch: the reply slot becomes
`inl x`. -/
@[expose] def inlSub (n : Nat) : Fin (n + 1) → Tm Empty Φ (n + 1) :=
  Fin.cases (.inl (.bv 0)) (fun i => .bv i.succ)

/-- The `inr` branch: the reply slot becomes `inr y`. -/
@[expose] def inrSub (n : Nat) : Fin (n + 1) → Tm Empty Φ (n + 1) :=
  Fin.cases (.inr (.bv 0)) (fun i => .bv i.succ)

theorem inlSub_ok {n : Nat} {Γ : BoundCtx (Ty α) n} {R A B : Ty α} (hR : R = .coprod A B) :
    SymSub pe (Γ.snoc R) (Γ.snoc A) (inlSub (Φ := Φ) n) := by
  subst hR
  refine ⟨fun i a hi => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · cases i using Fin.cases with
    | zero => cases hi
    | succ i => exact ⟨i.succ, rfl, hi⟩
  · cases i using Fin.cases with
    | zero => exact .inl .bv
    | succ i => exact .bv
  · cases i using Fin.cases with
    | zero => exact trivial
    | succ i => trivial
  · cases i using Fin.cases with
    | zero => exact .inl .bv
    | succ i => exact .bv

theorem inrSub_ok {n : Nat} {Γ : BoundCtx (Ty α) n} {R A B : Ty α} (hR : R = .coprod A B) :
    SymSub pe (Γ.snoc R) (Γ.snoc B) (inrSub (Φ := Φ) n) := by
  subst hR
  refine ⟨fun i a hi => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · cases i using Fin.cases with
    | zero => cases hi
    | succ i => exact ⟨i.succ, rfl, hi⟩
  · cases i using Fin.cases with
    | zero => exact .inr .bv
    | succ i => exact .bv
  · cases i using Fin.cases with
    | zero => exact trivial
    | succ i => trivial
  · cases i using Fin.cases with
    | zero => exact .inr .bv
    | succ i => exact .bv

/-- **Sum-reply eta.** A request whose sum reply is bound whole is natively
the sum request whose branches read the reply slot as `inl x` and `inr y`:
`caseEta`, `bindLetCase` and `letBeta`. The request stays first. -/
theorem sum_eta {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Γ (instrSrc (τ := Ty α) g))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) g = .coprod A B) {T : Tm Empty Φ (n + 1)} {D : Ty α}
    (hT : HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) T D) :
    Equiv pe Γ₀ Γ (.let₁ (.op g a.term) T)
      (.case (.op g a.term) (T.bsubst (inlSub n)) (T.bsubst (inrSub n))) D := by
  have ho : HasType Φ Γ₀ Γ (.op g a.term) (.coprod A B) := (opDerivation htrg a.derivation).toHasType
  rw [htrg] at hT
  have hl : HasType Φ Γ₀ (Γ.snoc A) (.inl (.bv 0)) (.coprod A B) := .inl .bv
  have hr : HasType Φ Γ₀ (Γ.snoc B) (.inr (.bv 0)) (.coprod A B) := .inr .bv
  have bl : Tm.instantiate (Tm.underBinder T) (.inl (.bv 0)) = T.bsubst (inlSub n) := by
    unfold Tm.instantiate Tm.underBinder
    rw [Tm.bsubst_rename]
    exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) T
  have br : Tm.instantiate (Tm.underBinder T) (.inr (.bv 0)) = T.bsubst (inrSub n) := by
    unfold Tm.instantiate Tm.underBinder
    rw [Tm.bsubst_rename]
    exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) T
  rw [← bl, ← br]
  exact ((Equiv.let₁ (Equiv.caseEta ho).symm (.refl hT)).trans (Equiv.bindLetCase ho hl hr hT)).trans
    (Equiv.case (.refl ho) (Equiv.letBeta (.inl .bv) hl hT.underBinder)
      (Equiv.letBeta (.inr .bv) hr hT.underBinder))

end Eta

/-- Equal runs sending pending requests first send the same request. -/
theorem heads {X : Type} {g g' : Φ} {x : CVal α Φ (instrSrc (τ := Ty α) g)}
    {y : CVal α Φ (instrSrc (τ := Ty α) g')}
    {k : CVal α Φ (instrTrg (τ := Ty α) g) → CObs α Φ X}
    {l : CVal α Φ (instrTrg (τ := Ty α) g') → CObs α Φ X}
    (h : (pending g x >>= k) = (pending g' y >>= l)) : g = g' ∧ HEq x y := by
  have mine := (MixedProofs.request_log_one (k := k) (r := .error ⟨g, x⟩)).mpr rfl
  rw [h, MixedProofs.request_log_one] at mine
  exact CCall.mk.inj (Except.error.inj mine)

theorem left_total (hps : PureSum (α := α) (Φ := Φ) pe) :
    ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
  fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg

/-- The reflection goal under a closure. -/
@[expose] def Goal (pe : ε) {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ)
    (S₁ : ControlTree Φ Γ) (F₁ : S₁.Fill C) (S₂ : ControlTree Φ Γ) (F₂ : S₂.Fill C) : Prop :=
  c.OK pe → Distinct c.path → S₁.OpsOK pe → S₂.OpsOK pe → ControlTree.RetOK pe S₁ F₁ → ControlTree.RetOK pe S₂ F₂ →
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe c.path ch ρ →
        mrun (choiceModel pe ch) (S₁.derivation F₁) ρ = mrun (choiceModel pe ch) (S₂.derivation F₂) ρ) →
    AbortEquiv pe Γ₀ Δ (c.fill (S₁.term F₁)) (c.fill (S₂.term F₂)) C

theorem goal_symm {n : Nat} {Γ : BoundCtx (Ty α) n} {c : PCtx Φ Δ C Γ} {S₁ : ControlTree Φ Γ}
    {F₁ : S₁.Fill C} {S₂ : ControlTree Φ Γ} {F₂ : S₂.Fill C} (h : Goal pe c S₂ F₂ S₁ F₁) :
    Goal pe c S₁ F₁ S₂ F₂ := fun hc hd h₁ h₂ r₁ r₂ H =>
  AbortEquiv.symm (h hc hd h₂ h₁ r₂ r₁ (fun ch htot ρ sep hcp => (H ch htot ρ sep hcp).symm))

/-- **Two returns.** -/
theorem leaf_leaf (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (c : PCtx Φ Δ C Γ) (F₁ F₂ : (ControlTree.leaf : ControlTree Φ Γ).Fill C) :
    Goal pe c .leaf F₁ .leaf F₂ := by
  intro _ hd _ _ r₁ r₂ H
  obtain ⟨k₁, q₁, b₁, e₁⟩ := F₁
  obtain ⟨k₂, q₂, b₂, e₂⟩ := F₂
  cases k₁ with
  | succ k => exact r₁.elim
  | zero =>
    cases k₂ with
    | succ k => exact r₂.elim
    | zero =>
      exact fill_abort c (RaggedProofs.reflects_ret hps c.path hd (⟨b₁, e₁⟩ : LeafBody Φ Γ C)
        ⟨b₂, e₂⟩ r₁ r₂ H)

/-- **A return against a request.** -/
theorem leaf_req (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (c : PCtx Φ Δ C Γ) (F₁ : (ControlTree.leaf : ControlTree Φ Γ).Fill C) (g : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g)) (t : ControlTree Φ (Γ.snoc (instrTrg (τ := Ty α) g)))
    (F₂ : t.Fill C) : Goal pe c .leaf F₁ (.req g a t) F₂ := by
  intro _ hd _ h₂ r₁ _ H
  obtain ⟨k₁, q₁, b₁, e₁⟩ := F₁
  cases k₁ with
  | succ k => exact r₁.elim
  | zero =>
    refine fill_abort c ?_
    rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
    · have htot0 : ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
        fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg
      obtain ⟨ch', htot', hc, -⟩ := build c.path hd _ htot0 ρ sep
      have run := H ch' htot' ρ sep hc
      change mrun _ e₁ ρ = mrun _ (.let₁ (.op (f := g) a.derivation) (t.derivation F₂)) ρ at run
      rw [ReplyQueryProofs.mrun_request h₂.1] at run
      obtain ⟨v, hv⟩ := SpineAlignProofs.leaf_pure (ch := ch') e₁ r₁.1 r₁.2 ρ
      rw [hv] at run
      exact absurd run SpineAlignProofs.pure_ne_pending
    · exact DeadReplyProofs.dead_collapse hdead e₁ ((ControlTree.req g a t).derivation F₂)

/-- **A return against a pair request.** -/
theorem leaf_pair (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (c : PCtx Φ Δ C Γ) (F₁ : (ControlTree.leaf : ControlTree Φ Γ).Fill C) (g : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) g = .product A B) (t : ControlTree Φ ((Γ.snoc A).snoc B))
    (F₂ : t.Fill C) : Goal pe c .leaf F₁ (.pair g a htrg t) F₂ := by
  intro _ hd _ h₂ r₁ _ H
  obtain ⟨k₁, q₁, b₁, e₁⟩ := F₁
  cases k₁ with
  | succ k => exact r₁.elim
  | zero =>
    refine fill_abort c ?_
    rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
    · have htot0 : ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
        fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg
      obtain ⟨ch', htot', hc, -⟩ := build c.path hd _ htot0 ρ sep
      have run := H ch' htot' ρ sep hc
      change mrun _ e₁ ρ = mrun _ (.let₂ (opDerivation htrg a.derivation) (t.derivation F₂)) ρ at run
      rw [ControlTreeProofs.mrun_pair h₂.1] at run
      obtain ⟨v, hv⟩ := SpineAlignProofs.leaf_pure (ch := ch') e₁ r₁.1 r₁.2 ρ
      rw [hv] at run
      exact absurd run SpineAlignProofs.pure_ne_pending
    · exact DeadReplyProofs.dead_collapse hdead e₁ ((ControlTree.pair g a htrg t).derivation F₂)

/-- **Two pair requests with the same head.** The reply is cancelled at the
two component slots of every separated environment below. -/
theorem pair_pair {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (g : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) g = .product A B) (t₁ t₂ : ControlTree Φ ((Γ.snoc A).snoc B))
    (F₁ : t₁.Fill C) (F₂ : t₂.Fill C) (IH : Goal pe (c.pair g a htrg) t₁ F₁ t₂ F₂) :
    Goal pe c (.pair g a htrg t₁) F₁ (.pair g a htrg t₂) F₂ :=
  fun hc hd h₁ h₂ r₁ r₂ H => IH ⟨h₁.1, hc⟩ hd h₁.2 h₂.2 r₁ r₂ (fun ch htot ρ sep hcp =>
    ControlTreeProofs.pair_child h₁.1 a htrg _ _ ρ
      (H ch htot _ (separated_tail (separated_tail sep)) hcp))

/-- **A whole reply against its destructuring.** The whole-reply request is
rewritten by `req_eta`, its continuation read through `etaSub`, and the two
pair requests are compared. -/
theorem req_pair {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (g : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) g = .product A B)
    (t₁ : ControlTree Φ (Γ.snoc (instrTrg (τ := Ty α) g))) (t₂ : ControlTree Φ ((Γ.snoc A).snoc B))
    (F₁ : t₁.Fill C) (F₂ : t₂.Fill C)
    (IH : Goal pe (c.pair g a htrg)
      (ControlSubstProofs.treeSubst t₁ (etaSub n) (etaSub_ok (pe := pe) htrg))
      (ControlSubstProofs.fillSubst t₁ (etaSub n) (etaSub_ok (pe := pe) htrg) F₁) t₂ F₂) :
    Goal pe c (.req g a t₁) F₁ (.pair g a htrg t₂) F₂ := by
  intro hc hd h₁ h₂ r₁ r₂ H
  let t₁' := ControlSubstProofs.treeSubst t₁ (etaSub n) (etaSub_ok (pe := pe) htrg)
  let F₁' := ControlSubstProofs.fillSubst t₁ (etaSub n) (etaSub_ok (pe := pe) htrg) F₁
  have E : Equiv pe Γ₀ Γ ((ControlTree.req g a t₁).term F₁) ((ControlTree.pair g a htrg t₁').term F₁')
      C := by
    change Equiv pe Γ₀ Γ (.let₁ (.op g a.term) (t₁.term F₁)) (.let₂ (.op g a.term) (t₁'.term F₁')) C
    rw [ControlSubstProofs.treeSubst_term]
    exact req_eta g a htrg (t₁.derivation F₁).toHasType
  have E2 := fill_equiv c E
  have core := pair_pair c g a htrg t₁' t₂ F₁' F₂ IH hc hd
    ⟨h₁.1, ControlSubstProofs.treeSubst_opsOK t₁ _ _ h₁.2⟩ h₂
    (ControlSubstProofs.treeSubst_retOK t₁ _ _ F₁ r₁) r₂ (fun ch htot ρ sep hcp =>
      (desc_abort c hc _ _ (.equiv E2) ch htot ρ sep hcp).symm.trans (H ch htot ρ sep hcp))
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E2
  exact N.trans core

/-- **A return against a sum request.** The request is observed even when
both summands are empty. -/
theorem leaf_sum (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (c : PCtx Φ Δ C Γ) (F₁ : (ControlTree.leaf : ControlTree Φ Γ).Fill C) (g : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) g = .coprod A B) (l : ControlTree Φ (Γ.snoc A))
    (r : ControlTree Φ (Γ.snoc B)) (F₂ : (ControlTree.sum g a htrg l r).Fill C) :
    Goal pe c .leaf F₁ (.sum g a htrg l r) F₂ := by
  intro _ hd _ h₂ r₁ _ H
  obtain ⟨k₁, q₁, b₁, e₁⟩ := F₁
  cases k₁ with
  | succ k => exact r₁.elim
  | zero =>
    refine fill_abort c ?_
    rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
    · obtain ⟨ch', htot', hc, -⟩ := build c.path hd _ (left_total hps) ρ sep
      have run := H ch' htot' ρ sep hc
      change mrun _ e₁ ρ =
        mrun _ (.case (opDerivation htrg a.derivation) (l.derivation F₂.1) (r.derivation F₂.2)) ρ at run
      rw [ControlTreeProofs.mrun_sum h₂.1] at run
      obtain ⟨v, hv⟩ := SpineAlignProofs.leaf_pure (ch := ch') e₁ r₁.1 r₁.2 ρ
      rw [hv] at run
      exact absurd run SpineAlignProofs.pure_ne_pending
    · exact DeadReplyProofs.dead_collapse hdead e₁ ((ControlTree.sum g a htrg l r).derivation F₂)

/-- **Two sum requests with the same head.** Each branch is compared under
its closure step, with the pending request cancelled at the branch's own
tagged reply. An empty summand leaves its branch context dead, so only that
continuation collapses; the request above stays. -/
theorem sum_sum {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (g : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) g = .coprod A B) (l₁ l₂ : ControlTree Φ (Γ.snoc A))
    (r₁ r₂ : ControlTree Φ (Γ.snoc B)) (F₁ : (ControlTree.sum g a htrg l₁ r₁).Fill C)
    (F₂ : (ControlTree.sum g a htrg l₂ r₂).Fill C)
    (IHl : Goal pe (c.sumL g a htrg (r₁.term F₁.2) (r₁.derivation F₁.2)) l₁ F₁.1 l₂ F₂.1)
    (IHr : Goal pe (c.sumR g a htrg (l₂.term F₂.1) (l₂.derivation F₂.1)) r₁ F₁.2 r₂ F₂.2) :
    Goal pe c (.sum g a htrg l₁ r₁) F₁ (.sum g a htrg l₂ r₂) F₂ := by
  intro hc hd h₁ h₂ o₁ o₂ H
  have left := IHl ⟨h₁.1, hc⟩ hd h₁.2.1 h₂.2.1 o₁.1 o₂.1 (fun ch htot ρ sep hcp =>
    ControlTreeProofs.sum_left h₁.1 a htrg _ _ _ _ ρ (H ch htot _ (separated_tail sep) hcp))
  have right := IHr ⟨h₁.1, hc⟩ hd h₁.2.2 h₂.2.2 o₁.2 o₂.2 (fun ch htot ρ sep hcp =>
    ControlTreeProofs.sum_right h₁.1 a htrg _ _ _ _ ρ (H ch htot _ (separated_tail sep) hcp))
  exact left.trans right

/-- **A whole sum reply against its inspection.** The whole-reply request
is rewritten by `sum_eta`; its continuation is read through `inlSub` and
`inrSub` on the two branches, and the two sum requests are compared. -/
theorem req_sum {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (g : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) g = .coprod A B)
    (t₁ : ControlTree Φ (Γ.snoc (instrTrg (τ := Ty α) g))) (l₂ : ControlTree Φ (Γ.snoc A))
    (r₂ : ControlTree Φ (Γ.snoc B)) (F₁ : t₁.Fill C) (F₂ : (ControlTree.sum g a htrg l₂ r₂).Fill C)
    (IHl : Goal pe (c.sumL g a htrg
        ((ControlSubstProofs.treeSubst t₁ (inrSub n) (inrSub_ok (pe := pe) htrg)).term
          (ControlSubstProofs.fillSubst t₁ (inrSub n) (inrSub_ok (pe := pe) htrg) F₁))
        ((ControlSubstProofs.treeSubst t₁ (inrSub n) (inrSub_ok (pe := pe) htrg)).derivation
          (ControlSubstProofs.fillSubst t₁ (inrSub n) (inrSub_ok (pe := pe) htrg) F₁)))
      (ControlSubstProofs.treeSubst t₁ (inlSub n) (inlSub_ok (pe := pe) htrg))
      (ControlSubstProofs.fillSubst t₁ (inlSub n) (inlSub_ok (pe := pe) htrg) F₁) l₂ F₂.1)
    (IHr : Goal pe (c.sumR g a htrg (l₂.term F₂.1) (l₂.derivation F₂.1))
      (ControlSubstProofs.treeSubst t₁ (inrSub n) (inrSub_ok (pe := pe) htrg))
      (ControlSubstProofs.fillSubst t₁ (inrSub n) (inrSub_ok (pe := pe) htrg) F₁) r₂ F₂.2) :
    Goal pe c (.req g a t₁) F₁ (.sum g a htrg l₂ r₂) F₂ := by
  intro hc hd h₁ h₂ o₁ o₂ H
  let tl := ControlSubstProofs.treeSubst t₁ (inlSub n) (inlSub_ok (pe := pe) htrg)
  let tr := ControlSubstProofs.treeSubst t₁ (inrSub n) (inrSub_ok (pe := pe) htrg)
  let Fl := ControlSubstProofs.fillSubst t₁ (inlSub n) (inlSub_ok (pe := pe) htrg) F₁
  let Fr := ControlSubstProofs.fillSubst t₁ (inrSub n) (inrSub_ok (pe := pe) htrg) F₁
  have E : Equiv pe Γ₀ Γ ((ControlTree.req g a t₁).term F₁)
      ((ControlTree.sum g a htrg tl tr).term ((Fl, Fr) : (ControlTree.sum g a htrg tl tr).Fill C)) C := by
    change Equiv pe Γ₀ Γ (.let₁ (.op g a.term) (t₁.term F₁))
      (.case (.op g a.term) (tl.term Fl) (tr.term Fr)) C
    rw [ControlSubstProofs.treeSubst_term, ControlSubstProofs.treeSubst_term]
    exact sum_eta g a htrg (t₁.derivation F₁).toHasType
  have E2 := fill_equiv c E
  have core := sum_sum c g a htrg tl l₂ tr r₂ (Fl, Fr) F₂ IHl IHr hc hd
    ⟨h₁.1, ControlSubstProofs.treeSubst_opsOK t₁ _ _ h₁.2,
      ControlSubstProofs.treeSubst_opsOK t₁ _ _ h₁.2⟩ h₂
    ⟨ControlSubstProofs.treeSubst_retOK t₁ _ _ F₁ o₁, ControlSubstProofs.treeSubst_retOK t₁ _ _ F₁ o₁⟩
    o₂ (fun ch htot ρ sep hcp =>
      (desc_abort c hc _ _ (.equiv E2) ch htot ρ sep hcp).symm.trans (H ch htot ρ sep hcp))
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E2
  exact N.trans core

/-- **A case node against anything.** Its key is inserted around the other
program by `case_insert`. Both children are compared under the extended
closure, whose known keys include the new pin. -/
theorem node_case {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (f : Φ)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (l : ControlTree Φ (Γ.snoc A)) (r : ControlTree Φ (Γ.snoc B))
    (F₁ : (ControlTree.node f arg htrg l r).Fill C) (S₂ : ControlTree Φ Γ) (F₂ : S₂.Fill C)
    (hk : (⟨f, arg⟩ : Query Φ Γ) ∉ c.path.keys)
    (IHl : Goal pe (c.left f arg htrg (r.term F₁.2) (r.derivation F₁.2)) l F₁.1
      (treeRename S₂ (BoundCtx.Renaming.succ Γ A)) (fillRename S₂ (BoundCtx.Renaming.succ Γ A) F₂))
    (IHr : Goal pe (c.right f arg htrg ((treeRename S₂ (BoundCtx.Renaming.succ Γ A)).term
        (fillRename S₂ (BoundCtx.Renaming.succ Γ A) F₂))
        ((treeRename S₂ (BoundCtx.Renaming.succ Γ A)).derivation
          (fillRename S₂ (BoundCtx.Renaming.succ Γ A) F₂))) r F₁.2
      (treeRename S₂ (BoundCtx.Renaming.succ Γ B)) (fillRename S₂ (BoundCtx.Renaming.succ Γ B) F₂)) :
    Goal pe c (.node f arg htrg l r) F₁ S₂ F₂ := by
  intro hc hd h₁ h₂ r₁ r₂ H
  obtain ⟨hf, hl, hr⟩ := h₁
  let S₂A := treeRename S₂ (BoundCtx.Renaming.succ Γ A)
  let F₂A := fillRename S₂ (BoundCtx.Renaming.succ Γ A) F₂
  let S₂B := treeRename S₂ (BoundCtx.Renaming.succ Γ B)
  let F₂B := fillRename S₂ (BoundCtx.Renaming.succ Γ B) F₂
  let S₂' : ControlTree Φ Γ := .node f arg htrg S₂A S₂B
  let F₂' : S₂'.Fill C := (F₂A, F₂B)
  have te : HasType Φ Γ₀ Γ (.op f arg.term) (.coprod A B) :=
    (opDerivation htrg arg.derivation).toHasType
  have Eins : Equiv pe Γ₀ Γ (S₂.term F₂) (S₂'.term F₂') C := by
    change Equiv pe Γ₀ Γ (S₂.term F₂) (.case (.op f arg.term) (S₂A.term F₂A) (S₂B.term F₂B)) C
    rw [term_rename, term_rename]
    exact (TestTreeProofs.case_insert (.op hf (Bool.BoolProofs.symbol_pure arg)) te
      (S₂.derivation F₂).toHasType).symm
  have E2 := fill_equiv c Eins
  have H' : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe c.path ch ρ →
        mrun (choiceModel pe ch) ((ControlTree.node f arg htrg l r).derivation F₁) ρ =
          mrun (choiceModel pe ch) (S₂'.derivation F₂') ρ := fun ch htot ρ sep hcp =>
    (H ch htot ρ sep hcp).trans
      (desc_abort c hc (S₂.derivation F₂) (S₂'.derivation F₂') (.equiv E2) ch htot ρ sep hcp)
  have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
  have left := IHl ⟨hf, hc⟩ ⟨hk, hd⟩ hl (opsOK_rename S₂ _ h₂) r₁.1 (retOK_rename S₂ _ F₂ r₂) (by
    intro ch htot ρ sep hcp
    obtain ⟨hcp, hpin⟩ := hcp
    have run := H' ch htot (tail ρ) (separated_tail sep) hcp
    have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
      ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
    rw [env_snoc_eta ρ]
    exact (SumPayloadProofs.mrun_query_inl htrg arg (l.derivation F₁.1) (r.derivation F₁.2) (tail ρ)
      pinned).symm.trans (run.trans (SumPayloadProofs.mrun_query_inl htrg arg (S₂A.derivation F₂A)
        (S₂B.derivation F₂B) (tail ρ) pinned)))
  have right := IHr ⟨hf, hc⟩ ⟨hk, hd⟩ hr (opsOK_rename S₂ _ h₂) r₁.2 (retOK_rename S₂ _ F₂ r₂) (by
    intro ch htot ρ sep hcp
    obtain ⟨hcp, hpin⟩ := hcp
    have run := H' ch htot (tail ρ) (separated_tail sep) hcp
    have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
      ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
    rw [env_snoc_eta ρ]
    exact (SumPayloadProofs.mrun_query_inr htrg arg (l.derivation F₁.1) (r.derivation F₁.2) (tail ρ)
      pinned).symm.trans (run.trans (SumPayloadProofs.mrun_query_inr htrg arg (S₂A.derivation F₂A)
        (S₂B.derivation F₂B) (tail ρ) pinned)))
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E2.symm
  exact (left.trans right).trans N


/-- **The central induction.** Under any typed path closure with distinct,
pure pins, two programs with equal runs at every separated environment and
admissible choice compatible with the path are natively equal once closed.
-/
theorem main (hps : PureSum (α := α) (Φ := Φ) pe) : ∀ (N M : Nat) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (c : PCtx Φ Δ C Γ) (S₁ : ControlTree Φ Γ) (F₁ : S₁.Fill C) (S₂ : ControlTree Φ Γ) (F₂ : S₂.Fill C),
      size S₁ + size S₂ = N → reqs S₁ + reqs S₂ = M → Goal pe c S₁ F₁ S₂ F₂ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ihM =>
  intro n Γ c S₁ F₁ S₂ F₂ hN hM
  by_cases h1 : size (rnd S₁ c.kn) < size S₁
  · intro hc hd h₁ h₂ r₁ r₂ H
    have E := PCtx.prune c hc hd S₁ F₁ h₁
    have ih := ihN _ (by omega) _ c (rnd S₁ c.kn) (rndF S₁ c.kn F₁) S₂ F₂ rfl rfl hc hd
      (opsOK_rnd S₁ _ h₁) h₂ (retOK_rnd S₁ _ F₁ r₁) r₂ (fun ch htot ρ sep hcp =>
        (desc_abort c hc (S₁.derivation F₁) _ (.equiv E) ch htot ρ sep hcp).symm.trans
          (H ch htot ρ sep hcp))
    have N₀ : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E
    exact N₀.trans ih
  by_cases h2 : size (rnd S₂ c.kn) < size S₂
  · intro hc hd h₁ h₂ r₁ r₂ H
    have E := PCtx.prune c hc hd S₂ F₂ h₂
    have ih := ihN _ (by omega) _ c S₁ F₁ (rnd S₂ c.kn) (rndF S₂ c.kn F₂) rfl rfl hc hd
      h₁ (opsOK_rnd S₂ _ h₂) r₁ (retOK_rnd S₂ _ F₂ r₂) (fun ch htot ρ sep hcp =>
        (H ch htot ρ sep hcp).trans (desc_abort c hc (S₂.derivation F₂) _ (.equiv E) ch htot ρ sep hcp))
    have N₀ : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E.symm
    exact ih.trans N₀
  have s1 : size (rnd S₁ c.kn) = size S₁ := le_antisymm (size_rnd_le S₁ _) (not_lt.mp h1)
  have s2 : size (rnd S₂ c.kn) = size S₂ := le_antisymm (size_rnd_le S₂ _) (not_lt.mp h2)
  cases S₁ with
  | node f arg htrg l r =>
    intro hc hd h₁ h₂ r₁ r₂ H
    have k1 := keysOK_of_size _ c.path (c.kn_keys) (c.kn_shape) h₁ s1
    change size l + size r + 1 + size S₂ = N at hN
    refine node_case c f arg htrg l r F₁ S₂ F₂ k1.2.1 ?_ ?_ hc hd h₁ h₂ r₁ r₂ H
    · exact ihN _ (by rw [size_rename]; omega) _ _ _ _ _ _ rfl rfl
    · exact ihN _ (by rw [size_rename]; omega) _ _ _ _ _ _ rfl rfl
  | leaf =>
    cases S₂ with
    | leaf => exact leaf_leaf hps c F₁ F₂
    | req g a t => exact leaf_req hps c F₁ g a t F₂
    | pair g a htrg t => exact leaf_pair hps c F₁ g a htrg t F₂
    | sum g a htrg l r => exact leaf_sum hps c F₁ g a htrg l r F₂
    | node f arg htrg l r =>
      intro hc hd h₁ h₂ r₁ r₂ H
      have k2 := keysOK_of_size _ c.path (c.kn_keys) (c.kn_shape) h₂ s2
      change 0 + (size l + size r + 1) = N at hN
      refine goal_symm (node_case c f arg htrg l r F₂ .leaf F₁ k2.2.1 ?_ ?_) hc hd h₁ h₂ r₁ r₂ H
      · exact ihN _ (by rw [size_rename]; change size l + 0 < N; omega) _ _ _ _ _ _ rfl rfl
      · exact ihN _ (by rw [size_rename]; change size r + 0 < N; omega) _ _ _ _ _ _ rfl rfl
  | req g a t₁ =>
    cases S₂ with
    | leaf => exact goal_symm (leaf_req hps c F₂ g a t₁ F₁)
    | node f arg htrg l r =>
      intro hc hd h₁ h₂ r₁ r₂ H
      have k2 := keysOK_of_size _ c.path (c.kn_keys) (c.kn_shape) h₂ s2
      change size t₁ + (size l + size r + 1) = N at hN
      refine goal_symm (node_case c f arg htrg l r F₂ (.req g a t₁) F₁ k2.2.1 ?_ ?_)
        hc hd h₁ h₂ r₁ r₂ H
      · exact ihN _ (by rw [size_rename]; change size l + size t₁ < N; omega) _ _ _ _ _ _ rfl rfl
      · exact ihN _ (by rw [size_rename]; change size r + size t₁ < N; omega) _ _ _ _ _ _ rfl rfl
    | sum g' a' htrg' l₂ r₂ =>
      intro hc hd h₁ h₂ o₁ o₂ H
      change size t₁ + (size l₂ + size r₂ + 1) = N at hN
      rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
      · obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ (left_total hps) ρ sep
        have run := H ch' htot' ρ sep hcp
        change mrun _ (.let₁ (.op (f := g) a.derivation) (t₁.derivation F₁)) ρ =
          mrun _ (.case (opDerivation htrg' a'.derivation) (l₂.derivation F₂.1) (r₂.derivation F₂.2))
            ρ at run
        rw [ReplyQueryProofs.mrun_request h₁.1, ControlTreeProofs.mrun_sum h₂.1] at run
        obtain ⟨hg, hx⟩ := heads run
        subst hg
        have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
        subst ha
        exact req_sum c g a htrg' t₁ l₂ r₂ F₁ F₂
          (ihN _ (by rw [size_subst]; omega) _ _ _ _ _ _ rfl rfl)
          (ihN _ (by rw [size_subst]; omega) _ _ _ _ _ _ rfl rfl) hc hd h₁ h₂ o₁ o₂ H
      · exact fill_abort c (DeadReplyProofs.dead_collapse hdead
          ((ControlTree.req g a t₁).derivation F₁) ((ControlTree.sum g' a' htrg' l₂ r₂).derivation F₂))
    | pair g' a' htrg' t₂ =>
      intro hc hd h₁ h₂ r₁ r₂ H
      change size t₁ + size t₂ = N at hN
      change reqs t₁ + 1 + (reqs t₂ + 1) = M at hM
      rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
      · obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ (left_total hps) ρ sep
        have run := H ch' htot' ρ sep hcp
        change mrun _ (.let₁ (.op (f := g) a.derivation) (t₁.derivation F₁)) ρ =
          mrun _ (.let₂ (opDerivation htrg' a'.derivation) (t₂.derivation F₂)) ρ at run
        rw [ReplyQueryProofs.mrun_request h₁.1, ControlTreeProofs.mrun_pair h₂.1] at run
        obtain ⟨hg, hx⟩ := heads run
        subst hg
        have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
        subst ha
        exact req_pair c g a htrg' t₁ t₂ F₁ F₂
          (ihM (reqs t₁ + reqs t₂) (by omega) (c.pair g a htrg')
            (ControlSubstProofs.treeSubst t₁ (etaSub _) (etaSub_ok (pe := pe) htrg'))
            (ControlSubstProofs.fillSubst t₁ (etaSub _) (etaSub_ok (pe := pe) htrg') F₁) t₂ F₂
            (by rw [size_subst]; exact hN) (by rw [reqs_subst]))
          hc hd h₁ h₂ r₁ r₂ H
      · exact fill_abort c (DeadReplyProofs.dead_collapse hdead
          ((ControlTree.req g a t₁).derivation F₁) ((ControlTree.pair g' a' htrg' t₂).derivation F₂))
    | req g' a' t₂ =>
      intro hc hd h₁ h₂ r₁ r₂ H
      change size t₁ + size t₂ = N at hN
      change reqs t₁ + 1 + (reqs t₂ + 1) = M at hM
      rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
      · have htot0 : ChoiceTotal pe (SumPayloadProofs.leftChoice (α := α) (Φ := Φ)) :=
          fun g hg _ => SumPayloadProofs.leftChoice_total hps g hg
        obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ htot0 ρ sep
        have run := H ch' htot' ρ sep hcp
        change mrun _ (.let₁ (.op (f := g) a.derivation) (t₁.derivation F₁)) ρ =
          mrun _ (.let₁ (.op (f := g') a'.derivation) (t₂.derivation F₂)) ρ at run
        rw [ReplyQueryProofs.mrun_request h₁.1, ReplyQueryProofs.mrun_request h₂.1] at run
        have mine := (MixedProofs.request_log_one (f := g)
          (x := (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ)
          (k := fun y => mrun (choiceModel pe ch') (t₁.derivation F₁) (ρ.snoc y))
          (r := .error ⟨g, (Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ⟩)).mpr rfl
        rw [run, MixedProofs.request_log_one] at mine
        obtain ⟨hg, hx⟩ := CCall.mk.inj (Except.error.inj mine)
        subst hg
        have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
        subst ha
        exact ihM (reqs t₁ + reqs t₂) (by omega) (c.req g a) t₁ F₁ t₂ F₂ hN rfl ⟨h₁.1, hc⟩ hd
          h₁.2 h₂.2 r₁ r₂ (by
            intro ch htot ρ' sep' hc'
            have run' := H ch htot (tail ρ') (separated_tail sep') hc'
            change mrun _ (.let₁ (.op (f := g) a.derivation) (t₁.derivation F₁)) (tail ρ') =
              mrun _ (.let₁ (.op (f := g) a.derivation) (t₂.derivation F₂)) (tail ρ') at run'
            rw [ReplyQueryProofs.mrun_request h₁.1, ReplyQueryProofs.mrun_request h₁.1] at run'
            rw [env_snoc_eta ρ']
            exact ReplyQueryProofs.pending_cancel run' (ρ' 0))
      · exact fill_abort c (DeadReplyProofs.dead_collapse hdead
          ((ControlTree.req g a t₁).derivation F₁) ((ControlTree.req g' a' t₂).derivation F₂))
  | pair g a htrg t₁ =>
    cases S₂ with
    | leaf => exact goal_symm (leaf_pair hps c F₂ g a htrg t₁ F₁)
    | node f arg htrg₂ l r =>
      intro hc hd h₁ h₂ r₁ r₂ H
      have k2 := keysOK_of_size _ c.path (c.kn_keys) (c.kn_shape) h₂ s2
      change size t₁ + (size l + size r + 1) = N at hN
      refine goal_symm (node_case c f arg htrg₂ l r F₂ (.pair g a htrg t₁) F₁ k2.2.1 ?_ ?_)
        hc hd h₁ h₂ r₁ r₂ H
      · exact ihN _ (by rw [size_rename]; change size l + size t₁ < N; omega) _ _ _ _ _ _ rfl rfl
      · exact ihN _ (by rw [size_rename]; change size r + size t₁ < N; omega) _ _ _ _ _ _ rfl rfl
    | req g' a' t₂ =>
      intro hc hd h₁ h₂ r₁ r₂ H
      change size t₁ + size t₂ = N at hN
      change reqs t₁ + 1 + (reqs t₂ + 1) = M at hM
      rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
      · obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ (left_total hps) ρ sep
        have run := H ch' htot' ρ sep hcp
        change mrun _ (.let₂ (opDerivation htrg a.derivation) (t₁.derivation F₁)) ρ =
          mrun _ (.let₁ (.op (f := g') a'.derivation) (t₂.derivation F₂)) ρ at run
        rw [ControlTreeProofs.mrun_pair h₁.1, ReplyQueryProofs.mrun_request h₂.1] at run
        obtain ⟨hg, hx⟩ := heads run
        subst hg
        have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
        subst ha
        exact goal_symm (req_pair c g a htrg t₂ t₁ F₂ F₁
          (ihM (reqs t₂ + reqs t₁) (by omega) (c.pair g a htrg)
            (ControlSubstProofs.treeSubst t₂ (etaSub _) (etaSub_ok (pe := pe) htrg))
            (ControlSubstProofs.fillSubst t₂ (etaSub _) (etaSub_ok (pe := pe) htrg) F₂) t₁ F₁
            (by rw [size_subst]; omega) (by rw [reqs_subst])))
          hc hd h₁ h₂ r₁ r₂ H
      · exact fill_abort c (DeadReplyProofs.dead_collapse hdead
          ((ControlTree.pair g a htrg t₁).derivation F₁) ((ControlTree.req g' a' t₂).derivation F₂))
    | pair g' a' htrg' t₂ =>
      intro hc hd h₁ h₂ r₁ r₂ H
      change size t₁ + size t₂ = N at hN
      change reqs t₁ + 1 + (reqs t₂ + 1) = M at hM
      rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
      · obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ (left_total hps) ρ sep
        have run := H ch' htot' ρ sep hcp
        change mrun _ (.let₂ (opDerivation htrg a.derivation) (t₁.derivation F₁)) ρ =
          mrun _ (.let₂ (opDerivation htrg' a'.derivation) (t₂.derivation F₂)) ρ at run
        rw [ControlTreeProofs.mrun_pair h₁.1, ControlTreeProofs.mrun_pair h₂.1] at run
        obtain ⟨hg, hx⟩ := heads run
        subst hg
        have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
        subst ha
        have hAB := htrg.symm.trans htrg'
        cases hAB
        exact pair_pair c g a htrg t₁ t₂ F₁ F₂
          (ihM (reqs t₁ + reqs t₂) (by omega) (c.pair g a htrg) t₁ F₁ t₂ F₂ hN rfl)
          hc hd h₁ h₂ r₁ r₂ H
      · exact fill_abort c (DeadReplyProofs.dead_collapse hdead
          ((ControlTree.pair g a htrg t₁).derivation F₁) ((ControlTree.pair g' a' htrg' t₂).derivation F₂))
    | sum g' a' htrg' l₂ r₂ =>
      intro hc hd h₁ h₂ o₁ o₂ H
      rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
      · obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ (left_total hps) ρ sep
        have run := H ch' htot' ρ sep hcp
        change mrun _ (.let₂ (opDerivation htrg a.derivation) (t₁.derivation F₁)) ρ =
          mrun _ (.case (opDerivation htrg' a'.derivation) (l₂.derivation F₂.1) (r₂.derivation F₂.2))
            ρ at run
        rw [ControlTreeProofs.mrun_pair h₁.1, ControlTreeProofs.mrun_sum h₂.1] at run
        obtain ⟨hg, -⟩ := heads run
        subst hg
        cases htrg.symm.trans htrg'
      · exact fill_abort c (DeadReplyProofs.dead_collapse hdead
          ((ControlTree.pair g a htrg t₁).derivation F₁) ((ControlTree.sum g' a' htrg' l₂ r₂).derivation F₂))
  | sum g a htrg l₁ r₁ =>
    cases S₂ with
    | leaf => exact goal_symm (leaf_sum hps c F₂ g a htrg l₁ r₁ F₁)
    | node f arg htrg₂ l r =>
      intro hc hd h₁ h₂ o₁ o₂ H
      have k2 := keysOK_of_size _ c.path (c.kn_keys) (c.kn_shape) h₂ s2
      change size l₁ + size r₁ + 1 + (size l + size r + 1) = N at hN
      refine goal_symm (node_case c f arg htrg₂ l r F₂ (.sum g a htrg l₁ r₁) F₁ k2.2.1 ?_ ?_)
        hc hd h₁ h₂ o₁ o₂ H
      · exact ihN _ (by rw [size_rename]; change size l + (size l₁ + size r₁ + 1) < N; omega)
          _ _ _ _ _ _ rfl rfl
      · exact ihN _ (by rw [size_rename]; change size r + (size l₁ + size r₁ + 1) < N; omega)
          _ _ _ _ _ _ rfl rfl
    | req g' a' t₂ =>
      intro hc hd h₁ h₂ o₁ o₂ H
      change size l₁ + size r₁ + 1 + size t₂ = N at hN
      rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
      · obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ (left_total hps) ρ sep
        have run := H ch' htot' ρ sep hcp
        change mrun _ (.case (opDerivation htrg a.derivation) (l₁.derivation F₁.1) (r₁.derivation F₁.2))
            ρ = mrun _ (.let₁ (.op (f := g') a'.derivation) (t₂.derivation F₂)) ρ at run
        rw [ControlTreeProofs.mrun_sum h₁.1, ReplyQueryProofs.mrun_request h₂.1] at run
        obtain ⟨hg, hx⟩ := heads run
        subst hg
        have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
        subst ha
        exact goal_symm (req_sum c g a htrg t₂ l₁ r₁ F₂ F₁
          (ihN _ (by rw [size_subst]; omega) _ _ _ _ _ _ rfl rfl)
          (ihN _ (by rw [size_subst]; omega) _ _ _ _ _ _ rfl rfl)) hc hd h₁ h₂ o₁ o₂ H
      · exact fill_abort c (DeadReplyProofs.dead_collapse hdead
          ((ControlTree.sum g a htrg l₁ r₁).derivation F₁) ((ControlTree.req g' a' t₂).derivation F₂))
    | pair g' a' htrg' t₂ =>
      intro hc hd h₁ h₂ o₁ o₂ H
      rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
      · obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ (left_total hps) ρ sep
        have run := H ch' htot' ρ sep hcp
        change mrun _ (.case (opDerivation htrg a.derivation) (l₁.derivation F₁.1) (r₁.derivation F₁.2))
            ρ = mrun _ (.let₂ (opDerivation htrg' a'.derivation) (t₂.derivation F₂)) ρ at run
        rw [ControlTreeProofs.mrun_sum h₁.1, ControlTreeProofs.mrun_pair h₂.1] at run
        obtain ⟨hg, -⟩ := heads run
        subst hg
        cases htrg.symm.trans htrg'
      · exact fill_abort c (DeadReplyProofs.dead_collapse hdead
          ((ControlTree.sum g a htrg l₁ r₁).derivation F₁) ((ControlTree.pair g' a' htrg' t₂).derivation F₂))
    | sum g' a' htrg' l₂ r₂ =>
      intro hc hd h₁ h₂ o₁ o₂ H
      change size l₁ + size r₁ + 1 + (size l₂ + size r₂ + 1) = N at hN
      rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
      · obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ (left_total hps) ρ sep
        have run := H ch' htot' ρ sep hcp
        change mrun _ (.case (opDerivation htrg a.derivation) (l₁.derivation F₁.1) (r₁.derivation F₁.2))
            ρ = mrun _ (.case (opDerivation htrg' a'.derivation) (l₂.derivation F₂.1)
              (r₂.derivation F₂.2)) ρ at run
        rw [ControlTreeProofs.mrun_sum h₁.1, ControlTreeProofs.mrun_sum h₂.1] at run
        obtain ⟨hg, hx⟩ := heads run
        subst hg
        have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
        subst ha
        have hAB := htrg.symm.trans htrg'
        cases hAB
        exact sum_sum c g a htrg l₁ l₂ r₁ r₂ F₁ F₂
          (ihN _ (by omega) _ _ _ _ _ _ rfl rfl) (ihN _ (by omega) _ _ _ _ _ _ rfl rfl)
          hc hd h₁ h₂ o₁ o₂ H
      · exact fill_abort c (DeadReplyProofs.dead_collapse hdead
          ((ControlTree.sum g a htrg l₁ r₁).derivation F₁) ((ControlTree.sum g' a' htrg' l₂ r₂).derivation F₂))

/-- **Rank-free completeness for request/test/return trees of any depth.**
Two independently given programs, with arbitrary finite interleavings of
fixed pure case tests and effectful requests, ending in returns, are validly
equal only if natively equal. -/
theorem ctl_iff (hps : PureSum (α := α) (Φ := Φ) pe) (X Y : ControlTree Φ Δ) (F : X.Fill C)
    (G : Y.Fill C) (hX : X.OpsOK pe) (hY : Y.OpsOK pe) (rX : ControlTree.RetOK pe X F) (rY : ControlTree.RetOK pe Y G) :
    AbortEquiv pe Γ₀ Δ (X.term F) (Y.term G) C ↔ ValidAt pe (X.derivation F) (Y.derivation G) :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h =>
    main hps _ _ PCtx.root X F Y G rfl rfl trivial trivial hX hY rX rY
      (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Main

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ClosureProofs
