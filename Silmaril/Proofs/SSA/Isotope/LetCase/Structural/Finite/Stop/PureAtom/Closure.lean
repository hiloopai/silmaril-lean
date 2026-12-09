module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DeepRecall
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Subst
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeClosure.Disp
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeClosure.Runs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Defs

/-! # Reflection under a typed path closure

A path closure `c : PCtx Φ Δ C Γ` is the enclosing program from the root
context `Δ` down to a hole at `Γ`:
- case steps, each keeping its other branch, typed;
- request steps, each keeping the reply binder;
- pair request steps, each keeping the two component binders;
- sum request steps into one branch, each keeping the reply payload binder
  and the other branch, typed. No key is pinned: the reply is an effectful
  observation, so `c.kn` is only weakened;
- shape steps (`shapeS`): a request followed by a dispatch on the reply's
  outer shape (`Shape.disp`), into the branch at one chosen shape `s`,
  keeping every other branch. The path gets one binder per fresh atom of
  `s`, and `c.kn` is weakened past them.
Its path `c.path` records the pinned keys, and `c.kn` their known values
(`inl`/`inr` of the payload slot), synchronized with the path.

- `fill_equiv`, `fill_abort`: filling is a congruence.
- `read`: under a closure with distinct pins, a subtree is natively its
  reading through the closure's known keys. So whole-program pruning of a
  subtree at the pins of its path is native.
- `desc`: whole-program run equality descends to the hole, under every
  admissible choice compatible with the path.

At a shape step, congruence is dispatch congruence; descent cancels the
request at the shape's value (`shape_runs`: `shape_cancel` and
`disp_reify`); reading carries each pin through the request and dispatch
(`shape_read`: `termHP_bsubst` and `disp_bsubst`, then `known_subst`, which
replaces a known key by its value under any context term via a one-node
tree read through the closure). `shape_step` exchanges two dispatches one
shape at a time under shape steps, and `shape_goal` aligns the two requests
from runs and applies it.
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
open ControlNormalProofs (rnd rndF termP termQ termP_nil termP_termQ termQ_rnd shape_lift termHP
  termHP_bsubst termHP_typed termP_self termP_shadow)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}

section ShapeStep

/-! ### Shape steps

A shape step records one chosen outer shape `s` of a request's reply. The
request continues with a dispatch (`Shape.disp`) on the reply; the hole is
the chosen shape's branch, and every other branch is kept unchanged. -/

open Classical in
/-- Replace one shape's continuation. -/
@[expose] noncomputable def upd {R : Ty α} {F : Shape R → Type} (K : (s : Shape R) → F s)
    (s : Shape R) (t : F s) : (s' : Shape R) → F s' :=
  fun s' => if h : s = s' then h ▸ t else K s'

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem upd_self {R : Ty α} {F : Shape R → Type} (K : (s : Shape R) → F s) (s : Shape R) (t : F s) :
    upd K s t s = t := by
  simp [upd]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem upd_ne {R : Ty α} {F : Shape R → Type} (K : (s : Shape R) → F s) {s s' : Shape R}
    (t : F s) (h : s ≠ s') : upd K s t s' = K s' := by
  simp [upd, h]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem upd_cases {R : Ty α} {F : Shape R → Type} {M : (s : Shape R) → F s → Prop}
    {K : (s : Shape R) → F s} {s : Shape R} {t : F s} (h₀ : M s t) (h₁ : ∀ s', s ≠ s' → M s' (K s')) :
    ∀ s', M s' (upd K s t s') := by
  intro s'
  by_cases h : s = s'
  · subst h
    rw [upd_self]
    exact h₀
  · rw [upd_ne K t h]
    exact h₁ s' h

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem upd_cases₂ {R : Ty α} {F : Shape R → Type} {M : (s : Shape R) → F s → F s → Prop}
    {K : (s : Shape R) → F s} {s : Shape R} {t u : F s} (h₀ : M s t u)
    (h₁ : ∀ s', s ≠ s' → M s' (K s') (K s')) : ∀ s', M s' (upd K s t s') (upd K s u s') := by
  intro s'
  by_cases h : s = s'
  · subst h
    rw [upd_self, upd_self]
    exact h₀
  · rw [upd_ne K t h, upd_ne K u h]
    exact h₁ s' h

/-- A dispatch with one branch updated is typed. -/
theorem upd_typed {n : Nat} {Γ : BoundCtx (Ty α) n} {R : Ty α}
    {K : (s : Shape R) → Tm Empty Φ (s.extend Γ).1} (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C)
    (s : Shape R) {t : Tm Empty Φ (s.extend Γ).1} (ht : HasType Φ Γ₀ (s.extend Γ).2 t C) :
    HasType Φ Γ₀ (Γ.snoc R) (Shape.disp R Γ (upd K s t)) C :=
  ShapeDispProofs.disp_typed R
    (upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend Γ).2 x C) ht (fun s' _ => dK s'))

/-- A derivation of the updated dispatch. -/
@[expose] noncomputable def dispD {n : Nat} {Γ : BoundCtx (Ty α) n} {R : Ty α}
    (K : (s : Shape R) → Tm Empty Φ (s.extend Γ).1) (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C)
    (s : Shape R) {t : Tm Empty Φ (s.extend Γ).1} (e : Derivation Φ Γ₀ (s.extend Γ).2 t C) :
    Derivation Φ Γ₀ (Γ.snoc R) (Shape.disp R Γ (upd K s t)) C :=
  Classical.choice (Derivation.ofHasType (upd_typed dK s e.toHasType))

/-- The path through a shape's fresh atom slots: one binder per atom, no pin. -/
@[expose] def shPath : {R : Ty α} → (s : Shape R) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    TreePath Φ Γ → TreePath Φ (s.extend Γ).2
  | _, .atom a, _, _, P => P.req (.base a)
  | _, .unit, _, _, P => P
  | _, .pair s₁ s₂, _, _, P => shPath s₁ (shPath s₂ P)
  | _, .inl s, _, _, P => shPath s P
  | _, .inr s, _, _, P => shPath s P

/-- Known keys carried along a renaming. -/
@[expose] def liftW {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') (Kn : List (Query Φ Γ × Tm Empty Φ n)) :
    List (Query Φ Γ' × Tm Empty Φ m) :=
  Kn.map fun p => (p.1.rename W, p.2.rename W.toFun)

omit [HasEff Φ ε] in
theorem symbol_rename_id {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (v : Symbol Γ A) :
    v.rename (BoundCtx.Renaming.id Γ) = v := by
  induction v with
  | var => rfl
  | unit => rfl
  | pair a b iha ihb => simp only [Symbol.rename, iha, ihb]
  | inl a ih => simp only [Symbol.rename, ih]
  | inr a ih => simp only [Symbol.rename, ih]

omit [HasEff Φ ε] in
theorem shPath_keys : {R : Ty α} → (s : Shape R) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (P : TreePath Φ Γ) → (shPath s P).keys = P.keys.map (Query.rename (s.weaken Γ))
  | _, .atom _, _, _, _ => rfl
  | _, .unit, _, _, P => by
    change P.keys = P.keys.map (Query.rename (BoundCtx.Renaming.id _))
    conv => lhs; rw [← List.map_id P.keys]
    refine List.map_congr_left (fun q _ => ?_)
    change q = ⟨q.op, q.arg.rename _⟩
    rw [symbol_rename_id]
  | _, .pair s₁ s₂, _, _, P => by
    change (shPath s₁ (shPath s₂ P)).keys = _
    rw [shPath_keys s₁, shPath_keys s₂, List.map_map]
    refine List.map_congr_left (fun q _ => ?_)
    exact TestBasisProofs.query_rename_comp _ _ q
  | _, .inl s, _, _, P => shPath_keys s P
  | _, .inr s, _, _, P => shPath_keys s P

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem cpull_id {n : Nat} {Γ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Φ) Γ) :
    MixedProofs.cpullEnv (BoundCtx.Renaming.id Γ) ρ = ρ :=
  funext fun _ => cast_eq _ _

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem cpull_succ {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α} (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) :
    MixedProofs.cpullEnv (BoundCtx.Renaming.succ Γ X) ρ = tail ρ :=
  funext fun _ => cast_eq _ _

/-- A shape path is compatible exactly where the path below it is, at the
environment read back through the shape. -/
theorem compat_shPath {ch : Choice α Φ} : {R : Ty α} → (s : Shape R) → {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) → (ρ : BoundEnv (CVal α Φ) (s.extend Γ).2) →
      compat pe (shPath s P) ch ρ → compat pe P ch (MixedProofs.cpullEnv (s.weaken Γ) ρ)
  | _, .atom _, _, _, P, ρ, h => by
    change compat pe P ch (MixedProofs.cpullEnv (BoundCtx.Renaming.succ _ _) ρ)
    rw [cpull_succ]
    exact h
  | _, .unit, _, _, P, ρ, h => by
    change compat pe P ch (MixedProofs.cpullEnv (BoundCtx.Renaming.id _) ρ)
    rw [cpull_id]
    exact h
  | _, .pair s₁ s₂, _, Γ, P, ρ, h => by
    have := compat_shPath s₂ P _ (compat_shPath s₁ (shPath s₂ P) ρ h)
    change compat pe P ch (MixedProofs.cpullEnv ((s₂.weaken Γ).comp (s₁.weaken _)) ρ)
    rw [SpineAlignProofs.cpull_comp]
    exact this
  | _, .inl s, _, _, P, ρ, h => compat_shPath s P ρ h
  | _, .inr s, _, _, P, ρ, h => compat_shPath s P ρ h

omit [HasEff Φ ε] in
theorem distinct_shPath : {R : Ty α} → (s : Shape R) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (P : TreePath Φ Γ) → Distinct (shPath s P) → Distinct P
  | _, .atom _, _, _, _, h => h
  | _, .unit, _, _, _, h => h
  | _, .pair s₁ s₂, _, _, P, h => distinct_shPath s₂ P (distinct_shPath s₁ _ h)
  | _, .inl s, _, _, P, h => distinct_shPath s P h
  | _, .inr s, _, _, P, h => distinct_shPath s P h

omit [HasEff Φ ε] in
theorem liftW_keys {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') (Kn : List (Query Φ Γ × Tm Empty Φ n)) :
    (liftW W Kn).map Prod.fst = (Kn.map Prod.fst).map (Query.rename W) := by
  simp only [liftW, List.map_map]
  rfl

omit [HasEff Φ ε] in
theorem liftW_typed {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : TypedK Kn) :
    TypedK (liftW W Kn) := by
  intro p hp
  simp only [liftW, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  exact (hK p₀ hp₀).rename W

omit [HasEff Φ ε] in
theorem liftW_shape {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : ShapeK Kn) :
    ShapeK (liftW W Kn) := by
  intro p hp
  simp only [liftW, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  obtain ⟨A', B', j, ht, hv⟩ := hK p₀ hp₀
  refine ⟨A', B', W.toFun j, ht, ?_⟩
  rcases hv with ⟨hv, hj⟩ | ⟨hv, hj⟩
  · exact .inl ⟨by rw [hv]; rfl, (W.typed j).trans hj⟩
  · exact .inr ⟨by rw [hv]; rfl, (W.typed j).trans hj⟩

theorem liftW_pure {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') {Kn : List (Query Φ Γ × Tm Empty Φ n)}
    (hK : ∀ p ∈ Kn, IsPure pe p.1.op) : ∀ p ∈ liftW W Kn, IsPure pe p.1.op := by
  intro p hp
  simp only [liftW, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  exact hK p₀ hp₀

theorem liftK_pure {n : Nat} {Γ : BoundCtx (Ty α) n} (X : Ty α) {Kn : List (Query Φ Γ × Tm Empty Φ n)}
    (hK : ∀ p ∈ Kn, IsPure pe p.1.op) : ∀ p ∈ liftK X Kn, IsPure pe p.1.op := by
  intro p hp
  simp only [liftK, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  exact hK p₀ hp₀

omit [HasEff Φ ε] in
theorem lookupK_skip {n : Nat} {Γ : BoundCtx (Ty α) n} :
    (L M : List (Query Φ Γ × Tm Empty Φ n)) → {k : Query Φ Γ} → k ∉ L.map Prod.fst →
      lookupK (L ++ M) k = lookupK M k
  | [], _, _, _ => rfl
  | p :: L, M, k, h => by
    have hp : p.1 ≠ k := fun e => h (by rw [← e]; exact List.mem_cons_self ..)
    simp only [List.cons_append, lookupK, hp, ↓reduceIte]
    exact lookupK_skip L M (fun hm => h (List.mem_cons_of_mem _ hm))

/-- **Shape cancellation for a dispatch.** Equal runs of a request followed by
two dispatches, read back through a shape, give equal runs of the two
dispatches' branches at that shape: the pending request is cancelled at the
shape's value (`shape_cancel`) and each opening is reified (`disp_reify`). -/
theorem shape_runs {ch : Choice α Φ} (htot : ChoiceTotal pe ch) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {g : Φ} (hg : ¬ IsPure pe g) (a : Symbol Γ (instrSrc (τ := Ty α) g)) {D : Ty α}
    {k₁ k₂ : (s : Shape (instrTrg (τ := Ty α) g)) → Tm Empty Φ (s.extend Γ).1}
    (hk₁ : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k₁ s) D) (hk₂ : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k₂ s) D)
    (d₁ : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) (Shape.disp _ Γ k₁) D)
    (d₂ : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) (Shape.disp _ Γ k₂) D)
    (s : Shape (instrTrg (τ := Ty α) g)) {x₁ x₂ : Tm Empty Φ (s.extend Γ).1}
    (e₁ : Derivation Φ Γ₀ (s.extend Γ).2 x₁ D) (e₂ : Derivation Φ Γ₀ (s.extend Γ).2 x₂ D)
    (hx₁ : k₁ s = x₁) (hx₂ : k₂ s = x₂) (ρ : BoundEnv (CVal α Φ) (s.extend Γ).2) (sep : Separated ρ)
    (h : mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) d₁) (MixedProofs.cpullEnv (s.weaken Γ) ρ) =
      mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) d₂) (MixedProofs.cpullEnv (s.weaken Γ) ρ)) :
    mrun (choiceModel pe ch) e₁ ρ = mrun (choiceModel pe ch) e₂ ρ := by
  subst hx₁ hx₂
  let o₁ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp _ Γ k₁)) D :=
    Classical.choice (Derivation.ofHasType (s.open_typed d₁.toHasType))
  let o₂ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp _ Γ k₂)) D :=
    Classical.choice (Derivation.ofHasType (s.open_typed d₂.toHasType))
  have mid := ShapeReplyProofs.shape_cancel htot hg a d₁ d₂ s o₁ o₂ ρ sep h
  exact (ReplyQueryProofs.choiceRuns_of_abortEquiv e₁ o₁
      (.equiv (ShapeDispProofs.disp_reify _ hk₁ s).symm) ch htot ρ sep).trans
    (mid.trans (ReplyQueryProofs.choiceRuns_of_abortEquiv o₂ e₂
      (.equiv (ShapeDispProofs.disp_reify _ hk₂ s)) ch htot ρ sep))

end ShapeStep

section SumEta

/-- Inspecting a whole sum reply on its `inl` branch: the reply slot becomes
`inl x`. -/
@[expose] def inlSub (n : Nat) : Fin (n + 1) → Tm Empty Φ (n + 1) :=
  Fin.cases (.inl (.bv 0)) (fun i => .bv i.succ)

/-- The `inr` branch: the reply slot becomes `inr y`. -/
@[expose] def inrSub (n : Nat) : Fin (n + 1) → Tm Empty Φ (n + 1) :=
  Fin.cases (.inr (.bv 0)) (fun i => .bv i.succ)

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

end SumEta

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
  /-- One chosen outer shape `s` of a request's reply. The request is followed
  by a dispatch on the reply; the hole is the branch at `s`, and `K` gives the
  other branches, kept unchanged. -/
  | shapeS {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (g : Φ)
      (a : Symbol Γ (instrSrc (τ := Ty α) g)) (s : Shape (instrTrg (τ := Ty α) g))
      (K : (s' : Shape (instrTrg (τ := Ty α) g)) → Tm Empty Φ (s'.extend Γ).1)
      (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C) : PCtx Φ Δ C (s.extend Γ).2

namespace PCtx

/-- The whole program with `t` in the hole. -/
@[expose] noncomputable def fill : {n : Nat} → {Γ : BoundCtx (Ty α) n} → PCtx Φ Δ C Γ → Tm Empty Φ n → Tm Empty Φ d
  | _, _, .root, t => t
  | _, _, .left c f arg _ R _, t => c.fill (.case (.op f arg.term) t R)
  | _, _, .right c f arg _ L _, t => c.fill (.case (.op f arg.term) L t)
  | _, _, .req c g a, t => c.fill (.let₁ (.op g a.term) t)
  | _, _, .pair c g a _, t => c.fill (.let₂ (.op g a.term) t)
  | _, _, .sumL c g a _ R _, t => c.fill (.case (.op g a.term) t R)
  | _, _, .sumR c g a _ L _, t => c.fill (.case (.op g a.term) L t)
  | _, _, .shapeS (Γ := Γ) c g a s K _, t =>
      c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ (upd K s t)))

@[expose] noncomputable def fillD : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) → {t : Tm Empty Φ n} →
    Derivation Φ Γ₀ Γ t C → Derivation Φ Γ₀ Δ (c.fill t) C
  | _, _, .root, _, e => e
  | _, _, .left c _ arg htrg _ dR, _, e => c.fillD (.case (opDerivation htrg arg.derivation) e dR)
  | _, _, .right c _ arg htrg _ dL, _, e => c.fillD (.case (opDerivation htrg arg.derivation) dL e)
  | _, _, .req c g a, _, e => c.fillD (.let₁ (.op (f := g) a.derivation) e)
  | _, _, .pair c _ a htrg, _, e => c.fillD (.let₂ (opDerivation htrg a.derivation) e)
  | _, _, .sumL c _ a htrg _ dR, _, e => c.fillD (.case (opDerivation htrg a.derivation) e dR)
  | _, _, .sumR c _ a htrg _ dL, _, e => c.fillD (.case (opDerivation htrg a.derivation) dL e)
  | _, _, .shapeS c g a s K dK, _, e => c.fillD (.let₁ (.op (f := g) a.derivation) (dispD K dK s e))

/-- The pinned keys of the closure. -/
@[expose] def path : {n : Nat} → {Γ : BoundCtx (Ty α) n} → PCtx Φ Δ C Γ → TreePath Φ Γ
  | _, _, .root => .root
  | _, _, .left c f arg htrg _ _ => c.path.left f arg htrg
  | _, _, .right c f arg htrg _ _ => c.path.right f arg htrg
  | _, _, .req c g _ => c.path.req (instrTrg (τ := Ty α) g)
  | _, _, .pair c _ _ (A := A) (B := B) _ => (c.path.req A).req B
  | _, _, .sumL c _ _ (A := A) _ _ _ => c.path.req A
  | _, _, .sumR c _ _ (B := B) _ _ _ => c.path.req B
  | _, _, .shapeS c _ _ s _ _ => shPath s c.path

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
  | _, _, .shapeS (Γ := Γ) c _ _ s _ _ => liftW (s.weaken Γ) c.kn

/-- Case keys are declared pure and requests are effectful. -/
@[expose] def OK (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → PCtx Φ Δ C Γ → Prop
  | _, _, .root => True
  | _, _, .left c f _ _ _ _ => IsPure pe f ∧ c.OK pe
  | _, _, .right c f _ _ _ _ => IsPure pe f ∧ c.OK pe
  | _, _, .req c g _ => ¬ IsPure pe g ∧ c.OK pe
  | _, _, .pair c g _ _ => ¬ IsPure pe g ∧ c.OK pe
  | _, _, .sumL c g _ _ _ _ => ¬ IsPure pe g ∧ c.OK pe
  | _, _, .sumR c g _ _ _ _ => ¬ IsPure pe g ∧ c.OK pe
  | _, _, .shapeS c g _ _ _ _ => ¬ IsPure pe g ∧ c.OK pe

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
  | _, _, .shapeS c _ _ s _ _ => by
    change (liftW _ c.kn).map Prod.fst = (shPath s c.path).keys
    rw [liftW_keys, kn_keys c, shPath_keys]

omit [HasEff Φ ε] in
theorem kn_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) → TypedK c.kn
  | _, _, .root => fun _ h => by cases h
  | _, _, .left c _ arg htrg _ _ => known_left_typed htrg arg (kn_typed c)
  | _, _, .right c _ arg htrg _ _ => known_right_typed htrg arg (kn_typed c)
  | _, _, .req c _ _ => liftK_typed _ (kn_typed c)
  | _, _, .pair c _ _ _ => liftK_typed _ (liftK_typed _ (kn_typed c))
  | _, _, .sumL c _ _ _ _ _ => liftK_typed _ (kn_typed c)
  | _, _, .sumR c _ _ _ _ _ => liftK_typed _ (kn_typed c)
  | _, _, .shapeS c _ _ _ _ _ => liftW_typed _ (kn_typed c)

omit [HasEff Φ ε] in
theorem kn_shape : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) → ShapeK c.kn
  | _, _, .root => fun _ h => by cases h
  | _, _, .left c _ arg htrg _ _ => shape_left htrg arg (kn_shape c)
  | _, _, .right c _ arg htrg _ _ => shape_right htrg arg (kn_shape c)
  | _, _, .req c _ _ => shape_lift _ (kn_shape c)
  | _, _, .pair c _ _ _ => shape_lift _ (shape_lift _ (kn_shape c))
  | _, _, .sumL c _ _ _ _ _ => shape_lift _ (kn_shape c)
  | _, _, .sumR c _ _ _ _ _ => shape_lift _ (kn_shape c)
  | _, _, .shapeS c _ _ _ _ _ => liftW_shape _ (kn_shape c)

/-- Pinned keys are declared pure. -/
theorem kn_pure : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : PCtx Φ Δ C Γ) → c.OK pe →
    ∀ p ∈ c.kn, IsPure pe p.1.op
  | _, _, .root, _ => fun _ h => by cases h
  | _, _, .left c _ _ _ _ _, hc => fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact liftK_pure _ (kn_pure c hc.2) p hp
    · rw [List.mem_singleton] at hp
      subst hp
      exact hc.1
  | _, _, .right c _ _ _ _ _, hc => fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact liftK_pure _ (kn_pure c hc.2) p hp
    · rw [List.mem_singleton] at hp
      subst hp
      exact hc.1
  | _, _, .req c _ _, hc => liftK_pure _ (kn_pure c hc.2)
  | _, _, .pair c _ _ _, hc => liftK_pure _ (liftK_pure _ (kn_pure c hc.2))
  | _, _, .sumL c _ _ _ _ _, hc => liftK_pure _ (kn_pure c hc.2)
  | _, _, .sumR c _ _ _ _ _, hc => liftK_pure _ (kn_pure c hc.2)
  | _, _, .shapeS c _ _ _ _ _, hc => liftW_pure _ (kn_pure c hc.2)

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
  | _, _, .shapeS (Γ := Γ) c g a _ _ dK, _, _, h =>
    fill_equiv c (Equiv.let₁ (.refl (ControlLeavesProofs.reqTyped g a))
      (ShapeDispProofs.disp_congr_equiv _
        (upd_cases₂ (M := fun s' x y => Equiv pe Γ₀ (s'.extend Γ).2 x y C) h
          (fun s' _ => .refl (dK s')))))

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
  | _, _, .shapeS (Γ := Γ) c _ a _ _ dK, _, _, h =>
    fill_abort c (ReplyQueryProofs.request_congr a (ShapeDispProofs.disp_congr _
      (upd_cases₂ (M := fun s' x y => AbortEquiv pe Γ₀ (s'.extend Γ).2 x y C) h
        (fun s' _ => Refinement.refl (dK s')))))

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
  | _, _, .shapeS (Γ := Γ) c g a s K dK, hc, _, _, e₁, e₂, H, ch, htot, ρ, sep, hcp =>
    shape_runs htot hc.1 a
      (upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend Γ).2 x C) e₁.toHasType (fun s' _ => dK s'))
      (upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend Γ).2 x C) e₂.toHasType (fun s' _ => dK s'))
      (dispD K dK s e₁) (dispD K dK s e₂) s e₁ e₂ (upd_self K s _) (upd_self K s _) ρ sep
      (desc c hc.2 (.let₁ (.op (f := g) a.derivation) (dispD K dK s e₁))
        (.let₁ (.op (f := g) a.derivation) (dispD K dK s e₂)) H ch htot _
        (MixedProofs.separated_pull _ (Shape.weaken_injective s Γ) sep) (compat_shPath s c.path ρ hcp))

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

/-- **One known key, under any context term.** If the closure's reading is
native, a known key may be replaced by its known value anywhere: the key
`k` is bound by `letBeta`, inspected by sum-reply eta, read through the
closure as a one-node tree, and the known injection reduces by `caseBeta`.
-/
theorem known_subst {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ)
    (hr : ∀ (T : ControlTree Φ Γ) (F : T.Fill C),
      Equiv pe Γ₀ Δ (c.fill (T.term F)) (c.fill (termP T F c.kn)) C)
    {k : Query Φ Γ} {v : Tm Empty Φ n} (hk : lookupK c.kn k = some v) (hpure : IsPure pe k.op)
    {Z : Tm Empty Φ (n + 1)} (hZ : HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) k.op)) Z C) :
    Equiv pe Γ₀ Δ (c.fill (Z.instantiate (keyTerm k))) (c.fill (Z.instantiate v)) C := by
  obtain ⟨A, B, j, htrg, hv⟩ := c.kn_shape _ (lookupK_mem hk)
  have ho : HasType Φ Γ₀ Γ (keyTerm k) (instrTrg (τ := Ty α) k.op) :=
    (Derivation.op (f := k.op) k.arg.derivation : Derivation Φ Γ₀ Γ _ _).toHasType
  have E1 : Equiv pe Γ₀ Γ (Z.instantiate (keyTerm k)) (.let₁ (keyTerm k) Z) C :=
    (Equiv.letBeta (.op hpure (Bool.BoolProofs.symbol_pure k.arg)) ho hZ).symm
  have E2 := sum_eta (pe := pe) k.op k.arg htrg hZ
  have hZ' := hZ
  rw [htrg] at hZ'
  have tl : HasType Φ Γ₀ (Γ.snoc A) (Z.bsubst (inlSub n)) C :=
    hZ'.bsubst (fun i => by
      cases i using Fin.cases with
      | zero => exact .inl .bv
      | succ i => exact .bv)
  have tr : HasType Φ Γ₀ (Γ.snoc B) (Z.bsubst (inrSub n)) C :=
    hZ'.bsubst (fun i => by
      cases i using Fin.cases with
      | zero => exact .inr .bv
      | succ i => exact .bv)
  let S : ControlTree Φ Γ := .node k.op k.arg htrg .leaf .leaf
  let G : S.Fill C :=
    ((⟨0, Fin.elim0, _, Classical.choice (Derivation.ofHasType tl)⟩ : LeafFill Φ _ C),
      (⟨0, Fin.elim0, _, Classical.choice (Derivation.ofHasType tr)⟩ : LeafFill Φ _ C))
  have R := hr S G
  change Equiv pe Γ₀ Δ (c.fill (.case (.op k.op k.arg.term) (Z.bsubst (inlSub n)) (Z.bsubst (inrSub n))))
    (c.fill (.case (scrut c.kn ⟨k.op, k.arg⟩) (Z.bsubst (inlSub n)) (Z.bsubst (inrSub n)))) C at R
  have hs : scrut c.kn ⟨k.op, k.arg⟩ = v := by
    change (lookupK c.kn k).getD _ = v
    rw [hk]
    rfl
  rw [hs] at R
  refine (fill_equiv c (E1.trans E2)).trans (R.trans (fill_equiv c ?_))
  rcases hv with ⟨hv, hj⟩ | ⟨hv, hj⟩
  · subst hv
    have hb : HasType Φ Γ₀ Γ (.bv j : Tm Empty Φ n) A := hj ▸ .bv
    have heq : (Z.bsubst (inlSub n)).instantiate (.bv j) = Z.instantiate (.inl (.bv j)) := by
      unfold Tm.instantiate
      rw [Tm.bsubst_comp]
      exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) Z
    rw [← heq]
    exact (Equiv.caseBetaL hb tl tr).trans (Equiv.letBeta .bv hb tl)
  · subst hv
    have hb : HasType Φ Γ₀ Γ (.bv j : Tm Empty Φ n) B := hj ▸ .bv
    have heq : (Z.bsubst (inrSub n)).instantiate (.bv j) = Z.instantiate (.inr (.bv j)) := by
      unfold Tm.instantiate
      rw [Tm.bsubst_comp]
      exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) Z
    rw [← heq]
    exact (Equiv.caseBetaR hb tl tr).trans (Equiv.letBeta .bv hb tr)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem extendRen_fix : {R : Ty α} → (s : Shape R) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (ρ : BoundCtx.Renaming Γ Γ) → (∀ i, ρ.toFun i = i) → ∀ x, (s.extendRen ρ).toFun x = x
  | _, .atom _, _, _, ρ, h, x => by
    refine Fin.cases rfl (fun j => ?_) x
    change Fin.succ (ρ.toFun j) = j.succ
    rw [h]
  | _, .unit, _, _, _, h, x => h x
  | _, .pair s₁ s₂, _, _, ρ, h, x => extendRen_fix s₁ (s₂.extendRen ρ) (extendRen_fix s₂ ρ h) x
  | _, .inl s, _, _, ρ, h, x => extendRen_fix s ρ h x
  | _, .inr s, _, _, ρ, h, x => extendRen_fix s ρ h x

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem extSub_bv : {R : Ty α} → (s : Shape R) → {n : Nat} → (Γ : BoundCtx (Ty α) n) →
    ∀ x, ShapeDispProofs.extSub (Φ := Φ) s Γ Γ Tm.bv x = .bv x
  | _, .atom _, _, _, x => Fin.cases rfl (fun _ => rfl) x
  | _, .unit, _, _, _ => rfl
  | _, .pair s₁ s₂, _, Γ, x => by
    change ShapeDispProofs.extSub s₁ _ _ (ShapeDispProofs.extSub s₂ Γ Γ Tm.bv) x = _
    rw [show ShapeDispProofs.extSub (Φ := Φ) s₂ Γ Γ Tm.bv = Tm.bv from funext (extSub_bv s₂ Γ)]
    exact extSub_bv s₁ _ x
  | _, .inl s, _, Γ, x => extSub_bv s Γ x
  | _, .inr s, _, Γ, x => extSub_bv s Γ x

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Substituting for a fresh older slot cancels its weakening under a shape. -/
theorem extSub_succ {R : Ty α} (s : Shape R) {n : Nat} (Γ : BoundCtx (Ty α) n) (X : Ty α)
    (z : Tm Empty Φ n) (x : Fin (s.extend Γ).1) :
    ShapeDispProofs.extSub s (Γ.snoc X) Γ (Fin.cases z Tm.bv)
      ((s.extendRen (BoundCtx.Renaming.succ Γ X)).toFun x) = .bv x := by
  rw [ShapeDispProofs.extSub_extendRen s (BoundCtx.Renaming.succ Γ X) (BoundCtx.Renaming.id Γ)
    Tm.bv (Fin.cases z Tm.bv) (fun _ => rfl) x, extSub_bv]
  change Tm.bv ((s.extendRen (BoundCtx.Renaming.id Γ)).toFun x) = _
  rw [extendRen_fix s _ (fun _ => rfl)]

/-- **Pins through a shape step.** The closure's known keys, weakened past the
shape's fresh atoms, read the chosen branch natively, with every other branch
unchanged. One pin at a time: the branch is abstracted over the pinned key's
value (`termHP`), the request and dispatch are substituted through by
`disp_bsubst`, and `known_subst` replaces the key by its known value. -/
theorem shape_read {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (hc : c.OK pe)
    (hr : ∀ (T : ControlTree Φ Γ) (F : T.Fill C),
      Equiv pe Γ₀ Δ (c.fill (T.term F)) (c.fill (termP T F c.kn)) C)
    (g : Φ) (a : Symbol Γ (instrSrc (τ := Ty α) g)) (s : Shape (instrTrg (τ := Ty α) g))
    (K : (s' : Shape (instrTrg (τ := Ty α) g)) → Tm Empty Φ (s'.extend Γ).1)
    (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C) (T : ControlTree Φ (s.extend Γ).2)
    (F : T.Fill C) : ∀ L rest : List (Query Φ Γ × Tm Empty Φ n), L ++ rest = c.kn →
      Equiv pe Γ₀ Δ (c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ (upd K s (T.term F)))))
        (c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ (upd K s (termP T F (liftW (s.weaken Γ) L)))))) C := by
  intro L
  induction L using List.reverseRecOn with
  | nil =>
    intro _ _
    change Equiv pe Γ₀ Δ _ (c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ (upd K s (termP T F []))))) C
    rw [termP_nil]
    exact .refl (c.fillD (.let₁ (.op (f := g) a.derivation) (dispD K dK s (T.derivation F)))).toHasType
  | append_singleton L₀ p ih =>
    intro rest hL
    obtain ⟨k, v⟩ := p
    have ih' := ih ([(k, v)] ++ rest) (by rw [← hL, List.append_assoc])
    let w := s.weaken Γ
    have hlift : liftW w (L₀ ++ [(k, v)]) = liftW w L₀ ++ [(k.rename w, v.rename w.toFun)] := by
      simp only [liftW, List.map_append, List.map_cons, List.map_nil]
    rw [hlift]
    by_cases hmem : k ∈ L₀.map Prod.fst
    · rw [termP_shadow T F _ _ _ (by rw [liftW_keys]; exact List.mem_map_of_mem hmem)]
      exact ih'
    · have hk : lookupK c.kn k = some v := by
        rw [← hL, List.append_assoc, lookupK_skip _ _ hmem]
        simp [lookupK]
      refine ih'.trans ?_
      let Kt := instrTrg (τ := Ty α) k.op
      let W : BoundCtx.Renaming (s.extend Γ).2 (s.extend (Γ.snoc Kt)).2 :=
        s.extendRen (BoundCtx.Renaming.succ Γ Kt)
      let h0 : Fin (s.extend (Γ.snoc Kt)).1 := (s.weaken (Γ.snoc Kt)).toFun 0
      let k' := k.rename w
      let L' := liftW w L₀
      let H := termHP T F W h0 L' k'
      let K₁ : (s' : Shape (instrTrg (τ := Ty α) g)) → Tm Empty Φ (s'.extend (Γ.snoc Kt)).1 :=
        fun s' => (K s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ Kt)).toFun
      let Z : Tm Empty Φ (n + 1) :=
        .let₁ (.op g (a.rename (BoundCtx.Renaming.succ Γ Kt)).term)
          (Shape.disp _ (Γ.snoc Kt) (upd K₁ s H))
      have hZinst : ∀ z : Tm Empty Φ n, Z.instantiate z =
          .let₁ (.op g a.term) (Shape.disp _ Γ (upd K s (termP T F (L' ++ [(k', z.rename w.toFun)])))) := by
        intro z
        unfold Tm.instantiate
        change Tm.let₁ (Tm.op g (((a.rename (BoundCtx.Renaming.succ Γ Kt)).term : Tm Empty Φ _).bsubst
            (Fin.cases z Tm.bv))) ((Shape.disp _ (Γ.snoc Kt) (upd K₁ s H)).bsubst
              (Tm.upSub (Fin.cases z Tm.bv))) = _
        rw [ShapeDispProofs.disp_bsubst, Symbol.rename_term, Tm.bsubst_rename]
        congr 2
        · exact Tm.bsubst_id _
        · funext s'
          by_cases hs : s = s'
          · subst hs
            rw [upd_self, upd_self]
            rw [termHP_bsubst T F W h0 L' k' _ (fun i => extSub_succ s Γ Kt z i)]
            exact congrArg (fun x => termP T F (L' ++ [(k', x)]))
              (ShapeDispProofs.extSub_weaken s (Γ.snoc Kt) Γ (Fin.cases z Tm.bv) 0)
          · rw [upd_ne K₁ H hs, upd_ne K _ hs]
            change ((K s').rename _).bsubst _ = _
            rw [Tm.bsubst_rename]
            rw [show (fun i => ShapeDispProofs.extSub s' (Γ.snoc Kt) Γ (Fin.cases z Tm.bv)
              ((s'.extendRen (BoundCtx.Renaming.succ Γ Kt)).toFun i)) = Tm.bv from
                funext (extSub_succ s' Γ Kt z)]
            exact Tm.bsubst_id _
      have hZ : HasType Φ Γ₀ (Γ.snoc Kt) Z C := by
        refine .let₁ (ControlLeavesProofs.reqTyped g (a.rename (BoundCtx.Renaming.succ Γ Kt)))
          (ShapeDispProofs.disp_typed _ (upd_cases (M := fun s' x => HasType Φ Γ₀ (s'.extend _).2 x C)
            ?_ (fun s' _ => (dK s').rename (s'.extendRen (BoundCtx.Renaming.succ Γ Kt)))))
        have hL₀ : TypedK L₀ := fun p hp => c.kn_typed p (by
          rw [← hL]; exact List.mem_append_left _ (List.mem_append_left _ hp))
        exact termHP_typed T F W ((s.weaken (Γ.snoc Kt)).typed 0) (liftW_typed w hL₀)
      have E := known_subst c hr hk (c.kn_pure hc _ (lookupK_mem hk)) hZ
      rw [hZinst, hZinst] at E
      rw [termP_self T F L' [(k', (keyTerm k).rename w.toFun)] (by
        intro p hp
        rw [List.mem_singleton] at hp
        subst hp
        change Tm.rename _ (Tm.op k.op k.arg.term) = Tm.op k.op (k.arg.rename w).term
        rw [Symbol.rename_term]
        rfl)] at E
      exact E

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
  | _, _, .shapeS c g a s K dK, hc, hd, T, F =>
    shape_read c hc.2 (read c hc.2 (distinct_shPath s c.path hd)) g a s K dK T F c.kn [] (List.append_nil _)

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

section Shapes

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Every outer shape of a finite type, listed. -/
@[expose] def shapes : (R : Ty α) → List (Shape R)
  | .base a => [.atom a]
  | .unit => [.unit]
  | .empty => []
  | .coprod A B => (shapes A).map .inl ++ (shapes B).map .inr
  | .product A B => (shapes A).flatMap fun s₁ => (shapes B).map fun s₂ => .pair s₁ s₂

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem mem_shapes : {R : Ty α} → (s : Shape R) → s ∈ shapes R
  | _, .atom _ => List.mem_singleton_self _
  | _, .unit => List.mem_singleton_self _
  | _, .pair s₁ s₂ => List.mem_flatMap.mpr ⟨s₁, mem_shapes s₁, List.mem_map_of_mem (mem_shapes s₂)⟩
  | _, .inl s => List.mem_append_left _ (List.mem_map_of_mem (mem_shapes s))
  | _, .inr s => List.mem_append_right _ (List.mem_map_of_mem (mem_shapes s))

open Classical in
/-- The second family on the listed shapes, the first elsewhere. -/
@[expose] noncomputable def mix {R : Ty α} {F : Shape R → Type} (L : List (Shape R))
    (K₁ K₂ : (s : Shape R) → F s) : (s : Shape R) → F s :=
  fun s => if s ∈ L then K₂ s else K₁ s

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem mix_cons_ne {R : Ty α} {F : Shape R → Type} {L : List (Shape R)} {K₁ K₂ : (s : Shape R) → F s}
    {s s' : Shape R} (h : s' ≠ s) : mix (s :: L) K₁ K₂ s' = mix L K₁ K₂ s' := by
  unfold mix
  by_cases hm : s' ∈ L
  · have hm' : s' ∈ s :: L := List.mem_cons_of_mem _ hm
    simp only [hm, hm', ↓reduceIte]
  · have hm' : s' ∉ s :: L := by simp [h, hm]
    simp only [hm, hm', ↓reduceIte]

omit [HasEff Φ ε] in
theorem shPath_distinct : {R : Ty α} → (s : Shape R) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (P : TreePath Φ Γ) → Distinct P → Distinct (shPath s P)
  | _, .atom _, _, _, _, h => h
  | _, .unit, _, _, _, h => h
  | _, .pair s₁ s₂, _, _, P, h => shPath_distinct s₁ _ (shPath_distinct s₂ P h)
  | _, .inl s, _, _, P, h => shPath_distinct s P h
  | _, .inr s, _, _, P, h => shPath_distinct s P h

/-- **A shape request, compared shape by shape** (on terms). Two dispatches
after the same request are natively equal under the closure once, at every
reply shape `s`, the two branches are: the branches are exchanged one shape
at a time, each under the closure step `c.shapeS g a s K` that records `s`
and keeps every other branch `K` as it currently stands. The branch runs at
`s` come from the dispatch runs by `shape_runs`. -/
theorem shape_step_t {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (g : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g))
    (k₁ k₂ : (s : Shape (instrTrg (τ := Ty α) g)) → Tm Empty Φ (s.extend Γ).1)
    (e₁ : ∀ s, Derivation Φ Γ₀ (s.extend Γ).2 (k₁ s) C) (e₂ : ∀ s, Derivation Φ Γ₀ (s.extend Γ).2 (k₂ s) C)
    (IH : ∀ s K dK, (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) (s.extend Γ).2,
        Separated ρ → compat pe (shPath s c.path) ch ρ →
          mrun (choiceModel pe ch) (e₁ s) ρ = mrun (choiceModel pe ch) (e₂ s) ρ) →
      AbortEquiv pe Γ₀ Δ ((c.shapeS g a s K dK).fill (k₁ s)) ((c.shapeS g a s K dK).fill (k₂ s)) C)
    (hg : ¬ IsPure pe g)
    (d₁ : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) (Shape.disp _ Γ k₁) C)
    (d₂ : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) (Shape.disp _ Γ k₂) C)
    (H : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe c.path ch ρ →
        mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) d₁) ρ =
          mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) d₂) ρ) :
    AbortEquiv pe Γ₀ Δ (c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ k₁)))
      (c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ k₂))) C := by
  have hk₁ : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k₁ s) C := fun s => (e₁ s).toHasType
  have hk₂ : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k₂ s) C := fun s => (e₂ s).toHasType
  have child : ∀ s (ch : Choice α Φ), ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) (s.extend Γ).2,
      Separated ρ → compat pe (shPath s c.path) ch ρ →
        mrun (choiceModel pe ch) (e₁ s) ρ = mrun (choiceModel pe ch) (e₂ s) ρ := fun s ch htot ρ sep hcp =>
    shape_runs htot hg a hk₁ hk₂ d₁ d₂ s _ _ rfl rfl ρ sep
      (H ch htot _ (MixedProofs.separated_pull _ (Shape.weaken_injective s Γ) sep)
        (compat_shPath s c.path ρ hcp))
  have mixT : ∀ L, ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (mix L k₁ k₂ s) C := fun L s => by
    unfold mix
    split
    · exact hk₂ s
    · exact hk₁ s
  have whole : ∀ L, HasType Φ Γ₀ Δ (c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ (mix L k₁ k₂)))) C :=
    fun L => (c.fillD (.let₁ (.op (f := g) a.derivation)
      (Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed _ (mixT L)))))).toHasType
  have chain : ∀ L : List (Shape (instrTrg (τ := Ty α) g)),
      AbortEquiv pe Γ₀ Δ (c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ k₁)))
        (c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ (mix L k₁ k₂)))) C := by
    intro L
    induction L with
    | nil =>
      have e : mix [] k₁ k₂ = k₁ := funext fun s => by simp [mix]
      rw [e]
      exact Refinement.refl (c.fillD (.let₁ (.op (f := g) a.derivation) d₁)).toHasType
    | cons s L ih =>
      refine ih.trans ?_
      by_cases hs : s ∈ L
      · have e : mix (s :: L) k₁ k₂ = mix L k₁ k₂ := funext fun s' => by
          by_cases h : s' = s
          · subst h
            simp [mix, hs]
          · exact mix_cons_ne h
        rw [e]
        exact Refinement.refl (whole L)
      · let K := mix L k₁ k₂
        have e₁ : mix L k₁ k₂ = upd K s (k₁ s) := funext fun s' => by
          by_cases h : s = s'
          · subst h
            rw [upd_self]
            simp [mix, hs]
          · rw [upd_ne K _ h]
        have e₂ : mix (s :: L) k₁ k₂ = upd K s (k₂ s) := funext fun s' => by
          by_cases h : s = s'
          · subst h
            rw [upd_self]
            simp [mix]
          · rw [upd_ne K _ h]
            exact mix_cons_ne (Ne.symm h)
        rw [e₁, e₂]
        exact IH s K (mixT L) (child s)
  have e : mix (shapes _) k₁ k₂ = k₂ := funext fun s => by simp [mix, mem_shapes s]
  have := chain (shapes _)
  rw [e] at this
  exact this

/-- **A shape request, compared shape by shape** (on control trees). -/
theorem shape_step {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (g : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g))
    (T₁ T₂ : (s : Shape (instrTrg (τ := Ty α) g)) → ControlTree Φ (s.extend Γ).2)
    (F₁ : ∀ s, (T₁ s).Fill C) (F₂ : ∀ s, (T₂ s).Fill C)
    (IH : ∀ s K dK, Goal pe (c.shapeS g a s K dK) (T₁ s) (F₁ s) (T₂ s) (F₂ s))
    (hc : c.OK pe) (hd : Distinct c.path) (hg : ¬ IsPure pe g)
    (o₁ : ∀ s, (T₁ s).OpsOK pe) (o₂ : ∀ s, (T₂ s).OpsOK pe)
    (r₁ : ∀ s, ControlTree.RetOK pe (T₁ s) (F₁ s)) (r₂ : ∀ s, ControlTree.RetOK pe (T₂ s) (F₂ s))
    (d₁ : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) (Shape.disp _ Γ (fun s => (T₁ s).term (F₁ s))) C)
    (d₂ : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) (Shape.disp _ Γ (fun s => (T₂ s).term (F₂ s))) C)
    (H : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe c.path ch ρ →
        mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) d₁) ρ =
          mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) d₂) ρ) :
    AbortEquiv pe Γ₀ Δ (c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ (fun s => (T₁ s).term (F₁ s)))))
      (c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ (fun s => (T₂ s).term (F₂ s))))) C :=
  shape_step_t c g a _ _ (fun s => (T₁ s).derivation (F₁ s)) (fun s => (T₂ s).derivation (F₂ s))
    (fun s K dK runs => IH s K dK ⟨hg, hc⟩ (shPath_distinct s c.path hd) (o₁ s) (o₂ s) (r₁ s) (r₂ s) runs)
    hg d₁ d₂ H

/-- **A shape request under a closure.** Two programs that, under the
closure, each send an effectful request and dispatch on its reply with a
control tree at every reply shape. If their runs agree at every separated
environment and admissible choice compatible with the closure's path, the
closed programs are natively equal. The two requests are aligned from the
runs (same operator, same argument); an empty context collapses natively
below the closure. -/
theorem shape_goal (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (c : PCtx Φ Δ C Γ) (hc : c.OK pe) (hd : Distinct c.path) (g g' : Φ)
    (a : Symbol Γ (instrSrc (τ := Ty α) g)) (a' : Symbol Γ (instrSrc (τ := Ty α) g'))
    (hg : ¬ IsPure pe g) (hg' : ¬ IsPure pe g')
    (T₁ : (s : Shape (instrTrg (τ := Ty α) g)) → ControlTree Φ (s.extend Γ).2)
    (T₂ : (s : Shape (instrTrg (τ := Ty α) g')) → ControlTree Φ (s.extend Γ).2)
    (F₁ : ∀ s, (T₁ s).Fill C) (F₂ : ∀ s, (T₂ s).Fill C)
    (o₁ : ∀ s, (T₁ s).OpsOK pe) (o₂ : ∀ s, (T₂ s).OpsOK pe)
    (r₁ : ∀ s, ControlTree.RetOK pe (T₁ s) (F₁ s)) (r₂ : ∀ s, ControlTree.RetOK pe (T₂ s) (F₂ s))
    (d₁ : Derivation Φ Γ₀ Γ (.let₁ (.op g a.term) (Shape.disp _ Γ (fun s => (T₁ s).term (F₁ s)))) C)
    (d₂ : Derivation Φ Γ₀ Γ (.let₁ (.op g' a'.term) (Shape.disp _ Γ (fun s => (T₂ s).term (F₂ s)))) C)
    (H : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe c.path ch ρ → mrun (choiceModel pe ch) d₁ ρ = mrun (choiceModel pe ch) d₂ ρ) :
    AbortEquiv pe Γ₀ Δ (c.fill (.let₁ (.op g a.term) (Shape.disp _ Γ (fun s => (T₁ s).term (F₁ s)))))
      (c.fill (.let₁ (.op g' a'.term) (Shape.disp _ Γ (fun s => (T₂ s).term (F₂ s))))) C := by
  let D₁ : Derivation Φ Γ₀ _ (Shape.disp _ Γ (fun s => (T₁ s).term (F₁ s))) C :=
    Classical.choice (Derivation.ofHasType
      (ShapeDispProofs.disp_typed _ (fun s => ((T₁ s).derivation (F₁ s)).toHasType)))
  let D₂ : Derivation Φ Γ₀ _ (Shape.disp _ Γ (fun s => (T₂ s).term (F₂ s))) C :=
    Classical.choice (Derivation.ofHasType
      (ShapeDispProofs.disp_typed _ (fun s => ((T₂ s).derivation (F₂ s)).toHasType)))
  have H' : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe c.path ch ρ →
        mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) D₁) ρ =
          mrun (choiceModel pe ch) (.let₁ (.op (f := g') a'.derivation) D₂) ρ :=
    fun ch htot ρ sep hcp =>
      (ReplyQueryProofs.choiceRuns_of_abortEquiv _ d₁ (Refinement.refl d₁.toHasType) ch htot ρ sep).trans
        ((H ch htot ρ sep hcp).trans
          (ReplyQueryProofs.choiceRuns_of_abortEquiv d₂ _ (Refinement.refl d₂.toHasType) ch htot ρ sep))
  rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
  · obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ (left_total hps) ρ sep
    have run := H' ch' htot' ρ sep hcp
    rw [ReplyQueryProofs.mrun_request hg, ReplyQueryProofs.mrun_request hg'] at run
    obtain ⟨hgg, hx⟩ := heads run
    subst hgg
    have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
    subst ha
    exact shape_step c g a T₁ T₂ F₁ F₂
      (fun s K dK => main hps _ _ (c.shapeS g a s K dK) (T₁ s) (F₁ s) (T₂ s) (F₂ s) rfl rfl)
      hc hd hg o₁ o₂ r₁ r₂ D₁ D₂ H'
  · exact fill_abort c (DeadReplyProofs.dead_collapse hdead d₁ d₂)

end Shapes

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
