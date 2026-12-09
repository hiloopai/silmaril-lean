module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Invert.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Simulate.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Sound.Thms
public import Silmaril.SSA.Isotope.LetCase.Categorical.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeClosure.Runs

/-! # Proofs: observed quotients of one-request loops -/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs mrun)
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

section Realize

omit [HasTy Φ (Ty α)] in
theorem valTm_pure {n : Nat} : (A : Ty α) → (v : CVal α Φ A) →
    LetCase.LocallyNameless.Pure pe (valTm (n := n) A v)
  | .unit, _ => .unit
  | .coprod A _, .inl v => .inl (valTm_pure A v)
  | .coprod _ B, .inr v => .inr (valTm_pure B v)
  | .empty, v => v.elim
  | .base _, _ => .unit
  | .product _ _, _ => .unit

omit [HasTy Φ (Ty α)] in
theorem realize_pure {n : Nat} (X : Ty α) : (A : Ty α) → (f : CVal α Φ A → CVal α Φ X) →
    LetCase.LocallyNameless.Pure pe (realize (n := n) X A f)
  | .unit, f => valTm_pure X (f PUnit.unit)
  | .coprod A B, _ => .case .bv (realize_pure X A _) (realize_pure X B _)
  | .empty, _ => .abort .bv
  | .base _, _ => .unit
  | .product _ _, _ => .unit

omit [HasTy Φ (Ty α)] in
theorem valTm_rename {n m : Nat} (ρ : Fin n → Fin m) : (A : Ty α) → (v : CVal α Φ A) →
    LetCase.LocallyNameless.Tm.rename ρ (valTm A v) = valTm A v
  | .unit, _ => rfl
  | .coprod A _, .inl v => congrArg LetCase.LocallyNameless.Tm.inl (valTm_rename ρ A v)
  | .coprod _ B, .inr v => congrArg LetCase.LocallyNameless.Tm.inr (valTm_rename ρ B v)
  | .empty, v => v.elim
  | .base _, _ => rfl
  | .product _ _, _ => rfl

omit [HasTy Φ (Ty α)] in
theorem realize_rename {n m : Nat} (X : Ty α) : (A : Ty α) → (f : CVal α Φ A → CVal α Φ X) →
    (ρ : Fin (n + 1) → Fin (m + 1)) → ρ 0 = 0 →
    LetCase.LocallyNameless.Tm.rename ρ (realize X A f) = realize X A f
  | .unit, f, ρ, _ => valTm_rename ρ X (f PUnit.unit)
  | .coprod A B, f, ρ, h => by
    simp only [realize, LetCase.LocallyNameless.Tm.rename, h]
    rw [realize_rename X A _ _ rfl, realize_rename X B _ _ rfl]
  | .empty, _, ρ, h => by simp only [realize, LetCase.LocallyNameless.Tm.rename, h]
  | .base _, _, _, _ => rfl
  | .product _ _, _, _, _ => rfl

omit [HasTy Φ (Ty α)] in
theorem underBinder_realize {n : Nat} (X A : Ty α) (f : CVal α Φ A → CVal α Φ X) :
    LetCase.LocallyNameless.Tm.underBinder (realize (n := n) X A f) = realize X A f :=
  realize_rename X A f _ rfl

variable (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ))

theorem mrun_valD {n : Nat} {β : BoundCtx (Ty α) n} : (A : Ty α) → (h : IsEnum A) → (v : CVal α Φ A) →
    (ρ : BoundEnv (CVal α Φ) β) → mrun M (valD A h v) ρ = pure v
  | .unit, _, _, _ => rfl
  | .coprod A _, h, .inl v, ρ => by
    simp only [mrun, valD, LetCase.LocallyNameless.Derivation.denote]
    rw [show LetCase.LocallyNameless.Derivation.denote (CVal α Φ) M (valD A h.left v) (fun x => x.elim) ρ =
      pure v from mrun_valD A h.left v ρ, pure_bind]
    rfl
  | .coprod _ B, h, .inr v, ρ => by
    simp only [mrun, valD, LetCase.LocallyNameless.Derivation.denote]
    rw [show LetCase.LocallyNameless.Derivation.denote (CVal α Φ) M (valD B h.right v) (fun x => x.elim) ρ =
      pure v from mrun_valD B h.right v ρ, pure_bind]
    rfl
  | .empty, _, v, _ => v.elim
  | .base _, h, _, _ => h.not_base.elim
  | .product _ _, h, _, _ => h.not_product.elim

theorem mrun_realizeD {n : Nat} {β : BoundCtx (Ty α) n} (X : Ty α) (hX : IsEnum X) :
    (A : Ty α) → (h : IsEnum A) → (f : CVal α Φ A → CVal α Φ X) → (ρ : BoundEnv (CVal α Φ) β) →
    (v : CVal α Φ A) → mrun M (realizeD X hX A h f) (ρ.snoc v) = pure (f v)
  | .unit, _, f, ρ, _ => mrun_valD M X hX (f PUnit.unit) _
  | .coprod A B, h, f, ρ, v => by
    simp only [mrun, realizeD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
    rcases v with v | v
    · exact mrun_realizeD X hX A h.left _ _ v
    · exact mrun_realizeD X hX B h.right _ _ v
  | .empty, _, _, _, v => v.elim
  | .base _, h, _, _, _ => h.not_base.elim
  | .product _ _, h, _, _, _ => h.not_product.elim

end Realize

section Core

open LetCase.Structural.Finite.Stop.PureAtom (CCall CEvent pending)

variable {B S S' : Type} (req : S → CCall α Φ) (K : S → CEvent α Φ → B ⊕ S)
  (req' : S' → CCall α Φ) (K' : S' → CEvent α Φ → B ⊕ S')

omit [HasEff Φ ε] in
theorem oneStep_eq {R T : Type} {rq : T → CCall α Φ} {k : T → CEvent α Φ → R ⊕ T} {x : T} {c : CCall α Φ}
    (hc : rq x = c) :
    oneStep rq k x = pending c.generator c.argument >>= fun y => pure (k x ⟨c.generator, c.argument, y⟩) := by
  subst hc
  rfl

/-- The combined request map on `S ⊕ S'`. -/
def reqC : S ⊕ S' → CCall α Φ := Sum.elim req req'

/-- The combined continuation on `S ⊕ S'`. -/
def contC : S ⊕ S' → CEvent α Φ → B ⊕ (S ⊕ S')
  | .inl s, e => Sum.map id Sum.inl (K s e)
  | .inr s, e => Sum.map id Sum.inr (K' s e)

/-- The outcomes of the combined loop from a state. -/
noncomputable def outC (v : S ⊕ S') : Set (Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) :=
  (Silmaril.Elgot.iter (oneStep (reqC req req') (contC K K')) v).outcomes

/-- A canonical representative of a state's observation class. -/
noncomputable def repC (v : S ⊕ S') : S ⊕ S' :=
  Classical.choose (⟨v, rfl⟩ : ∃ w, outC req K req' K' w = outC req K req' K' v)

omit [HasEff Φ ε] in
theorem outC_repC (v : S ⊕ S') : outC req K req' K' (repC req K req' K' v) = outC req K req' K' v :=
  Classical.choose_spec (⟨v, rfl⟩ : ∃ w, outC req K req' K' w = outC req K req' K' v)

omit [HasEff Φ ε] in
theorem repC_congr {v w : S ⊕ S'} (h : outC req K req' K' v = outC req K req' K' w) :
    repC req K req' K' v = repC req K req' K' w := by
  unfold repC
  have key : ∀ (O O' : Set (Except (CCall α Φ) B × FreeMonoid (CEvent α Φ))) (e : O = O')
      (p : ∃ u, outC req K req' K' u = O) (p' : ∃ u, outC req K req' K' u = O'),
      Classical.choose p = Classical.choose p' := by
    intro O O' e p p'
    subst e
    rfl
  exact key _ _ h _ _

/-- The combined step followed by taking representatives of the next state. -/
noncomputable def stepQ (v : S ⊕ S') : CObs α Φ (B ⊕ (S ⊕ S')) :=
  oneStep (reqC req req') (contC K K') v >>= fun r =>
    match r with
    | .inl e => pure (.inl e)
    | .inr t => pure (.inr (repC req K req' K' t))

omit [HasEff Φ ε] in
/-- **Key lemma.** A step followed by representatives does not depend on
which state of an observation class it starts from. -/
theorem stepQ_repC (v : S ⊕ S') : stepQ req K req' K' (repC req K req' K' v) = stepQ req K req' K' v := by
  have h : outC req K req' K' v = outC req K req' K' (repC req K req' K' v) := (outC_repC req K req' K' v).symm
  obtain ⟨hreq, hcont⟩ := oneStep_inversion h
  unfold stepQ
  rw [oneStep_eq (x := repC req K req' K' v) hreq.symm, oneStep_eq (x := v) rfl, bind_assoc, bind_assoc]
  refine bind_congr fun y => ?_
  simp only [pure_bind]
  rcases hcont y with ⟨b, h₁, h₂⟩ | ⟨t, t', h₁, h₂, ht⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    simp only
    rw [repC_congr req K req' K' ht]

omit [HasEff Φ ε] in
/-- Each loop is the combined loop started in its own summand. -/
theorem iter_inl (s : S) :
    Silmaril.Elgot.iter (oneStep req K) s = Silmaril.Elgot.iter (oneStep (reqC req req') (contC K K')) (.inl s) := by
  have := Silmaril.Elgot.LawfulElgotMonad.uniformity (oneStep req K) (oneStep (reqC req req') (contC K K'))
    Sum.inl (by
      funext x
      simp only [Silmaril.Elgot.liftPure, Function.comp, bind_assoc, pure_bind, oneStep, reqC, contC, Sum.elim_inl,
        Bind.kleisliRight])
  rw [this]
  simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, pure_bind]

omit [HasEff Φ ε] in
theorem iter_inr (s : S') :
    Silmaril.Elgot.iter (oneStep req' K') s = Silmaril.Elgot.iter (oneStep (reqC req req') (contC K K')) (.inr s) := by
  have := Silmaril.Elgot.LawfulElgotMonad.uniformity (oneStep req' K') (oneStep (reqC req req') (contC K K'))
    Sum.inr (by
      funext x
      simp only [Silmaril.Elgot.liftPure, Function.comp, bind_assoc, pure_bind, oneStep, reqC, contC, Sum.elim_inr,
        Bind.kleisliRight])
  rw [this]
  simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, pure_bind]

end Core

section Syntax

open LetCase.Structural.Finite.Stop.PureAtom (CCall CEvent Choice ChoiceTotal choiceModel PureInhabited)

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- Run one of two loop bodies on the combined state, re-injecting next states. -/
def dispatch0 (b b' : LTm 1) : LTm 1 :=
  .case (.bv 0) (.case (LetCase.LocallyNameless.Tm.underBinder b) (.inl (.bv 0)) (.inr (.inl (.bv 0))))
    (.case (LetCase.LocallyNameless.Tm.underBinder b') (.inl (.bv 0)) (.inr (.inr (.bv 0))))

/-- The combined step, then the representative of the next state. -/
def dispQ (b b' : LTm 1) (r : LTm 2) : LTm 1 := .case (dispatch0 b b') (.inl (.bv 0)) (.inr r)

variable {S S' B : Ty α} {b b' : LetCase.LocallyNameless.Tm Empty Φ 1}

def dispatch0D (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S)) (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S')) :
    LDer (BoundCtx.nil.snoc (.coprod S S')) (dispatch0 b b') (.coprod B (.coprod S S')) :=
  .case (A := S) (B := S') .bv
    (.case (A := B) (B := S) (db.underBinder (X := .coprod S S')) (.inl .bv) (.inr (.inl .bv)))
    (.case (A := B) (B := S') (db'.underBinder (X := .coprod S S')) (.inl .bv) (.inr (.inr .bv)))

def dispQD {r : LTm 2} (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S))
    (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    (dr : LDer ((BoundCtx.nil.snoc (.coprod S S')).snoc (.coprod S S')) r (.coprod S S')) :
    LDer (BoundCtx.nil.snoc (.coprod S S')) (dispQ b b' r) (.coprod B (.coprod S S')) :=
  .case (A := B) (B := .coprod S S') (dispatch0D db db') (.inl .bv) (.inr dr)

variable (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ))

theorem mrun_underBinder {X Y A : Ty α} {t : LTm 1} (d : LDer (BoundCtx.nil.snoc Y) t A)
    (ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc X)) (y : CVal α Φ Y) :
    LetCase.LocallyNameless.Derivation.denote (CVal α Φ) M (d.underBinder (X := X)) (fun x => x.elim) (ρ.snoc y) =
      mrun M d (env₀.snoc y) :=
  LetCase.Structural.Finite.Stop.PureAtom.ShapeReplyProofs.mrun_rename d _ _ _
    (fun i => Fin.cases HEq.rfl (fun j => j.elim0) i)

variable {req : CVal α Φ S → CCall α Φ} {K : CVal α Φ S → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S}
  {req' : CVal α Φ S' → CCall α Φ} {K' : CVal α Φ S' → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S'}

theorem mrun_dispatch0D (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S))
    (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    (hb : ∀ s, mrun M db (env₀.snoc s) = oneStep req K s) (hb' : ∀ s, mrun M db' (env₀.snoc s) = oneStep req' K' s)
    (ρ : BoundEnv (CVal α Φ) (BoundCtx.nil.snoc (.coprod S S'))) :
    mrun M (dispatch0D db db') ρ = oneStep (reqC req req') (contC K K') (ρ 0) := by
  simp only [mrun, dispatch0D, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  split
  · rename_i s hs
    have e : ρ 0 = .inl s := hs
    rw [e, mrun_underBinder, hb]
    simp only [oneStep, reqC, contC, Sum.elim_inl, bind_assoc, pure_bind]
    refine bind_congr fun y => ?_
    rcases K s ⟨(req s).generator, (req s).argument, y⟩ <;> rfl
  · rename_i s hs
    have e : ρ 0 = .inr s := hs
    rw [e, mrun_underBinder, hb']
    simp only [oneStep, reqC, contC, Sum.elim_inr, bind_assoc, pure_bind]
    refine bind_congr fun y => ?_
    rcases K' s ⟨(req' s).generator, (req' s).argument, y⟩ <;> rfl

omit [HasTy Φ (Ty α)] in
theorem env_snoc_eq {A : Ty α} (ρ : BoundEnv (CVal α Φ) ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A)) :
    ρ = env₀.snoc (ρ 0) :=
  funext fun i => Fin.cases rfl (fun j => j.elim0) i

variable (hS : IsEnum S) (hS' : IsEnum S')

/-- The representative map, as a pure case tree on the combined state. -/
noncomputable def rTm (req : CVal α Φ S → CCall α Φ) (K : CVal α Φ S → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S)
    (req' : CVal α Φ S' → CCall α Φ) (K' : CVal α Φ S' → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S') {n : Nat} :
    LTm (n + 1) :=
  realize (.coprod S S') (.coprod S S') (repC req K req' K')

noncomputable def rD {n : Nat} {β : BoundCtx (Ty α) n} :
    LDer (β.snoc (.coprod S S')) (rTm req K req' K') (.coprod S S') :=
  realizeD (.coprod S S') (.coprod hS hS') (.coprod S S') (.coprod hS hS') (repC req K req' K')

theorem mrun_dispQD (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S))
    (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    (hb : ∀ s, mrun M db (env₀.snoc s) = oneStep req K s) (hb' : ∀ s, mrun M db' (env₀.snoc s) = oneStep req' K' s)
    (ρ : BoundEnv (CVal α Φ) (BoundCtx.nil.snoc (.coprod S S'))) :
    mrun M (dispQD db db' (rD (req := req) (K := K) (req' := req') (K' := K') hS hS')) ρ =
      stepQ req K req' K' (ρ 0) := by
  have h0 := mrun_dispatch0D M db db' hb hb' ρ
  simp only [mrun] at h0
  simp only [mrun, dispQD, LetCase.LocallyNameless.Derivation.denote]
  rw [h0]
  unfold stepQ
  refine bind_congr fun r => ?_
  rcases r with e | t
  · show ((pure e : CObs α Φ (CVal α Φ B)) >>= fun a => pure (Sum.inl a)) = _
    rw [pure_bind]
  · have hr := mrun_realizeD M (.coprod S S') (.coprod hS hS') (.coprod S S') (.coprod hS hS') (repC req K req' K') ρ t
    simp only [mrun] at hr
    show (LetCase.LocallyNameless.Derivation.denote (CVal α Φ) M (rD (req := req) (K := K) (req' := req')
      (K' := K') hS hS') (fun x => x.elim) (ρ.snoc t) >>= fun b => pure (Sum.inr b) : CObs α Φ _) = _
    rw [show LetCase.LocallyNameless.Derivation.denote (CVal α Φ) M (rD (req := req) (K := K) (req' := req')
      (K' := K') hS hS') (fun x => x.elim) (ρ.snoc t) = pure (repC req K req' K' t) from hr, pure_bind]

end Syntax

section Main

open LetCase.Structural.Finite.Stop.PureAtom (CCall CEvent Choice ChoiceTotal choiceModel PureInhabited)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (obs choicePrimitive encEnv)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))
local notation "LHasType" => LetCase.LocallyNameless.HasType Φ (Ctx.nil : Ctx Empty (Ty α))

variable [DecidableEq α] {S S' B : Ty α} {b b' : LetCase.LocallyNameless.Tm Empty Φ 1}
  {req : CVal α Φ S → CCall α Φ} {K : CVal α Φ S → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S}
  {req' : CVal α Φ S' → CCall α Φ} {K' : CVal α Φ S' → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S'}

/-- Observations of `let q in d` transfer to `d[q]` for pure `q` (`letBeta`). -/
theorem obsRuns_stepR {n : Nat} {β : BoundCtx (Ty α) n} {T X C : Ty α} {t : LTm (n + 1)} {q d : LTm (n + 1)}
    (hp : LetCase.LocallyNameless.Pure pe q) (hq : LHasType (β.snoc T) q X)
    (hd : LHasType (β.snoc X) d C)
    (h : ObsRuns pe (β.snoc T) (Morphism.CaseIter.embed t)
      (Morphism.CaseIter.embed (.let₁ q (LetCase.LocallyNameless.Tm.underBinder d))) C) :
    ObsRuns pe (β.snoc T) (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed (stepR d q)) C := by
  intro ch htot ρ sep
  have hlet : LHasType (β.snoc T) (.let₁ q (LetCase.LocallyNameless.Tm.underBinder d)) C := .let₁ hq hd.underBinder
  have hR : LHasType (β.snoc T) (stepR d q) C := hd.underBinder.instantiate hq
  obtain ⟨dl⟩ := LetIter.LocallyNameless.Derivation.ofHasType (Morphism.CaseIter.embed_hasType hlet)
  obtain ⟨dr⟩ := LetIter.LocallyNameless.Derivation.ofHasType (Morphism.CaseIter.embed_hasType hR)
  have hae : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) (β.snoc T)
      (Morphism.CaseIter.embed (.let₁ q (LetCase.LocallyNameless.Tm.underBinder d)))
      (Morphism.CaseIter.embed (stepR d q)) C := by
    have e : Morphism.CaseIter.embed (stepR d q) =
        LetIter.LocallyNameless.Tm.instantiate (Morphism.CaseIter.embed (LetCase.LocallyNameless.Tm.underBinder d))
          (Morphism.CaseIter.embed q) := Morphism.CaseIter.embed_instantiate _ _
    rw [e]
    exact .equiv (.ax (.structural (.letBeta (Morphism.CaseIter.embed_pure hp)))
      (Morphism.CaseIter.embed_hasType hlet) ((Morphism.CaseIter.embed_hasType hd.underBinder).instantiate
        (Morphism.CaseIter.embed_hasType hq)))
  exact (h ch htot ρ sep).trans (obs_eq_of_abortEquiv htot dl dr hae ρ)

omit [DecidableEq α] in
/-- **One side's square, observed.** One step of the side's body followed by
the representative map has the observations of the representative map
followed by one step of the representative dispatcher. -/
theorem side_square (hS : IsEnum S) (hS' : IsEnum S') {T : Ty α} (hT : IsEnum T) {bT : LTm 1}
    (dbT : LDer (BoundCtx.nil.snoc T) bT (.coprod B T))
    {reqT : CVal α Φ T → CCall α Φ} {KT : CVal α Φ T → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ T}
    (inj : CVal α Φ T → CVal α Φ S ⊕ CVal α Φ S')
    (hbT : ∀ ch s, mrun (choiceModel pe ch) dbT (env₀.snoc s) = oneStep reqT KT s)
    (hinj : ∀ s, (oneStep reqT KT s >>= fun r => match r with
      | .inl e => pure (.inl e) | .inr t => pure (.inr (inj t)) : CObs α Φ (CVal α Φ B ⊕ (CVal α Φ S ⊕ CVal α Φ S'))) =
        oneStep (reqC req req') (contC K K') (inj s))
    (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S)) (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    (hb : ∀ ch s, mrun (choiceModel pe ch) db (env₀.snoc s) = oneStep req K s)
    (hb' : ∀ ch s, mrun (choiceModel pe ch) db' (env₀.snoc s) = oneStep req' K' s) :
    ObsRuns pe (BoundCtx.nil.snoc T)
      (Morphism.CaseIter.embed (stepL bT (realize (.coprod S S') T fun s => repC req K req' K' (inj s))))
      (Morphism.CaseIter.embed (.let₁ (realize (.coprod S S') T fun s => repC req K req' K' (inj s))
        (LetCase.LocallyNameless.Tm.underBinder (dispQ b b' (rTm req K req' K')))))
      (.coprod B (.coprod S S')) := by
  have hX : IsEnum (Ty.coprod S S') := .coprod hS hS'
  refine obsRuns_of_mrun (.case (A := B) (B := T) dbT (.inl .bv)
      (.inr ((realizeD (.coprod S S') hX T hT fun s => repC req K req' K' (inj s)).underBinder (X := T))))
    (.let₁ (realizeD (.coprod S S') hX T hT fun s => repC req K req' K' (inj s))
      ((dispQD db db' (rD (req := req) (K := K) (req' := req') (K' := K') hS hS')).underBinder (X := T)))
    fun ch _ ρ => ?_
  rw [env_snoc_eq ρ]
  generalize ρ 0 = s
  -- the right side: representative, then the dispatcher
  have hR : mrun (choiceModel pe ch) (.let₁ (realizeD (.coprod S S') hX T hT fun s => repC req K req' K' (inj s))
      ((dispQD db db' (rD (req := req) (K := K) (req' := req') (K' := K') hS hS')).underBinder (X := T)))
      (env₀.snoc s) = stepQ req K req' K' (inj s) := by
    have hq := mrun_realizeD (choiceModel pe ch) (.coprod S S') hX T hT (fun s => repC req K req' K' (inj s)) env₀ s
    simp only [mrun] at hq
    simp only [mrun, LetCase.LocallyNameless.Derivation.denote]
    rw [hq, pure_bind, mrun_underBinder]
    have hd := mrun_dispQD (choiceModel pe ch) hS hS' db db' (hb ch) (hb' ch) (env₀.snoc (repC req K req' K' (inj s)))
    rw [hd]
    exact stepQ_repC req K req' K' (inj s)
  rw [hR]
  -- the left side: one step, then the representative
  simp only [mrun, LetCase.LocallyNameless.Derivation.denote]
  rw [show LetCase.LocallyNameless.Derivation.denote (CVal α Φ) (choiceModel pe ch) dbT (fun x => x.elim)
    (env₀.snoc s) = oneStep reqT KT s from hbT ch s]
  unfold stepQ
  rw [← hinj s, bind_assoc]
  refine bind_congr fun r => ?_
  rcases r with e | t
  · show ((pure e : CObs α Φ (CVal α Φ B)) >>= fun a => pure (Sum.inl a)) = _
    rw [pure_bind, pure_bind]
  · have hq := mrun_realizeD (choiceModel pe ch) (.coprod S S') hX T hT (fun s => repC req K req' K' (inj s)) env₀ t
    simp only [mrun] at hq
    show (LetCase.LocallyNameless.Derivation.denote (CVal α Φ) (choiceModel pe ch)
      ((realizeD (.coprod S S') hX T hT fun s => repC req K req' K' (inj s)).underBinder (X := T)) (fun x => x.elim)
        ((env₀.snoc s).snoc t) >>= fun b => pure (Sum.inr b) : CObs α Φ _) = _
    rw [mrun_underBinder]
    simp only [mrun]
    rw [hq, pure_bind, pure_bind]

omit [DecidableEq α] in
theorem irun_iter_oneStep {T : Ty α} {a : LTm 0} {bT : LTm 1} (da : LDer BoundCtx.nil a T)
    (dbT : LDer (BoundCtx.nil.snoc T) bT (.coprod B T)) {reqT : CVal α Φ T → CCall α Φ}
    {KT : CVal α Φ T → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ T} {ch : Choice α Φ} {t₀ : CVal α Φ T}
    (ha : mrun (choiceModel pe ch) da env₀ = pure t₀)
    (hb : ∀ s, mrun (choiceModel pe ch) dbT (env₀.snoc s) = oneStep reqT KT s) :
    irun (choiceModel pe ch) (IDer.iter (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation dbT)) env₀ =
      Silmaril.Elgot.iter (oneStep reqT KT) t₀ := by
  simp only [irun, LetIter.LocallyNameless.Derivation.denote, Morphism.CaseIter.denote_derivation]
  rw [show LetCase.LocallyNameless.Derivation.denote (CVal α Φ) (choiceModel pe ch) da (fun x => x.elim) env₀ =
    pure t₀ from ha, pure_bind]
  congr 1
  funext x
  rw [show LetCase.LocallyNameless.Derivation.denote (CVal α Φ) (choiceModel pe ch) dbT (fun x => x.elim)
    (env₀.snoc x) = oneStep reqT KT x from hb x]
  exact bind_pure _

/-- **Observed quotient, constructed.** -/
theorem iter_abortEquiv_of_obsRuns_oneStep_proof (hvis : ∀ f : Φ, ¬ IsPure pe f) (hS : IsEnum S) (hS' : IsEnum S')
    {a a' : LTm 0} (da : LDer BoundCtx.nil a S) (da' : LDer BoundCtx.nil a' S')
    (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S)) (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    {s₀ : CVal α Φ S} {s₀' : CVal α Φ S'}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure s₀) (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure s₀')
    (hb : ∀ ch s, mrun (choiceModel pe ch) db (env₀.snoc s) = oneStep req K s)
    (hb' : ∀ ch s, mrun (choiceModel pe ch) db' (env₀.snoc s) = oneStep req' K' s)
    (h : ObsRuns pe BoundCtx.nil (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B := by
  have hpi : PureInhabited (α := α) (Φ := Φ) pe := fun f hf => (hvis f hf).elim
  have htot : ∀ ch : Choice α Φ, ChoiceTotal pe ch := fun _ f hf => (hvis f hf).elim
  have hX : IsEnum (Ty.coprod S S') := .coprod hS hS'
  -- whole-run equality: the two start states are observationally equal in the combined loop
  have hst : outC req K req' K' (.inl s₀) = outC req K req' K' (.inr s₀') := by
    have e := (obsRuns_iff_irun (IDer.iter (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation db))
      (IDer.iter (Morphism.CaseIter.derivation da') (Morphism.CaseIter.derivation db'))).mp h (fun _ _ => none)
      (htot _) env₀ (fun i => i.elim0)
    rw [irun_iter_oneStep da db (ha _) (hb _), irun_iter_oneStep da' db' (ha' _) (hb' _)] at e
    unfold outC
    rw [← iter_inl, ← iter_inr, e]
  refine iter_abortEquiv_of_obsQuotient hpi (X := .coprod S S') (d := dispQ b b' (rTm req K req' K'))
    (q := realize (.coprod S S') S fun s => repC req K req' K' (.inl s))
    (q' := realize (.coprod S S') S' fun s => repC req K req' K' (.inr s))
    da.toHasType da'.toHasType db.toHasType db'.toHasType
    (realizeD (.coprod S S') hX S hS _).toHasType (realizeD (.coprod S S') hX S' hS' _).toHasType
    (realize_pure _ _ _) (realize_pure _ _ _) (dispQD db db' (rD (req := req) (K := K) (req' := req') (K' := K') hS hS')).toHasType
    ?_ ?_ ?_
  · exact obsRuns_stepR (realize_pure _ _ _)
      (realizeD (.coprod S S') hX S hS _).toHasType
      (dispQD db db' (rD (req := req) (K := K) (req' := req') (K' := K') hS hS')).toHasType
      (side_square hS hS' hS db Sum.inl hb (fun s => by
        simp only [oneStep, reqC, contC, Sum.elim_inl, bind_assoc, pure_bind]
        refine bind_congr fun y => ?_
        rcases K s ⟨(req s).generator, (req s).argument, y⟩ <;> rfl) db db' hb hb')
  · exact obsRuns_stepR (realize_pure _ _ _)
      (realizeD (.coprod S S') hX S' hS' _).toHasType
      (dispQD db db' (rD (req := req) (K := K) (req' := req') (K' := K') hS hS')).toHasType
      (side_square hS hS' hS' db' Sum.inr hb' (fun s => by
        simp only [oneStep, reqC, contC, Sum.elim_inr, bind_assoc, pure_bind]
        refine bind_congr fun y => ?_
        rcases K' s ⟨(req' s).generator, (req' s).argument, y⟩ <;> rfl) db db' hb hb')
  · refine obsRuns_of_mrun (.let₁ da (realizeD (.coprod S S') hX S hS fun s => repC req K req' K' (.inl s)))
      (.let₁ da' (realizeD (.coprod S S') hX S' hS' fun s => repC req K req' K' (.inr s))) fun ch _ ρ => ?_
    have hρ : ρ = env₀ := funext fun i => i.elim0
    subst hρ
    have h₁ := ha ch
    have h₂ := ha' ch
    have q₁ := mrun_realizeD (choiceModel pe ch) (.coprod S S') hX S hS (fun s => repC req K req' K' (.inl s)) env₀ s₀
    have q₂ := mrun_realizeD (choiceModel pe ch) (.coprod S S') hX S' hS' (fun s => repC req K req' K' (.inr s)) env₀ s₀'
    simp only [mrun] at h₁ h₂ q₁ q₂
    simp only [mrun, LetCase.LocallyNameless.Derivation.denote]
    rw [h₁, h₂, pure_bind, pure_bind, q₁, q₂, repC_congr req K req' K' hst]

end Main

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
