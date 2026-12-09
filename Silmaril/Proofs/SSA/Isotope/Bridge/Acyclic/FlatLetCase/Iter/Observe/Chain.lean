module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Chain.Defs
public import Silmaril.SSA.Isotope.LetIter.Regroup.Chain.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient.Thms

/-! # Proofs: phase-split bodies of one-request chains -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent Choice choiceModel mrun pending)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer
open LetIter.LocallyNameless.Regroup (pl Rk Pk Qk Chain)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

namespace PChain

section Syntax

/-- Post-compose a continuation with `inl`. -/
def wrapL (t : LTm 1) : LTm 1 := .case t (.inl (.bv 0)) (.inr (.inl (.bv 0)))
/-- Post-compose a continuation with `inr`. -/
def wrapR (t : LTm 1) : LTm 1 := .case t (.inl (.bv 0)) (.inr (.inr (.bv 0)))
/-- Dispatch on the newest slot's tag. -/
def disp (t₁ t₂ : LTm 1) : LTm 1 :=
  .case (.bv 0) (LetCase.LocallyNameless.Tm.underBinder t₁) (LetCase.LocallyNameless.Tm.underBinder t₂)

variable {B : Ty α}

/-- The split body behind a passive dispatcher `r`. -/
def splitTm : {A L : Ty α} → LTm 1 → PChain α Φ B A L → LTm 1 → LTm 1
  | _, _, r, .nil, q => disp r q
  | _, _, r, .cons (p := p) _ c, q => splitTm (disp (wrapL r) (wrapR p)) c (wrapL q)

/-- The split body of the whole chain. -/
def splitTop {A L : Ty α} : PChain α Φ B A L → LTm 1 → LTm 1
  | .nil, q => q
  | .cons (p := p) _ c, q => splitTm (wrapR p) c (wrapL q)

/-- The batched body, as LetCase code. -/
def lbatch {A L : Ty α} : PChain α Φ B A L → LTm 1 → LTm 1
  | .nil, q => q
  | .cons (p := p) _ c, q => .case p (.inl (.bv 0)) (LetCase.LocallyNameless.Tm.underBinder (c.lbatch q))

def len {A L : Ty α} : PChain α Φ B A L → Nat
  | .nil => 0
  | .cons _ c => c.len + 1

def linjl : Nat → LTm 0 → LTm 0
  | 0, t => t
  | n + 1, t => linjl n (.inl t)

/-- The split loop's entry. -/
def entryTop {A L : Ty α} : PChain α Φ B A L → LTm 0 → LTm 0
  | .nil, a => a
  | .cons _ c, a => linjl c.len (.inl a)

def wrapLD {A X M : Ty α} {t : LTm 1} (d : LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A)) t (.coprod B X)) :
    LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A)) (wrapL t) (.coprod B (.coprod X M)) :=
  .case (A := B) (B := X) d (.inl .bv) (.inr (.inl .bv))

def wrapRD {A X M : Ty α} {t : LTm 1} (d : LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A)) t (.coprod B M)) :
    LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A)) (wrapR t) (.coprod B (.coprod X M)) :=
  .case (A := B) (B := M) d (.inl .bv) (.inr (.inr .bv))

def dispD {A₁ A₂ T : Ty α} {t₁ t₂ : LTm 1} (d₁ : LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A₁)) t₁ T) (d₂ : LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A₂)) t₂ T) :
    LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (.coprod A₁ A₂))) (disp t₁ t₂) T :=
  .case (A := A₁) (B := A₂) .bv (d₁.underBinder (X := .coprod A₁ A₂)) (d₂.underBinder (X := .coprod A₁ A₂))

def splitD : {C A L : Ty α} → {r q : LTm 1} → LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc C)) r (.coprod B (.coprod C A)) →
    (pc : PChain α Φ B A L) → LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L)) q (.coprod B (.coprod C A)) →
    LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (pc.state (.coprod C A)))) (splitTm r pc q) (.coprod B (pc.state (.coprod C A)))
  | _, _, _, _, _, dr, .nil, dq => dispD dr dq
  | _, _, _, _, _, dr, .cons dp c, dq => splitD (dispD (wrapLD dr) (wrapRD dp)) c (wrapLD dq)

def splitTopD {S L : Ty α} {q : LTm 1} : (pc : PChain α Φ B S L) → LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L)) q (.coprod B S) →
    LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (pc.state S))) (splitTop pc q) (.coprod B (pc.state S))
  | .nil, dq => dq
  | .cons dp c, dq => splitD (wrapRD dp) c (wrapLD dq)

def batchD {A L R : Ty α} {q : LTm 1} : (pc : PChain α Φ B A L) → LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L)) q (.coprod B R) →
    LDer (((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A)) (lbatch pc q) (.coprod B R)
  | .nil, dq => dq
  | @PChain.cons _ _ _ _ _ M _ _ dp c, dq => .case (A := B) (B := M) dp (.inl .bv) ((batchD c dq).underBinder)

def injD {A L X : Ty α} {t : LTm 0} : (pc : PChain α Φ B A L) → LDer BoundCtx.nil t X →
    LDer BoundCtx.nil (linjl pc.len t) (pc.state X)
  | .nil, d => d
  | @PChain.cons _ _ _ _ _ M _ _ _ c, d => injD c (.inl (B := M) d)

def entryD {S L : Ty α} {a : LTm 0} : (pc : PChain α Φ B S L) → LDer BoundCtx.nil a S →
    LDer BoundCtx.nil (entryTop pc a) (pc.state S)
  | .nil, d => d
  | @PChain.cons _ _ _ _ _ M _ _ _ c, d => injD c (.inl (B := M) d)

end Syntax

section Embed

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem pl_bv0 (t : ITm Empty Φ 1) : pl (.bv 0) t = t := by
  unfold pl
  rw [show (fun _ : Fin 1 => (ITm.bv 0 : ITm Empty Φ 1)) = ITm.bv from funext fun i => by
    rw [Fin.fin_one_eq_zero i]]
  exact ITm.bsubst_id t

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem ub_eq_pl (t : ITm Empty Φ 1) : ITm.underBinder t = pl (.bv 0 : ITm Empty Φ 2) t := by
  unfold pl ITm.underBinder
  rw [← ITm.bsubst_id (ITm.rename _ t), ITm.bsubst_rename]
  refine ITm.bsubst_congr (fun i => ?_) t
  rw [Fin.fin_one_eq_zero i]
  rfl

variable {B : Ty α}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem embed_wrapL (t : LTm 1) : Morphism.CaseIter.embed (wrapL t) = Qk (Morphism.CaseIter.embed t) (.bv 0) := by
  simp [wrapL, Qk, Morphism.CaseIter.embed, pl_bv0]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem embed_wrapR (t : LTm 1) : Morphism.CaseIter.embed (wrapR t) = Pk (Morphism.CaseIter.embed t) (.bv 0) := by
  simp [wrapR, Pk, Morphism.CaseIter.embed, pl_bv0]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem embed_disp (t₁ t₂ : LTm 1) : Morphism.CaseIter.embed (disp t₁ t₂) =
    .case (.bv 0) (pl (.bv 0) (Morphism.CaseIter.embed t₁)) (pl (.bv 0) (Morphism.CaseIter.embed t₂)) := by
  simp [disp, Morphism.CaseIter.embed, ub_eq_pl]

omit [HasEff Φ ε] in
theorem toChain_wrapL {A L : Ty α} (pc : PChain α Φ B A L) (q : LTm 1) :
    pc.toChain (wrapL q) = (pc.toChain q).inlLast := by
  induction pc with
  | nil => simp [toChain, Chain.inlLast, embed_wrapL]
  | cons _ c ih => simp [toChain, Chain.inlLast, ih]

omit [HasEff Φ ε] in
theorem embed_splitTm {A L : Ty α} (pc : PChain α Φ B A L) (r q : LTm 1) :
    Morphism.CaseIter.embed (splitTm r pc q) = Chain.splitWith (Morphism.CaseIter.embed r) (pc.toChain q) (.bv 0) := by
  induction pc generalizing r q with
  | nil => rw [splitTm, embed_disp, toChain, Chain.splitWith_last']
  | @cons A M L p dp c ih =>
    rw [splitTm, ih, toChain, Chain.splitWith_cons', toChain_wrapL]
    congr 1
    rw [embed_disp, embed_wrapL, embed_wrapR]
    simp [Qk, Rk, Pk, pl, ITm.bsubst, ITm.upSub, ITm.bsubst_comp]

omit [HasEff Φ ε] in
theorem embed_splitTop {A L : Ty α} (pc : PChain α Φ B A L) (q : LTm 1) :
    Morphism.CaseIter.embed (splitTop pc q) = (pc.toChain q).split (.bv 0) := by
  cases pc with
  | nil => rw [splitTop, toChain, Chain.split, pl_bv0]
  | cons dp c => rw [splitTop, embed_splitTm, toChain, Chain.split, toChain_wrapL, embed_wrapR]

omit [HasEff Φ ε] in
theorem embed_lbatch {A L : Ty α} (pc : PChain α Φ B A L) (q : LTm 1) :
    Morphism.CaseIter.embed (lbatch pc q) = (pc.toChain q).batch (.bv 0) := by
  induction pc with
  | nil => rw [lbatch, toChain, Chain.batch, pl_bv0]
  | cons dp c ih =>
    rw [lbatch, toChain, Chain.batch, pl_bv0]
    simp only [Morphism.CaseIter.embed, Morphism.CaseIter.embed_underBinder, ih]
    rw [ITm.underBinder, Chain.batch_rename]
    rfl

omit [HasEff Φ ε] in
theorem embed_linjl (n : Nat) (t : LTm 0) :
    Morphism.CaseIter.embed (linjl n t) = Chain.injl n (Morphism.CaseIter.embed t) := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [linjl, ih, Chain.injl]; rfl

omit [HasEff Φ ε] in
theorem depth_toChain {A L : Ty α} (pc : PChain α Φ B A L) (q : LTm 1) : (pc.toChain q).depth = pc.len := by
  induction pc with
  | nil => rfl
  | cons _ c ih => simp [toChain, Chain.depth, len, ih]

omit [HasEff Φ ε] in
theorem embed_entryTop {A L : Ty α} (pc : PChain α Φ B A L) (q : LTm 1) (a : LTm 0) :
    Morphism.CaseIter.embed (entryTop pc a) = (pc.toChain q).entry (Morphism.CaseIter.embed a) := by
  cases pc with
  | nil => rfl
  | cons dp c => rw [entryTop, embed_linjl, toChain, Chain.entry, depth_toChain]; rfl

theorem toChain_wt {A L R : Ty α} {q : LTm 1} (pc : PChain α Φ B A L)
    (dq : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L) q (.coprod B R)) :
    Chain.WT (Ctx.nil : Ctx Empty (Ty α)) B A R (pc.toChain q) := by
  induction pc with
  | nil => exact .last (Morphism.CaseIter.embed_hasType dq.toHasType)
  | cons dp c ih => exact .cons (Morphism.CaseIter.embed_hasType dp.toHasType) (ih dq)

end Embed

section Runs

variable {B : Ty α} (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ))

omit [HasEff Φ ε] in
theorem mrun_wrapL {A X M' : Ty α} {t : LTm 1} (d : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) t (.coprod B X))
    {req : CVal α Φ A → CCall α Φ} {K : CVal α Φ A → CEvent α Φ → CVal α Φ (.coprod B X)}
    (h : ∀ x, mrun M d (env₀.snoc x) = oneExchange req K x) (x : CVal α Φ A) :
    mrun M (wrapLD (M := M') d) (env₀.snoc x) =
      oneExchange req (fun x e => (Sum.map id Sum.inl (K x e) : CVal α Φ (.coprod B (.coprod X M')))) x := by
  have hx := h x
  simp only [mrun] at hx
  simp only [mrun, wrapLD, LetCase.LocallyNameless.Derivation.denote]
  rw [hx]
  simp only [oneExchange, bind_assoc, pure_bind]
  refine bind_congr fun y => ?_
  rcases K x ⟨(req x).generator, (req x).argument, y⟩ <;> rfl

omit [HasEff Φ ε] in
theorem mrun_wrapR {A X M' : Ty α} {t : LTm 1} (d : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A) t (.coprod B M'))
    {req : CVal α Φ A → CCall α Φ} {K : CVal α Φ A → CEvent α Φ → CVal α Φ (.coprod B M')}
    (h : ∀ x, mrun M d (env₀.snoc x) = oneExchange req K x) (x : CVal α Φ A) :
    mrun M (wrapRD (X := X) d) (env₀.snoc x) =
      oneExchange req (fun x e => (Sum.map id Sum.inr (K x e) : CVal α Φ (.coprod B (.coprod X M')))) x := by
  have hx := h x
  simp only [mrun] at hx
  simp only [mrun, wrapRD, LetCase.LocallyNameless.Derivation.denote]
  rw [hx]
  simp only [oneExchange, bind_assoc, pure_bind]
  refine bind_congr fun y => ?_
  rcases K x ⟨(req x).generator, (req x).argument, y⟩ <;> rfl

omit [HasEff Φ ε] in
theorem mrun_disp {A₁ A₂ T : Ty α} {t₁ t₂ : LTm 1} (d₁ : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A₁) t₁ T)
    (d₂ : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc A₂) t₂ T)
    {req₁ : CVal α Φ A₁ → CCall α Φ} {K₁ : CVal α Φ A₁ → CEvent α Φ → CVal α Φ T}
    {req₂ : CVal α Φ A₂ → CCall α Φ} {K₂ : CVal α Φ A₂ → CEvent α Φ → CVal α Φ T}
    (h₁ : ∀ x, mrun M d₁ (env₀.snoc x) = oneExchange req₁ K₁ x) (h₂ : ∀ x, mrun M d₂ (env₀.snoc x) = oneExchange req₂ K₂ x)
    (s : CVal α Φ (.coprod A₁ A₂)) :
    mrun M (dispD d₁ d₂) (env₀.snoc s) =
      oneExchange (Sum.elim req₁ req₂ : CVal α Φ (.coprod A₁ A₂) → CCall α Φ)
        (fun s e => Sum.elim (K₁ · e) (K₂ · e) s) s := by
  simp only [mrun, dispD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  split
  · rename_i x hs
    have e : s = .inl x := hs
    subst e
    rw [mrun_underBinder, h₁]
    rfl
  · rename_i x hs
    have e : s = .inr x := hs
    subst e
    rw [mrun_underBinder, h₂]
    rfl

end Runs

section Steps

variable {B : Ty α}

theorem steps_splitD {A L : Ty α} (pc : PChain α Φ B A L) (hs : pc.Steps pe) : ∀ {C : Ty α} {r q : LTm 1}
    (dr : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc C) r (.coprod B (.coprod C A)))
    (dq : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L) q (.coprod B (.coprod C A))),
    PhaseOneStep pe dr → PhaseOneStep pe dq → PhaseOneStep pe (splitD dr pc dq) := by
  induction pc with
  | nil =>
    intro C r q dr dq ⟨reqR, KR, hR⟩ ⟨reqQ, KQ, hQ⟩
    exact ⟨_, _, fun ch s => mrun_disp _ dr dq (hR ch) (hQ ch) s⟩
  | @cons A M L p dp c ih =>
    obtain ⟨⟨reqP, KP, hP⟩, hc⟩ := hs
    intro C r q dr dq ⟨reqR, KR, hR⟩ ⟨reqQ, KQ, hQ⟩
    refine ih hc (dispD (wrapLD (M := M) dr) (wrapRD (X := .coprod C A) dp)) (wrapLD dq) ?_ ?_
    · exact ⟨_, _, fun ch s => mrun_disp _ _ _ (mrun_wrapL _ dr (hR ch)) (mrun_wrapR _ dp (hP ch)) s⟩
    · exact ⟨_, _, fun ch x => mrun_wrapL _ dq (hQ ch) x⟩

theorem steps_splitTopD {S L : Ty α} {q : LTm 1} (pc : PChain α Φ B S L)
    (dq : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L) q (.coprod B S)) (hs : pc.Steps pe)
    (hq : PhaseOneStep pe dq) : PhaseOneStep pe (splitTopD pc dq) := by
  cases pc with
  | nil => exact hq
  | @cons _ M _ p dp c =>
    obtain ⟨⟨reqP, KP, hP⟩, hc⟩ := hs
    obtain ⟨reqQ, KQ, hQ⟩ := hq
    exact steps_splitD c hc (wrapRD (X := S) dp) (wrapLD dq)
      ⟨_, _, fun ch x => mrun_wrapR _ dp (hP ch) x⟩ ⟨_, _, fun ch x => mrun_wrapL _ dq (hQ ch) x⟩

omit [HasEff Φ ε] in
theorem enum_state {A L : Ty α} (pc : PChain α Φ B A L) (hE : pc.Enum) {X : Ty α} (hX : IsEnum X) :
    IsEnum (pc.state X) := by
  induction pc generalizing X with
  | nil => exact hX
  | cons _ c ih => exact ih hE.2 (.coprod hX hE.1)

theorem mrun_injD {A L X : Ty α} {t : LTm 0} (pc : PChain α Φ B A L) (d : LDer BoundCtx.nil t X)
    {s : CVal α Φ X} (h : ∀ ch, mrun (choiceModel pe ch) d env₀ = pure s) :
    ∃ s' : CVal α Φ (pc.state X), ∀ ch, mrun (choiceModel pe ch) (injD pc d) env₀ = pure s' := by
  induction pc generalizing X t with
  | nil => exact ⟨s, h⟩
  | @cons A M L p dp c ih =>
    refine ih (.inl (B := M) d) (s := .inl s) fun ch => ?_
    have hc := h ch
    simp only [mrun] at hc
    simp only [mrun, LetCase.LocallyNameless.Derivation.denote]
    rw [hc, pure_bind]
    rfl

theorem mrun_entryD {S L : Ty α} {a : LTm 0} (pc : PChain α Φ B S L) (da : LDer BoundCtx.nil a S)
    {s : CVal α Φ S} (h : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure s) :
    ∃ s' : CVal α Φ (pc.state S), ∀ ch, mrun (choiceModel pe ch) (entryD pc da) env₀ = pure s' := by
  cases pc with
  | nil => exact ⟨s, h⟩
  | @cons _ M _ p dp c =>
    refine mrun_injD c (.inl (B := M) da) (s := .inl s) fun ch => ?_
    have hc := h ch
    simp only [mrun] at hc
    simp only [mrun, LetCase.LocallyNameless.Derivation.denote]
    rw [hc, pure_bind]
    rfl

end Steps

section Main

variable {B : Ty α}

theorem split_oneStep_proof {S L : Ty α} {q : LTm 1} (pc : PChain α Φ B S L)
    (dq : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L) q (.coprod B S)) (hs : pc.Steps pe)
    (hq : PhaseOneStep pe dq) :
    ∃ (b : LTm 1) (db : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc (pc.state S)) b (.coprod B (pc.state S)))
      (req : CVal α Φ (pc.state S) → CCall α Φ)
      (K : CVal α Φ (pc.state S) → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ (pc.state S)),
      Morphism.CaseIter.embed b = (pc.toChain q).split (.bv 0) ∧
        ∀ ch s, mrun (choiceModel pe ch) db (env₀.snoc s) = oneStep req K s := by
  obtain ⟨req, K, h⟩ := steps_splitTopD pc dq hs hq
  exact ⟨_, splitTopD pc dq, req, K, embed_splitTop pc q, h⟩

theorem batched_abortEquiv_iff_obsRuns_proof [DecidableEq α] (hvis : ∀ f : Φ, ¬ IsPure pe f)
    {S S' L L' : Ty α} (hS : IsEnum S) (hS' : IsEnum S')
    (pc : PChain α Φ B S L) (pc' : PChain α Φ B S' L') (hE : pc.Enum) (hE' : pc'.Enum)
    {q q' : LTm 1} (dq : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L) q (.coprod B S))
    (dq' : LDer ((BoundCtx.nil : BoundCtx (Ty α) 0).snoc L') q' (.coprod B S'))
    (hs : pc.Steps pe) (hq : PhaseOneStep pe dq) (hs' : pc'.Steps pe) (hq' : PhaseOneStep pe dq')
    {a a' : LTm 0} (da : LDer BoundCtx.nil a S) (da' : LDer BoundCtx.nil a' S')
    {s₀ : CVal α Φ S} {s₀' : CVal α Φ S'}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure s₀) (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure s₀') :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a) ((pc.toChain q).batch (.bv 0)))
      (.iter (Morphism.CaseIter.embed a') ((pc'.toChain q').batch (.bv 0))) B ↔
    ObsRuns pe BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a) ((pc.toChain q).batch (.bv 0)))
      (.iter (Morphism.CaseIter.embed a') ((pc'.toChain q').batch (.bv 0))) B := by
  rw [← embed_lbatch pc q, ← embed_lbatch pc' q']
  have DL := IDer.iter (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation (batchD pc dq))
  have DL' := IDer.iter (Morphism.CaseIter.derivation da') (Morphism.CaseIter.derivation (batchD pc' dq'))
  have DT := IDer.iter (Morphism.CaseIter.derivation (entryD pc da)) (Morphism.CaseIter.derivation (splitTopD pc dq))
  have DT' := IDer.iter (Morphism.CaseIter.derivation (entryD pc' da'))
    (Morphism.CaseIter.derivation (splitTopD pc' dq'))
  have E : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed (lbatch pc q)))
      (.iter (Morphism.CaseIter.embed (entryTop pc a)) (Morphism.CaseIter.embed (splitTop pc q))) B := by
    rw [embed_lbatch, embed_entryTop pc q, embed_splitTop]
    exact Chain.regroup_abortEquiv (toChain_wt pc dq) (Morphism.CaseIter.embed_hasType da.toHasType)
  have E' : LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed (lbatch pc' q')))
      (.iter (Morphism.CaseIter.embed (entryTop pc' a')) (Morphism.CaseIter.embed (splitTop pc' q'))) B := by
    rw [embed_lbatch, embed_entryTop pc' q', embed_splitTop]
    exact Chain.regroup_abortEquiv (toChain_wt pc' dq') (Morphism.CaseIter.embed_hasType da'.toHasType)
  refine ⟨obsRuns_of_abortEquiv DL DL', fun h => ?_⟩
  have o₁ := obsRuns_of_abortEquiv DT DL E.symm
  have o₂ := obsRuns_of_abortEquiv DL' DT' E'
  have hT : ObsRuns pe BoundCtx.nil
      (.iter (Morphism.CaseIter.embed (entryTop pc a)) (Morphism.CaseIter.embed (splitTop pc q)))
      (.iter (Morphism.CaseIter.embed (entryTop pc' a')) (Morphism.CaseIter.embed (splitTop pc' q'))) B :=
    fun ch htot ρ hρ => (o₁ ch htot ρ hρ).trans ((h ch htot ρ hρ).trans (o₂ ch htot ρ hρ))
  obtain ⟨req, K, hK⟩ := steps_splitTopD pc dq hs hq
  obtain ⟨req', K', hK'⟩ := steps_splitTopD pc' dq' hs' hq'
  obtain ⟨e₀, he⟩ := mrun_entryD pc da ha
  obtain ⟨e₀', he'⟩ := mrun_entryD pc' da' ha'
  have T := iter_abortEquiv_of_obsRuns_oneStep (req := req) (K := K) (req' := req') (K' := K') hvis
    (enum_state pc hE hS) (enum_state pc' hE' hS') (entryD pc da) (entryD pc' da') (splitTopD pc dq)
    (splitTopD pc' dq') he he' hK hK' hT
  exact E.trans (T.trans E'.symm)

end Main

end PChain

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
