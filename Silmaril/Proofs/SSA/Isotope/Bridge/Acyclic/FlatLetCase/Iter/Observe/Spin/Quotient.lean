module

public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Spin.Invert
public import Silmaril.Proofs.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Quotient

/-! # Proofs: observed quotients of loops with a closed silent set -/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

open LetCase.Structural.Finite.Stop.PureAtom (CVal CObs CCall CEvent pending mrun)
open Silmaril.Isotope.Semantics (BoundEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

section Core

variable {B S S' : Type} (req : S → Option (CCall α Φ)) (K : S → CEvent α Φ → B ⊕ S) (stay : S → S)
  (req' : S' → Option (CCall α Φ)) (K' : S' → CEvent α Φ → B ⊕ S') (stay' : S' → S')

/-- The combined request option on `S ⊕ S'`. -/
def reqCS : S ⊕ S' → Option (CCall α Φ) := Sum.elim req req'

/-- The combined continuation on `S ⊕ S'`. -/
def contS : S ⊕ S' → CEvent α Φ → B ⊕ (S ⊕ S')
  | .inl s, e => Sum.map id Sum.inl (K s e)
  | .inr s, e => Sum.map id Sum.inr (K' s e)

/-- The combined silent move. -/
def stayC : S ⊕ S' → S ⊕ S' := Sum.map stay stay'

omit [HasEff Φ ε] in
theorem silentClosed_comb (h : SilentClosed req stay) (h' : SilentClosed req' stay') :
    SilentClosed (reqCS req req') (stayC stay stay') := by
  rintro (x | x) hx
  · exact h x hx
  · exact h' x hx

/-- The outcomes of the combined loop from a state. -/
noncomputable def outCS (v : S ⊕ S') : Set (Except (CCall α Φ) B × FreeMonoid (CEvent α Φ)) :=
  (Silmaril.Elgot.iter (oneStepS (reqCS req req') (contS K K') (stayC stay stay')) v).outcomes

/-- A canonical representative of a state's observation class. -/
noncomputable def repCS (v : S ⊕ S') : S ⊕ S' :=
  Classical.choose (⟨v, rfl⟩ : ∃ w, outCS req K stay req' K' stay' w = outCS req K stay req' K' stay' v)

omit [HasEff Φ ε] in
theorem outCS_repCS (v : S ⊕ S') :
    outCS req K stay req' K' stay' (repCS req K stay req' K' stay' v) = outCS req K stay req' K' stay' v :=
  Classical.choose_spec (⟨v, rfl⟩ : ∃ w, outCS req K stay req' K' stay' w = outCS req K stay req' K' stay' v)

omit [HasEff Φ ε] in
theorem repCS_congr {v w : S ⊕ S'} (h : outCS req K stay req' K' stay' v = outCS req K stay req' K' stay' w) :
    repCS req K stay req' K' stay' v = repCS req K stay req' K' stay' w := by
  unfold repCS
  have key : ∀ (O O' : Set (Except (CCall α Φ) B × FreeMonoid (CEvent α Φ))) (e : O = O')
      (p : ∃ u, outCS req K stay req' K' stay' u = O) (p' : ∃ u, outCS req K stay req' K' stay' u = O'),
      Classical.choose p = Classical.choose p' := by
    intro O O' e p p'
    subst e
    rfl
  exact key _ _ h _ _

/-- The combined step followed by taking representatives of the next state. -/
noncomputable def stepQS (v : S ⊕ S') : CObs α Φ (B ⊕ (S ⊕ S')) :=
  oneStepS (reqCS req req') (contS K K') (stayC stay stay') v >>= fun r =>
    match r with
    | .inl e => pure (.inl e)
    | .inr t => pure (.inr (repCS req K stay req' K' stay' t))

omit [HasEff Φ ε] in
/-- **Key lemma, with silent states.** A step followed by representatives
does not depend on which state of an observation class it starts from. A
silent class moves to the class of silent states. -/
theorem stepQS_repCS (hcl : SilentClosed req stay) (hcl' : SilentClosed req' stay') (v : S ⊕ S') :
    stepQS req K stay req' K' stay' (repCS req K stay req' K' stay' v) = stepQS req K stay req' K' stay' v := by
  have hC := silentClosed_comb req stay req' stay' hcl hcl'
  have h : outCS req K stay req' K' stay' v = outCS req K stay req' K' stay' (repCS req K stay req' K' stay' v) :=
    (outCS_repCS req K stay req' K' stay' v).symm
  obtain ⟨hreq, hcont⟩ := oneStepS_inversion hC h
  unfold stepQS
  cases hv : reqCS req req' v with
  | none =>
    have hr : reqCS req req' (repCS req K stay req' K' stay' v) = none := hreq ▸ hv
    simp only [oneStepS, hv, hr, pure_bind]
    have e : repCS req K stay req' K' stay' (stayC stay stay' (repCS req K stay req' K' stay' v)) =
        repCS req K stay req' K' stay' (stayC stay stay' v) := by
      apply repCS_congr
      unfold outCS
      rw [iter_silent (K := contS K K') hC (hC _ hr), iter_silent (K := contS K K') hC (hC _ hv)]
    rw [e]
  | some c =>
    have hr : reqCS req req' (repCS req K stay req' K' stay' v) = some c := hreq ▸ hv
    simp only [oneStepS, hv, hr, bind_assoc, pure_bind]
    refine bind_congr fun y => ?_
    rcases hcont c hv y with ⟨b, h₁, h₂⟩ | ⟨t, t', h₁, h₂, ht⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂]
      simp only
      rw [repCS_congr req K stay req' K' stay' ht]

omit [HasEff Φ ε] in
theorem iterS_inl (s : S) :
    Silmaril.Elgot.iter (oneStepS req K stay) s =
      Silmaril.Elgot.iter (oneStepS (reqCS req req') (contS K K') (stayC stay stay')) (.inl s) := by
  have := Silmaril.Elgot.LawfulElgotMonad.uniformity (oneStepS req K stay)
    (oneStepS (reqCS req req') (contS K K') (stayC stay stay')) Sum.inl (by
      funext x
      cases hx : req x with
      | none =>
        simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, oneStepS, reqCS, stayC,
          Sum.elim_inl, hx, pure_bind, Sum.map_inr, Sum.map_inl]
      | some c =>
        simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, oneStepS, reqCS, contS,
          Sum.elim_inl, hx, bind_assoc, pure_bind])
  rw [this]
  simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, pure_bind]

omit [HasEff Φ ε] in
theorem iterS_inr (s : S') :
    Silmaril.Elgot.iter (oneStepS req' K' stay') s =
      Silmaril.Elgot.iter (oneStepS (reqCS req req') (contS K K') (stayC stay stay')) (.inr s) := by
  have := Silmaril.Elgot.LawfulElgotMonad.uniformity (oneStepS req' K' stay')
    (oneStepS (reqCS req req') (contS K K') (stayC stay stay')) Sum.inr (by
      funext x
      cases hx : req' x with
      | none =>
        simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, oneStepS, reqCS, stayC,
          Sum.elim_inr, hx, pure_bind, Sum.map_inr]
      | some c =>
        simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, oneStepS, reqCS, contS,
          Sum.elim_inr, hx, bind_assoc, pure_bind])
  rw [this]
  simp only [Silmaril.Elgot.liftPure, Function.comp, Bind.kleisliRight, pure_bind]

end Core

section Syntax

open LetCase.Structural.Finite.Stop.PureAtom (Choice ChoiceTotal choiceModel PureInhabited)

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

/-- Run one of two loop bodies on the combined state, re-injecting next states. -/
def dispatchS (b b' : LTm 1) : LTm 1 :=
  .case (.bv 0) (.case (LetCase.LocallyNameless.Tm.underBinder b) (.inl (.bv 0)) (.inr (.inl (.bv 0))))
    (.case (LetCase.LocallyNameless.Tm.underBinder b') (.inl (.bv 0)) (.inr (.inr (.bv 0))))

/-- The combined step, then the representative of the next state. -/
def dispQS (b b' : LTm 1) (r : LTm 2) : LTm 1 := .case (dispatchS b b') (.inl (.bv 0)) (.inr r)

variable {S S' B : Ty α} {b b' : LetCase.LocallyNameless.Tm Empty Φ 1}

def dispatchSD (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S)) (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S')) :
    LDer (BoundCtx.nil.snoc (.coprod S S')) (dispatchS b b') (.coprod B (.coprod S S')) :=
  .case (A := S) (B := S') .bv
    (.case (A := B) (B := S) (db.underBinder (X := .coprod S S')) (.inl .bv) (.inr (.inl .bv)))
    (.case (A := B) (B := S') (db'.underBinder (X := .coprod S S')) (.inl .bv) (.inr (.inr .bv)))

def dispQSD {r : LTm 2} (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S))
    (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    (dr : LDer ((BoundCtx.nil.snoc (.coprod S S')).snoc (.coprod S S')) r (.coprod S S')) :
    LDer (BoundCtx.nil.snoc (.coprod S S')) (dispQS b b' r) (.coprod B (.coprod S S')) :=
  .case (A := B) (B := .coprod S S') (dispatchSD db db') (.inl .bv) (.inr dr)

variable (M : Isotope.Semantics.InstructionModel (CVal α Φ) Φ (CObs α Φ))

variable {req : CVal α Φ S → Option (CCall α Φ)} {K : CVal α Φ S → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S}
  {stay : CVal α Φ S → CVal α Φ S}
  {req' : CVal α Φ S' → Option (CCall α Φ)} {K' : CVal α Φ S' → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S'}
  {stay' : CVal α Φ S' → CVal α Φ S'}

theorem mrun_dispatchSD (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S))
    (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    (hb : ∀ s, mrun M db (env₀.snoc s) = oneStepS req K stay s)
    (hb' : ∀ s, mrun M db' (env₀.snoc s) = oneStepS req' K' stay' s)
    (ρ : BoundEnv (CVal α Φ) (BoundCtx.nil.snoc (.coprod S S'))) :
    mrun M (dispatchSD db db') ρ = oneStepS (reqCS req req') (contS K K') (stayC stay stay') (ρ 0) := by
  simp only [mrun, dispatchSD, LetCase.LocallyNameless.Derivation.denote, pure_bind]
  split
  · rename_i s hs
    have e : ρ 0 = .inl s := hs
    rw [e, mrun_underBinder, hb]
    cases hx : req s with
    | none => simp only [oneStepS, reqCS, stayC, Sum.elim_inl, hx, pure_bind, Sum.map_inl]; rfl
    | some c =>
      simp only [oneStepS, reqCS, contS, Sum.elim_inl, hx, bind_assoc, pure_bind]
      refine bind_congr fun y => ?_
      rcases K s ⟨c.generator, c.argument, y⟩ <;> rfl
  · rename_i s hs
    have e : ρ 0 = .inr s := hs
    rw [e, mrun_underBinder, hb']
    cases hx : req' s with
    | none => simp only [oneStepS, reqCS, stayC, Sum.elim_inr, hx, pure_bind, Sum.map_inr]; rfl
    | some c =>
      simp only [oneStepS, reqCS, contS, Sum.elim_inr, hx, bind_assoc, pure_bind]
      refine bind_congr fun y => ?_
      rcases K' s ⟨c.generator, c.argument, y⟩ <;> rfl

variable (hS : IsEnum S) (hS' : IsEnum S')

/-- The representative map, as a pure case tree on the combined state. -/
noncomputable def rTmS (req : CVal α Φ S → Option (CCall α Φ)) (K : CVal α Φ S → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S)
    (stay : CVal α Φ S → CVal α Φ S) (req' : CVal α Φ S' → Option (CCall α Φ))
    (K' : CVal α Φ S' → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S') (stay' : CVal α Φ S' → CVal α Φ S') {n : Nat} :
    LTm (n + 1) :=
  realize (.coprod S S') (.coprod S S') (repCS req K stay req' K' stay')

noncomputable def rSD {n : Nat} {β : BoundCtx (Ty α) n} :
    LDer (β.snoc (.coprod S S')) (rTmS req K stay req' K' stay') (.coprod S S') :=
  realizeD (.coprod S S') (.coprod hS hS') (.coprod S S') (.coprod hS hS') (repCS req K stay req' K' stay')

theorem mrun_dispQSD (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S))
    (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    (hb : ∀ s, mrun M db (env₀.snoc s) = oneStepS req K stay s)
    (hb' : ∀ s, mrun M db' (env₀.snoc s) = oneStepS req' K' stay' s)
    (ρ : BoundEnv (CVal α Φ) (BoundCtx.nil.snoc (.coprod S S'))) :
    mrun M (dispQSD db db' (rSD (req := req) (K := K) (stay := stay) (req' := req') (K' := K') (stay' := stay')
      hS hS')) ρ = stepQS req K stay req' K' stay' (ρ 0) := by
  have h0 := mrun_dispatchSD M db db' hb hb' ρ
  simp only [mrun] at h0
  simp only [mrun, dispQSD, LetCase.LocallyNameless.Derivation.denote]
  rw [h0]
  unfold stepQS
  refine bind_congr fun r => ?_
  rcases r with e | t
  · show ((pure e : CObs α Φ (CVal α Φ B)) >>= fun a => pure (Sum.inl a)) = _
    rw [pure_bind]
  · have hr := mrun_realizeD M (.coprod S S') (.coprod hS hS') (.coprod S S') (.coprod hS hS')
      (repCS req K stay req' K' stay') ρ t
    simp only [mrun] at hr
    show (LetCase.LocallyNameless.Derivation.denote (CVal α Φ) M (rSD (req := req) (K := K) (stay := stay)
      (req' := req') (K' := K') (stay' := stay') hS hS') (fun x => x.elim) (ρ.snoc t) >>= fun b => pure (Sum.inr b) :
        CObs α Φ _) = _
    rw [show LetCase.LocallyNameless.Derivation.denote (CVal α Φ) M (rSD (req := req) (K := K) (stay := stay)
      (req' := req') (K' := K') (stay' := stay') hS hS') (fun x => x.elim) (ρ.snoc t) =
        pure (repCS req K stay req' K' stay' t) from hr, pure_bind]

end Syntax

section Main

open LetCase.Structural.Finite.Stop.PureAtom (Choice ChoiceTotal choiceModel PureInhabited)
open LetIter.LocallyNameless renaming Tm → ITm, Derivation → IDer

local notation "LTm" => LetCase.LocallyNameless.Tm Empty Φ
local notation "LDer" => LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α))

variable {S S' B : Ty α} {b b' : LetCase.LocallyNameless.Tm Empty Φ 1}
  {req : CVal α Φ S → Option (CCall α Φ)} {K : CVal α Φ S → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S}
  {stay : CVal α Φ S → CVal α Φ S}
  {req' : CVal α Φ S' → Option (CCall α Φ)} {K' : CVal α Φ S' → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ S'}
  {stay' : CVal α Φ S' → CVal α Φ S'}

/-- **One side's square, observed**, with silent states. -/
theorem side_squareS (hS : IsEnum S) (hS' : IsEnum S') (hcl : SilentClosed req stay)
    (hcl' : SilentClosed req' stay') {T : Ty α} (hT : IsEnum T) {bT : LTm 1}
    (dbT : LDer (BoundCtx.nil.snoc T) bT (.coprod B T))
    {reqT : CVal α Φ T → Option (CCall α Φ)} {KT : CVal α Φ T → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ T}
    {stayT : CVal α Φ T → CVal α Φ T}
    (inj : CVal α Φ T → CVal α Φ S ⊕ CVal α Φ S')
    (hbT : ∀ ch s, mrun (choiceModel pe ch) dbT (env₀.snoc s) = oneStepS reqT KT stayT s)
    (hinj : ∀ s, (oneStepS reqT KT stayT s >>= fun r => match r with
      | .inl e => pure (.inl e) | .inr t => pure (.inr (inj t)) : CObs α Φ (CVal α Φ B ⊕ (CVal α Φ S ⊕ CVal α Φ S'))) =
        oneStepS (reqCS req req') (contS K K') (stayC stay stay') (inj s))
    (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S)) (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    (hb : ∀ ch s, mrun (choiceModel pe ch) db (env₀.snoc s) = oneStepS req K stay s)
    (hb' : ∀ ch s, mrun (choiceModel pe ch) db' (env₀.snoc s) = oneStepS req' K' stay' s) :
    ObsRuns pe (BoundCtx.nil.snoc T)
      (Morphism.CaseIter.embed (stepL bT (realize (.coprod S S') T fun s => repCS req K stay req' K' stay' (inj s))))
      (Morphism.CaseIter.embed (.let₁ (realize (.coprod S S') T fun s => repCS req K stay req' K' stay' (inj s))
        (LetCase.LocallyNameless.Tm.underBinder (dispQS b b' (rTmS req K stay req' K' stay')))))
      (.coprod B (.coprod S S')) := by
  have hX : IsEnum (Ty.coprod S S') := .coprod hS hS'
  refine obsRuns_of_mrun (.case (A := B) (B := T) dbT (.inl .bv)
      (.inr ((realizeD (.coprod S S') hX T hT fun s => repCS req K stay req' K' stay' (inj s)).underBinder (X := T))))
    (.let₁ (realizeD (.coprod S S') hX T hT fun s => repCS req K stay req' K' stay' (inj s))
      ((dispQSD db db' (rSD (req := req) (K := K) (stay := stay) (req' := req') (K' := K') (stay' := stay')
        hS hS')).underBinder (X := T)))
    fun ch _ ρ => ?_
  rw [env_snoc_eq ρ]
  generalize ρ 0 = s
  have hR : mrun (choiceModel pe ch) (.let₁ (realizeD (.coprod S S') hX T hT
      fun s => repCS req K stay req' K' stay' (inj s))
      ((dispQSD db db' (rSD (req := req) (K := K) (stay := stay) (req' := req') (K' := K') (stay' := stay')
        hS hS')).underBinder (X := T)))
      (env₀.snoc s) = stepQS req K stay req' K' stay' (inj s) := by
    have hq := mrun_realizeD (choiceModel pe ch) (.coprod S S') hX T hT
      (fun s => repCS req K stay req' K' stay' (inj s)) env₀ s
    simp only [mrun] at hq
    simp only [mrun, LetCase.LocallyNameless.Derivation.denote]
    rw [hq, pure_bind, mrun_underBinder]
    have hd := mrun_dispQSD (choiceModel pe ch) hS hS' db db' (hb ch) (hb' ch)
      (env₀.snoc (repCS req K stay req' K' stay' (inj s)))
    rw [hd]
    exact stepQS_repCS req K stay req' K' stay' hcl hcl' (inj s)
  rw [hR]
  simp only [mrun, LetCase.LocallyNameless.Derivation.denote]
  rw [show LetCase.LocallyNameless.Derivation.denote (CVal α Φ) (choiceModel pe ch) dbT (fun x => x.elim)
    (env₀.snoc s) = oneStepS reqT KT stayT s from hbT ch s]
  unfold stepQS
  rw [← hinj s, bind_assoc]
  refine bind_congr fun r => ?_
  rcases r with e | t
  · show ((pure e : CObs α Φ (CVal α Φ B)) >>= fun a => pure (Sum.inl a)) = _
    rw [pure_bind, pure_bind]
  · have hq := mrun_realizeD (choiceModel pe ch) (.coprod S S') hX T hT
      (fun s => repCS req K stay req' K' stay' (inj s)) env₀ t
    simp only [mrun] at hq
    show (LetCase.LocallyNameless.Derivation.denote (CVal α Φ) (choiceModel pe ch)
      ((realizeD (.coprod S S') hX T hT fun s => repCS req K stay req' K' stay' (inj s)).underBinder (X := T))
        (fun x => x.elim) ((env₀.snoc s).snoc t) >>= fun b => pure (Sum.inr b) : CObs α Φ _) = _
    rw [mrun_underBinder]
    simp only [mrun]
    rw [hq, pure_bind, pure_bind]

/-- A loop with silent states runs as the Elgot iteration of its step. -/
theorem irun_iter_oneStepS {T : Ty α} {a : LTm 0} {bT : LTm 1} (da : LDer BoundCtx.nil a T)
    (dbT : LDer (BoundCtx.nil.snoc T) bT (.coprod B T)) {reqT : CVal α Φ T → Option (CCall α Φ)}
    {KT : CVal α Φ T → CEvent α Φ → CVal α Φ B ⊕ CVal α Φ T} {stayT : CVal α Φ T → CVal α Φ T}
    {ch : Choice α Φ} {t₀ : CVal α Φ T}
    (ha : mrun (choiceModel pe ch) da env₀ = pure t₀)
    (hb : ∀ s, mrun (choiceModel pe ch) dbT (env₀.snoc s) = oneStepS reqT KT stayT s) :
    irun (choiceModel pe ch) (IDer.iter (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation dbT)) env₀ =
      Silmaril.Elgot.iter (oneStepS reqT KT stayT) t₀ := by
  simp only [irun, LetIter.LocallyNameless.Derivation.denote, Morphism.CaseIter.denote_derivation]
  rw [show LetCase.LocallyNameless.Derivation.denote (CVal α Φ) (choiceModel pe ch) da (fun x => x.elim) env₀ =
    pure t₀ from ha, pure_bind]
  congr 1
  funext x
  rw [show LetCase.LocallyNameless.Derivation.denote (CVal α Φ) (choiceModel pe ch) dbT (fun x => x.elim)
    (env₀.snoc x) = oneStepS reqT KT stayT x from hb x]
  exact bind_pure _

variable [DecidableEq α]

/-- **Observed quotient with silent states, constructed.** -/
theorem iter_abortEquiv_of_obsRuns_oneStepS_proof (hvis : ∀ f : Φ, ¬ IsPure pe f) (hS : IsEnum S)
    (hS' : IsEnum S') {a a' : LTm 0} (da : LDer BoundCtx.nil a S) (da' : LDer BoundCtx.nil a' S')
    (db : LDer (BoundCtx.nil.snoc S) b (.coprod B S)) (db' : LDer (BoundCtx.nil.snoc S') b' (.coprod B S'))
    {s₀ : CVal α Φ S} {s₀' : CVal α Φ S'}
    (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure s₀) (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure s₀')
    (hb : ∀ ch s, mrun (choiceModel pe ch) db (env₀.snoc s) = oneStepS req K stay s)
    (hb' : ∀ ch s, mrun (choiceModel pe ch) db' (env₀.snoc s) = oneStepS req' K' stay' s)
    (hcl : SilentClosed req stay) (hcl' : SilentClosed req' stay')
    (h : ObsRuns pe BoundCtx.nil (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B) :
    LetIter.LocallyNameless.AbortEquiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil
      (.iter (Morphism.CaseIter.embed a) (Morphism.CaseIter.embed b))
      (.iter (Morphism.CaseIter.embed a') (Morphism.CaseIter.embed b')) B := by
  have hpi : PureInhabited (α := α) (Φ := Φ) pe := fun f hf => (hvis f hf).elim
  have htot : ∀ ch : Choice α Φ, ChoiceTotal pe ch := fun _ f hf => (hvis f hf).elim
  have hX : IsEnum (Ty.coprod S S') := .coprod hS hS'
  have hst : outCS req K stay req' K' stay' (.inl s₀) = outCS req K stay req' K' stay' (.inr s₀') := by
    have e := (obsRuns_iff_irun (IDer.iter (Morphism.CaseIter.derivation da) (Morphism.CaseIter.derivation db))
      (IDer.iter (Morphism.CaseIter.derivation da') (Morphism.CaseIter.derivation db'))).mp h (fun _ _ => none)
      (htot _) env₀ (fun i => i.elim0)
    rw [irun_iter_oneStepS da db (ha _) (hb _), irun_iter_oneStepS da' db' (ha' _) (hb' _)] at e
    unfold outCS
    rw [← iterS_inl, ← iterS_inr, e]
  refine iter_abortEquiv_of_obsQuotient hpi (X := .coprod S S') (d := dispQS b b' (rTmS req K stay req' K' stay'))
    (q := realize (.coprod S S') S fun s => repCS req K stay req' K' stay' (.inl s))
    (q' := realize (.coprod S S') S' fun s => repCS req K stay req' K' stay' (.inr s))
    da.toHasType da'.toHasType db.toHasType db'.toHasType
    (realizeD (.coprod S S') hX S hS _).toHasType (realizeD (.coprod S S') hX S' hS' _).toHasType
    (realize_pure _ _ _) (realize_pure _ _ _)
    (dispQSD db db' (rSD (req := req) (K := K) (stay := stay) (req' := req') (K' := K') (stay' := stay')
      hS hS')).toHasType ?_ ?_ ?_
  · exact obsRuns_stepR (realize_pure _ _ _)
      (realizeD (.coprod S S') hX S hS _).toHasType
      (dispQSD db db' (rSD (req := req) (K := K) (stay := stay) (req' := req') (K' := K') (stay' := stay')
        hS hS')).toHasType
      (side_squareS hS hS' hcl hcl' hS db Sum.inl hb (fun s => by
        cases hx : req s with
        | none => simp only [oneStepS, reqCS, stayC, Sum.elim_inl, hx, pure_bind, Sum.map_inl]
        | some c =>
          simp only [oneStepS, reqCS, contS, Sum.elim_inl, hx, bind_assoc, pure_bind]
          refine bind_congr fun y => ?_
          rcases K s ⟨c.generator, c.argument, y⟩ <;> rfl) db db' hb hb')
  · exact obsRuns_stepR (realize_pure _ _ _)
      (realizeD (.coprod S S') hX S' hS' _).toHasType
      (dispQSD db db' (rSD (req := req) (K := K) (stay := stay) (req' := req') (K' := K') (stay' := stay')
        hS hS')).toHasType
      (side_squareS hS hS' hcl hcl' hS' db' Sum.inr hb' (fun s => by
        cases hx : req' s with
        | none => simp only [oneStepS, reqCS, stayC, Sum.elim_inr, hx, pure_bind, Sum.map_inr]
        | some c =>
          simp only [oneStepS, reqCS, contS, Sum.elim_inr, hx, bind_assoc, pure_bind]
          refine bind_congr fun y => ?_
          rcases K' s ⟨c.generator, c.argument, y⟩ <;> rfl) db db' hb hb')
  · refine obsRuns_of_mrun (.let₁ da (realizeD (.coprod S S') hX S hS fun s => repCS req K stay req' K' stay' (.inl s)))
      (.let₁ da' (realizeD (.coprod S S') hX S' hS' fun s => repCS req K stay req' K' stay' (.inr s)))
      fun ch _ ρ => ?_
    have hρ : ρ = env₀ := funext fun i => i.elim0
    subst hρ
    have h₁ := ha ch
    have h₂ := ha' ch
    have q₁ := mrun_realizeD (choiceModel pe ch) (.coprod S S') hX S hS
      (fun s => repCS req K stay req' K' stay' (.inl s)) env₀ s₀
    have q₂ := mrun_realizeD (choiceModel pe ch) (.coprod S S') hX S' hS'
      (fun s => repCS req K stay req' K' stay' (.inr s)) env₀ s₀'
    simp only [mrun] at h₁ h₂ q₁ q₂
    simp only [mrun, LetCase.LocallyNameless.Derivation.denote]
    rw [h₁, h₂, pure_bind, pure_bind, q₁, q₂, repCS_congr req K stay req' K' stay' hst]

end Main

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
