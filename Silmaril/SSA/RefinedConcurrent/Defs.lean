module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRewrite.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaStar.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Ref.Judge.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaThen.Thms
public import Silmaril.SSA.Krishnaswami.Conc.Judg.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaLaw.Thms
public import Silmaril.SSA.Krishnaswami.Std.Eff.Thms
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# Refined concurrent SSA

Extends Neel Krishnaswami's *ssa-v2*, §6.1 of `notes/concurrent/theorems.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-refined-concurrent.md`.
-/

@[expose] public section

namespace SSA.RefinedConcurrent

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Keep all of Krishnaswami's standard specifications except the postcondition
    of read. It now guarantees nothing about the value or the resource. -/
noncomputable def weakRead (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Specs (Std.model 𝔸) :=
  { Std.specs 𝔸 with
    sp
      | .read => { Std.readSpec with post := fun _ _ _ => Set.univ, post_smul := fun _ _ _ _ _ _ => trivial }
      | f => (Std.specs 𝔸).sp f }

/-- Count consecutive reads, looking through jumps to abstractions.
    Other constructors end the count. -/
def reads : {Γ : Ctx Std.sig} → {l : Std.sig.LTy} → {P : Std.sig.CTy} →
    CTm (Std.thr 𝔸) Γ l P → Nat
  | _, _, _, .lam r => reads r
  | _, _, _, .app t _ => reads t
  | _, _, _, .op .read _ r => reads r + 1
  | _, _, _, _ => 0

variable {Γ : Ctx Std.sig}

/-- Read a cell and jump to the stoup with unit. -/
def readJump (v : Tm Std.sig .pure Γ (.base .loc)) : CTm (Std.thr 𝔸) Γ (.arr .unit) .reg :=
  .op Std.SEOp.read v (.app .stoup .unit)

/-- The owned heap cell containing zero. -/
noncomputable def owned (v : Tm Std.sig .pure Γ (.base .loc)) : CAssn (Std.thr 𝔸) Γ :=
  liftA (Std.thr 𝔸) (Std.pt v (Std.numT 0))

end

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Ref.Model 𝔸 S W} {T : ThrModel I} {Γ Δ : Ctx S} {l k : S.LTy} {P : S.CTy}

/-- Every exit in the old stoup already promises the additional resource fact. -/
def Promises (M : LTyR T.parts Γ k) (A : CAssn T Γ) : Prop :=
  ∀ γ a, M.at γ a ⊆ A.sat γ

/-- Derivations may use any pinned rule. At ro-inv the old exit domains
    must entail the invariant. The new separating frame is unrestricted. -/
inductive Checked (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) : CJudg T 𝓔 → Prop
  | step {c : CRule} {j : CJudg T 𝓔} {X : CJudg T 𝓔 → Prop} :
      c ≠ .roInv → CStep Sg 𝓔 Ax X c j → (∀ i, X i → Checked Sg 𝓔 Ax i) → Checked Sg 𝓔 Ax j
  | ro {Γ : Ctx S} {k : S.LTy} {M : LTyR T.parts Γ k} {r : CTm T Γ k .reg} {μ : Mode}
      {Q : CAssn T Γ} {ε : 𝓔.E Γ} (A F : CAssn T Γ) (δ : 𝓔.E Γ) :
      𝓔.pred .ro ε → Promises M A → Checked Sg 𝓔 Ax (.reg μ M r Q ε) →
      Checked Sg 𝓔 Ax (.reg μ (((M.and A).star F).seq (𝓔.fx δ)) r ((Q.and A).star F) (𝓔.seq ε δ))

/-! ## Revised concurrent typing

The changed rules and ceiling adapt Neel Krishnaswami’s *ssa-v2*, decisions
41–43, `lean/SSA/Conc/Rules.lean` and `Ref/Assn.lean` at `711cf0c`.
Silmaril adds the two switches and a mode-sensitive analogue of `CTm.Sim`.
Compare Krishnaswami’s `Conc/MetaSimAt.lean` and `MetaEtaVal.lean` at
`c046b5a` for local agreement and value replacement without inhale.
-/

/-- Krishnaswami's strongest pure consequence of the precondition. -/
noncomputable def ceil (P : CAssn T Γ) : CAssn T Γ :=
  .pure (fun γ => (P.sat γ).Nonempty) fun π γ ⟨w, h⟩ => ⟨π • w, P.smul_mem π γ w h⟩

/-- Switch only the child premise to compare decisions 41 and 43. -/
noncomputable def child (share : Bool) (P Q : FmlIn T Γ) (F : CAssn T Γ) : CAssn T Γ :=
  let start := (Ref.obsA T Γ Q.lv ∅).star P.assn
  if share then start.and (ceil (P.assn.star F)) else start

/-- Reuse the original rules apart from the cases listed below. The second
    switch admits effect transfer along equations. -/
def inherited (eqfx : Bool) : CRule → Bool
  | .eqEffectReg | .eqEffectLab => eqfx
  | .subLab | .narrowLab | .narrowReg | .exhale | .observe | .fork
  | .forkTotal | .newlock | .acquire | .acquire1 | .release | .destroy
  | .eqSubLab | .eqNarrowLab | .eqNarrowReg | .congExhale | .congObserve | .congFork
  | .congNewlock | .congAcquire | .congRelease | .congDestroy => false
  | _ => true

/-- Neel Krishnaswami's concurrent typing rules at decision 43, sharing
    unchanged steps with the original calculus. The equation fragment
    includes the updated congruences. See the guide for its scope. -/
inductive Updated (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) (share eqfx : Bool) :
    CJudg T 𝓔 → Prop
  | step {c : CRule} {j : CJudg T 𝓔} {X : CJudg T 𝓔 → Prop} :
      inherited eqfx c → CStep Sg 𝓔 Ax X c j → (∀ i, X i → Updated Sg 𝓔 Ax share eqfx i) →
      Updated Sg 𝓔 Ax share eqfx j
  | subLab (μ : Mode) {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {M M' : LTyR T.parts Γ k}
      {t : CTm T Γ l (.lab k)} : Updated Sg 𝓔 Ax share eqfx (.lab μ L t M) → SubDRev M M' →
      Updated Sg 𝓔 Ax share eqfx (.lab μ L t M')
  | narrowLab (μ : Mode) {Γ : Ctx S} {l k : S.LTy} {L L' : LTyR T.parts Γ l} {M : LTyR T.parts Γ k}
      {t : CTm T Γ l (.lab k)} : Updated Sg 𝓔 Ax share eqfx (.lab μ L t M) → SubDRev L' L →
      Updated Sg 𝓔 Ax share eqfx (.lab μ L' t M)
  | narrowReg (μ : Mode) {Γ : Ctx S} {l : S.LTy} {L L' : LTyR T.parts Γ l} {P : CAssn T Γ}
      {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      Updated Sg 𝓔 Ax share eqfx (.reg μ L r P ε) → SubDRev L' L → Updated Sg 𝓔 Ax share eqfx (.reg μ L' r P ε)
  | exhale (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {r : CTm T (A :: Γ) l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) :
      (∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Determinate) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L.wk r (F.wk.and (Assn.eqTop e)) (𝓔.wk ε)) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L (.exhale A P r) ((liftA T (P.subst e)).star F) (𝓔.seq 𝓔.exhale ε))
  | observe (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty} {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {r : CTm T (A :: Γ) l .reg} {ε : 𝓔.E Γ} (e : Tm S .pure Γ A) :
      (∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L.wk r (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)) (𝓔.wk ε)) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L (.observe A P r) ((liftA T (P.subst e)).star F) (𝓔.seq 𝓔.observe ε))
  | fork {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ} {F : CAssn T Γ}
      {φ : Fx} {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
      {εc ε : 𝓔.E Γ} :
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      Updated Sg 𝓔 Ax share eqfx (.reg .part (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c
        (child share P Q F) εc) →
      Updated Sg 𝓔 Ax share eqfx (.reg .part L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε)) →
      Updated Sg 𝓔 Ax share eqfx (.reg .part L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε)))
  | forkTotal {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ} {F : CAssn T Γ}
      {φ : Fx} {c : CTm T Γ (.arr .unit) .reg} {r : CTm T (.base T.tid :: Γ) l .reg}
      {εc ε : 𝓔.E Γ} :
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (P.at γ), NoHeld p) →
      Updated Sg 𝓔 Ax share eqfx (.reg .tot (.arr .unit ((Ref.obsA T (.unit :: Γ) Q.lv ∅).star Q.wk.assn) φ) c
        (child share P Q F) εc) →
      Updated Sg 𝓔 Ax share eqfx (.reg .tot L.wk r ((handle (.var .z) Q.wk).star F.wk) (𝓔.wk ε)) →
      Updated Sg 𝓔 Ax share eqfx (.reg .tot L (.fork P Q c r) (P.assn.star F) (𝓔.seq 𝓔.fork (𝓔.par εc ε)))
  | newlock (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ} {F : CAssn T Γ}
      {r : CTm T (.base T.lck :: Γ) l .reg} {ε : 𝓔.E Γ} :
      (∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ)) →
      (μ = .tot → ∀ γ, ((R.assn.star F).sat γ).Nonempty → ∀ p ∈ T.sem (R.at γ), NoHeld p) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L.wk r ((lockARev 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)
        (𝓔.wk ε)) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L (.newlock R r) (R.assn.star F) (𝓔.seq 𝓔.newlock ε))
  | acquire (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {ε : 𝓔.E Γ} : (μ = .tot → Below R.lv m O) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L r ((((Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
        (heldARev x hx hx' v R)).star F) ε) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L (.acquire v r) (((Ref.obsA T Γ m O).star (lockARev x hx hx' v R)).star F)
        (𝓔.seq (𝓔.acquire v) ε))
  | acquire1 (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {ε : 𝓔.E Γ} : (μ = .tot → Below R.lv m O) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L r ((((Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
        (heldARev 1 one_pos (le_refl 1) v R)).star F) ε) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L (.acquire v r)
        (((Ref.obsA T Γ m O).star (lockARev 1 one_pos (le_refl 1) v R)).star F)
        (𝓔.seq (𝓔.acquire1 v) ε))
  | release (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} {ε : 𝓔.E Γ} :
      (μ = .tot → ∀ γ, ∀ p ∈ T.sem (R.at γ), NoHeld p) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L r (((Ref.obsA T Γ m (O.erase R.lv)).star (lockARev x hx hx' v R)).star F) ε) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L (.release v r)
        ((((Ref.obsA T Γ m O).star R.assn).star (heldARev x hx hx' v R)).star F)
        (𝓔.seq (𝓔.release v) ε))
  | destroy (μ : Mode)
      {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ} {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r : CTm T Γ l .reg} {ε : 𝓔.E Γ} :
      Updated Sg 𝓔 Ax share eqfx (.reg μ L r (R.assn.star F) ε) →
      Updated Sg 𝓔 Ax share eqfx (.reg μ L (.destroy v r) ((lockARev 1 one_pos (le_refl 1) v R).star F)
        (𝓔.seq (𝓔.destroy v) ε))
  | eqSubLab {b : Bool} {Γ : Ctx S} {l k : S.LTy} {L : LTyR T.parts Γ l} {t t' : CTm T Γ l (.lab k)}
      {M M' : LTyR T.parts Γ k} : Updated Sg 𝓔 Ax share eqfx (.eqLab b L t t' M) → SubDRev M M' →
      Updated Sg 𝓔 Ax share eqfx (.eqLab b L t t' M')
  | eqNarrowLab {b : Bool} {Γ : Ctx S} {l k : S.LTy} {L L' : LTyR T.parts Γ l}
      {t t' : CTm T Γ l (.lab k)}
      {M : LTyR T.parts Γ k} : Updated Sg 𝓔 Ax share eqfx (.eqLab b L t t' M) → SubDRev L' L →
      Updated Sg 𝓔 Ax share eqfx (.eqLab b L' t t' M)
  | eqNarrowReg {b : Bool} {Γ : Ctx S} {l : S.LTy} {L L' : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ} : Updated Sg 𝓔 Ax share eqfx (.eqReg b L r r' P) → SubDRev L' L →
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L' r r' P)
  | congExhale {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {r r' : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Determinate) →
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L.wk r r' (F.wk.and (Assn.eqTop e))) →
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L (.exhale A P r) (.exhale A P r') ((liftA T (P.subst e)).star F))
  | congObserve {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {A : S.Ty}
      {P : Assn I (A :: Γ)}
      {F : CAssn T Γ} {r r' : CTm T (A :: Γ) l .reg} (e : Tm S .pure Γ A) :
      (∀ γ, (((liftA T (P.subst e)).star F).sat γ).Nonempty → (P.fam γ).Functional) →
      Updated Sg 𝓔 Ax share eqfx
        (.eqReg b L.wk r r' (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e))) →
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L (.observe A P r) (.observe A P r') ((liftA T (P.subst e)).star F))
  | congFork {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P Q : FmlIn T Γ}
      {F : CAssn T Γ}
      {φ : Fx} {c c' : CTm T Γ (.arr .unit) .reg} {r r' : CTm T (.base T.tid :: Γ) l .reg} :
      (∀ γ, ((P.assn.star F).sat γ).Nonempty → Precise T.sem (P.at γ)) →
      Updated Sg 𝓔 Ax share eqfx (.eqReg b (.arr .unit ((obsAny T (.unit :: Γ)).star Q.wk.assn) φ) c c'
        (child share P Q F)) →
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L.wk r r' ((handle (.var .z) Q.wk).star F.wk)) →
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L (.fork P Q c r) (.fork P Q c' r') (P.assn.star F))
  | congNewlock {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ}
      {F : CAssn T Γ}
      {r r' : CTm T (.base T.lck :: Γ) l .reg} :
      (∀ γ, ((R.assn.star F).sat γ).Nonempty → Precise T.sem (R.at γ)) →
      Updated Sg 𝓔 Ax share eqfx
        (.eqReg b L.wk r r' ((lockARev 1 one_pos (le_refl 1) (.var .z) R.wk).star F.wk)) →
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L (.newlock R r) (.newlock R r') (R.assn.star F))
  | congAcquire {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ}
      {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L r r' ((((Ref.obsA T Γ m (insert R.lv O)).star R.assn).star
        (heldARev x hx hx' v R)).star F)) →
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L (.acquire v r) (.acquire v r')
        (((Ref.obsA T Γ m O).star (lockARev x hx hx' v R)).star F))
  | congRelease {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ}
      {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} {m : WithTop ℕ} {O : Finset ℕ}
      {x : ℚ} {hx : 0 < x} {hx' : x ≤ 1} :
      Updated Sg 𝓔 Ax share eqfx
        (.eqReg b L r r' (((Ref.obsA T Γ m (O.erase R.lv)).star (lockARev x hx hx' v R)).star F)) →
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L (.release v r) (.release v r')
        ((((Ref.obsA T Γ m O).star R.assn).star (heldARev x hx hx' v R)).star F))
  | congDestroy {b : Bool} {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {R : FmlIn T Γ}
      {F : CAssn T Γ}
      {v : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} :
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L r r' (R.assn.star F)) →
      Updated Sg 𝓔 Ax share eqfx (.eqReg b L (.destroy v r) (.destroy v r')
        ((lockARev 1 one_pos (le_refl 1) v R).star F))

/-- Equality of values at environments admitted by the assertion. -/
def EqualAt (D : CAssn T Γ) {A : S.Ty} (v w : Tm S .pure Γ A) : Prop :=
  ∀ γ, (D.sat γ).Nonempty → I.val v γ = I.val w γ

/-- Equality of the entire family at each admitted environment. -/
def FamilyAt (D : CAssn T Γ) {A : S.Ty} (U V : Assn I (A :: Γ)) : Prop :=
  ∀ γ, (D.sat γ).Nonempty → ∀ a, U.sat (γ, a) = V.sat (γ, a)

/-- The tokens use formula identity, so equality of their meanings alone
    would be insufficient. -/
def FormulaAt (D : CAssn T Γ) (U V : FmlIn T Γ) : Prop :=
  U.lv = V.lv ∧ ∀ γ, (D.sat γ).Nonempty → U.at γ = V.at γ

/-- Structural agreement on the environments of D. In total mode
    a changed inhale must be available everywhere. -/
inductive Agree (ν : Mode) : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} →
    CAssn T Γ → CTm T Γ l P → CTm T Γ l P → Prop
  | stoup {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} :
      Agree ν D ((.stoup) : CTm T Γ l (.lab l)) .stoup
  | fst {Γ : Ctx S} {D : CAssn T Γ} {l M₁ M₂ : S.LTy} {t t' : CTm T Γ l (.lab (.prod M₁ M₂))} :
      Agree ν D t t' → Agree ν D (.fst t) (.fst t')
  | snd {Γ : Ctx S} {D : CAssn T Γ} {l M₁ M₂ : S.LTy} {t t' : CTm T Γ l (.lab (.prod M₁ M₂))} :
      Agree ν D t t' → Agree ν D (.snd t) (.snd t')
  | pair {Γ : Ctx S} {D : CAssn T Γ} {l M₁ M₂ : S.LTy} {t t' : CTm T Γ l (.lab M₁)}
      {s s' : CTm T Γ l (.lab M₂)} :
      Agree ν D t t' → Agree ν D s s' → Agree ν D (.pair t s) (.pair t' s')
  | top {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} :
      Agree ν D ((.top) : CTm T Γ l (.lab .top)) .top
  | lam {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {A : S.Ty} {r r' : CTm T (A :: Γ) l .reg} :
      Agree ν D.wk r r' → Agree ν D (.lam r) (.lam r')
  | fix {Γ : Ctx S} {D : CAssn T Γ} {l l' M : S.LTy} {s s' : CTm T Γ l (.lab l')}
      {t t' : CTm T Γ (.prod l' M) (.lab M)} :
      Agree ν D s s' → Agree ν D t t' → Agree ν D (.fix s t) (.fix s' t')
  | app {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {A : S.Ty} {t t' : CTm T Γ l (.lab (.arr A))}
      {v v' : Tm S .pure Γ A} :
      Agree ν D t t' → EqualAt D v v' → Agree ν D (.app t v) (.app t' v')
  | let_ {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {A : S.Ty} {v v' : Tm S .pure Γ A}
      {r r' : CTm T (A :: Γ) l .reg} :
      EqualAt D v v' → Agree ν D.wk r r' → Agree ν D (.let_ v r) (.let_ v' r')
  | op {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} (f : S.EOp) {v v' : Tm S .pure Γ (S.esrc f)}
      {r r' : CTm T (S.etrg f :: Γ) l .reg} :
      EqualAt D v v' → Agree ν D.wk r r' → Agree ν D (.op f v r) (.op f v' r')
  | letpair {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {A B : S.Ty} {v v' : Tm S .pure Γ (.prod A B)}
      {r r' : CTm T (B :: A :: Γ) l .reg} :
      EqualAt D v v' → Agree ν D.wk.wk r r' → Agree ν D (.letpair v r) (.letpair v' r')
  | case {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {A B : S.Ty} {v v' : Tm S .pure Γ (.sum A B)}
      {r₁ r₁' : CTm T (A :: Γ) l .reg} {r₂ r₂' : CTm T (B :: Γ) l .reg} :
      EqualAt D v v' → Agree ν D.wk r₁ r₁' → Agree ν D.wk r₂ r₂' → Agree ν D (.case v r₁ r₂) (.case v' r₁' r₂')
  | abort {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {v v' : Tm S .pure Γ .zero} :
      EqualAt D v v' → Agree ν D ((.abort v) : CTm T Γ l .reg) (.abort v')
  | slet {Γ : Ctx S} {D : CAssn T Γ} {l M : S.LTy} {P : S.CTy} {t t' : CTm T Γ l (.lab M)} {u u' : CTm T Γ M P} :
      Agree ν D t t' → Agree ν D u u' → Agree ν D (.slet t u) (.slet t' u')
  | inhale {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} (A : S.Ty) {Q Q' : Assn I (A :: Γ)}
      {r r' : CTm T (A :: Γ) l .reg} :
      FamilyAt D Q Q' → (ν = .tot → Q = Q' ∨ Q'.Avail) → Agree ν D.wk r r' → Agree ν D (.inhale A Q r) (.inhale A Q' r')
  | exhale {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} (A : S.Ty) {Q Q' : Assn I (A :: Γ)}
      {r r' : CTm T (A :: Γ) l .reg} :
      FamilyAt D Q Q' → Agree ν D.wk r r' → Agree ν D (.exhale A Q r) (.exhale A Q' r')
  | observe {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} (A : S.Ty) {Q Q' : Assn I (A :: Γ)}
      {r r' : CTm T (A :: Γ) l .reg} :
      FamilyAt D Q Q' → Agree ν D.wk r r' → Agree ν D (.observe A Q r) (.observe A Q' r')
  | new {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {r r' : CTm T (.base I.loc :: Γ) l .reg} :
      Agree ν D.wk r r' → Agree ν D (.new r) (.new r')
  | fork {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {P P' : FmlIn T Γ} {Q Q' : FmlIn T Γ}
      {c c' : CTm T Γ (.arr .unit) .reg} {r r' : CTm T (.base T.tid :: Γ) l .reg} :
      FormulaAt D P P' → FormulaAt D Q Q' → Agree ν D c c' → Agree ν D.wk r r' → Agree ν D (.fork P Q c r) (.fork P' Q' c' r')
  | join {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.tid)} {r r' : CTm T Γ l .reg} :
      EqualAt D v v' → Agree ν D r r' → Agree ν D (.join v r) (.join v' r')
  | detach {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.tid)} {r r' : CTm T Γ l .reg} :
      EqualAt D v v' → Agree ν D r r' → Agree ν D (.detach v r) (.detach v' r')
  | newlock {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {R R' : FmlIn T Γ} {r r' : CTm T (.base T.lck :: Γ) l .reg} :
      FormulaAt D R R' → Agree ν D.wk r r' → Agree ν D (.newlock R r) (.newlock R' r')
  | acquire {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} :
      EqualAt D v v' → Agree ν D r r' → Agree ν D (.acquire v r) (.acquire v' r')
  | release {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} :
      EqualAt D v v' → Agree ν D r r' → Agree ν D (.release v r) (.release v' r')
  | destroy {Γ : Ctx S} {D : CAssn T Γ} {l : S.LTy} {v v' : Tm S .pure Γ (.base T.lck)} {r r' : CTm T Γ l .reg} :
      EqualAt D v v' → Agree ν D r r' → Agree ν D (.destroy v r) (.destroy v' r')

/-- Inspect all inhale annotations, including under binders. -/
def EveryInhale (c : ∀ {Γ : Ctx S} {A : S.Ty}, Assn I (A :: Γ) → Prop) :
    {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → Prop
  | _, _, _, .inhale _ U r => c U ∧ EveryInhale c r
  | _, _, _, .stoup | _, _, _, .top | _, _, _, .abort _ => True
  | _, _, _, .pair s t | _, _, _, .fix s t | _, _, _, .slet s t
  | _, _, _, .case _ s t | _, _, _, .fork _ _ s t => EveryInhale c s ∧ EveryInhale c t
  | _, _, _, .fst t | _, _, _, .snd t | _, _, _, .lam t | _, _, _, .app t _
  | _, _, _, .let_ _ t | _, _, _, .letpair _ t | _, _, _, .op _ _ t
  | _, _, _, .exhale _ _ t | _, _, _, .observe _ _ t | _, _, _, .new t
  | _, _, _, .join _ t | _, _, _, .detach _ t | _, _, _, .newlock _ t
  | _, _, _, .acquire _ t | _, _, _, .release _ t | _, _, _, .destroy _ t => EveryInhale c t

/-- Every inhale annotation is globally available. -/
def Available (r : CTm T Γ l P) : Prop := EveryInhale (fun U => U.Avail) r

/-- Krishnaswami's hypothesis for local value substitution. -/
def NoInhale (r : CTm T Γ l P) : Prop := EveryInhale (fun _ => False) r

end SSA.RefinedConcurrent
