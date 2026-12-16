module

public import Silmaril.SSA.Krishnaswami.Conc.MetaRules.Thms
public import Silmaril.SSA.DeterministicRule.Defs
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms

/-!
# Outer equations of Neel Krishnaswami's concurrent λ_lab

The term patterns and premises are from *ssa-v2* at
`80df7eaef18731316a51ccf036a32b6eb662b033`, `lean/SSA/Conc/EqLaw.lean`.
See `NOTICES/KrishnaswamiSSA`. This restriction of the pinned derivation
system leaves the two inner effect-transfer rules unchanged.
-/

@[expose] public section

namespace SSA.OuterSoundness

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- All inner laws and the outer schemes with proofs on typed terms.
The two terms must still have partial typings at the same stoup and input. -/
inductive Law (𝓔 : CEffAlg T) (Ax : CAx T) (Ty : CJudg T 𝓔 → Prop) : {Γ : Ctx S} →
    {l : S.LTy} → LTyR T.parts Γ l → CTm T Γ l .reg → CTm T Γ l .reg → CAssn T Γ → Prop
  | inner {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ} : CLaw 𝓔 Ax Ty false L r r' P → Law 𝓔 Ax Ty L r r' P
  /-- `fork-fork` -/
  | forkFork {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (P₁ Q₁ P₂ Q₂ : FmlIn T Γ) (c₁ c₂ : CTm T Γ (.arr .unit) .reg)
      (r : CTm T (.base T.tid :: .base T.tid :: Γ) l .reg) :
      Law 𝓔 Ax Ty L (.fork P₁ Q₁ c₁ (.fork P₂.wk Q₂.wk c₂.wk r))
        (.fork P₂ Q₂ c₂ (.fork P₁.wk Q₁.wk c₁.wk (r.ren Ren.swap))) P₀
  /-- `fork-past`: `let a = fork[P, Q] (k'. c); (d ; x. r) = d ; x. (let a = fork[P, Q] (k'. c); r)`, at `P ∗ F`, for `d`
  local that always ends: it has a type from `F` in the total mode. -/
  | forkPast {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ} {A : S.Ty}
      (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg) {d : CTm T Γ (.arr A) .reg}
      {Ld : LTyR T.parts Γ (.arr A)} {εd : 𝓔.E Γ}
      (r : CTm T (A :: .base T.tid :: Γ) l .reg) :
      d.Local → Ty (.reg .tot Ld d F εd) →
      Law 𝓔 Ax Ty L (.fork P Q c (.slet (.lam r) d.wk))
        (.slet (.lam (.fork P.wk Q.wk c.wk (r.ren Ren.swap))) d) (P.assn.star F)
  /-- `join-join` -/
  | joinJoin {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTm T Γ l .reg) :
      Law 𝓔 Ax Ty L (.join v (.join w r)) (.join w (.join v r)) P₀
  /-- `detach-past`, for `fork` -/
  | detachFork {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (P Q : FmlIn T Γ) (c : CTm T Γ (.arr .unit) .reg)
      (r : CTm T (.base T.tid :: Γ) l .reg) :
      Law 𝓔 Ax Ty L (.detach v (.fork P Q c r)) (.fork P Q c (.detach v.wk r)) P₀
  /-- `detach-past`, for `join` -/
  | detachJoin {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTm T Γ l .reg) :
      Law 𝓔 Ax Ty L (.detach v (.join w r)) (.join w (.detach v r)) P₀
  /-- `detach-past`, for `detach` -/
  | detachDetach {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.tid)) (r : CTm T Γ l .reg) :
      Law 𝓔 Ax Ty L (.detach v (.detach w r)) (.detach w (.detach v r)) P₀
  /-- `detach-past`, for `newlock` -/
  | detachNewlock {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (R : FmlIn T Γ) (r : CTm T (.base T.lck :: Γ) l .reg) :
      Law 𝓔 Ax Ty L (.detach v (.newlock R r)) (.newlock R (.detach v.wk r)) P₀
  /-- `detach-past`, for `acquire` -/
  | detachAcquire {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      Law 𝓔 Ax Ty L (.detach v (.acquire w r)) (.acquire w (.detach v r)) P₀
  /-- `detach-past`, for `release` -/
  | detachRelease {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      Law 𝓔 Ax Ty L (.detach v (.release w r)) (.release w (.detach v r)) P₀
  /-- `detach-past`, for `destroy` -/
  | detachDestroy {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v : Tm S .pure Γ (.base T.tid)) (w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      Law 𝓔 Ax Ty L (.detach v (.destroy w r)) (.destroy w (.detach v r)) P₀
  /-- `newlock-destroy` -/
  | newlockDestroy {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (R : FmlIn T Γ) (r : CTm T Γ l .reg) :
      Law 𝓔 Ax Ty L (.newlock R (.destroy (.var .z) r.wk)) r P₀
  /-- `acquire-release₁`, at the whole lock -/
  | acquireRelease {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {F : CAssn T Γ}
      {m : WithTop ℕ} {O : Finset ℕ} (R : FmlIn T Γ) (v : Tm S .pure Γ (.base T.lck))
      (r : CTm T Γ l .reg) :
      Law 𝓔 Ax Ty L (.acquire v (.release v r)) r
        (((Ref.obsA T Γ m O).star (lockA 1 one_pos (le_refl 1) v R)).star F)
  /-- `acquire-acquire` -/
  | acquireAcquire {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {P₀ : CAssn T Γ}
      (v w : Tm S .pure Γ (.base T.lck)) (r : CTm T Γ l .reg) :
      Law 𝓔 Ax Ty L (.acquire v (.acquire w r)) (.acquire w (.acquire v r)) P₀

/-- An inductive restriction of `CDer`. All typings and all inner equations
are reusable verbatim. At an outer equation every law leaf must be
admitted. The other steps use the original one-step rule relation. -/
inductive Der (Sg : Specs I) (𝓔 : CEffAlg T) (Ax : CAx T) : CJudg T 𝓔 → Prop
  | inner {j} : DeterministicRule.Inner j → CDer Sg 𝓔 Ax j → Der Sg 𝓔 Ax j
  | rule {X : CJudg T 𝓔 → Prop} {c : CRule} {j} :
      c ≠ .law → CStep Sg 𝓔 Ax X c j → (∀ i, X i → Der Sg 𝓔 Ax i) → Der Sg 𝓔 Ax j
  | law {Γ : Ctx S} {l : S.LTy} {L : LTyR T.parts Γ l} {r r' : CTm T Γ l .reg}
      {P : CAssn T Γ} {ε ε' : 𝓔.E Γ} {Ty : CJudg T 𝓔 → Prop} :
      Law 𝓔 Ax Ty L r r' P → (∀ i, Ty i → Der Sg 𝓔 Ax i) →
      Der Sg 𝓔 Ax (.reg .part L r P ε) → Der Sg 𝓔 Ax (.reg .part L r' P ε') →
      Der Sg 𝓔 Ax (.eqReg true L r r' P)

/-- Each admissible heap can also be tested with no lock or thread tokens.
The obligation token may change for this test. -/
def AdmitsEmptyTokens (T : ThrModel I) (U : Set (LPart 𝔸 W T.Fml)) : Prop :=
  ∀ q ∈ U, ∃ o, ((q.1.1, emp), o) ∈ U

/-- Label counterpart of `DeterministicRule.Sequential`. The underlying
base trees can use ghosts, choices and loops. -/
def SequentialLabel {Γ : Ctx S} {l k : S.LTy} (t : CTm T Γ l (.lab k)) : Prop :=
  ∀ γ e, ∃ a : I.T (I.lab l), t.den γ e = Tree.thrF a

open SSA.Std

variable {Γ : Ctx sig} (v : Tm sig .pure Γ (.base .lck)) (R : FmlIn (thr 𝔸) Γ)

/-- Own a whole lock, with no other lock obligations. -/
noncomputable def whole : CAssn (thr 𝔸) Γ :=
  ((Ref.obsA (thr 𝔸) Γ ⊤ ∅).star (lockA 1 one_pos (le_refl 1) v R)).star .emp

/-- Take and immediately release the lock before jumping to the unit exit. -/
noncomputable def roundTrip : CTm (thr 𝔸) Γ (.arr .unit) .reg :=
  .acquire v (.release v (CTm.retUnit (thr 𝔸) Γ))

end SSA.OuterSoundness
