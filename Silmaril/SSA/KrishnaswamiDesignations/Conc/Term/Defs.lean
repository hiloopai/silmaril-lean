module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Term.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Marks.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/Term.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

/-- The thread trees of the model, with formulas at `fork` and `newlock`. -/
abbrev ThrModel.Tr (T : ThrModel I 𝒩) (X : Type) : Type := Tree (thrSigF 𝔸 T.Fml I.sig).R X

/-- Label terms and regions, with the ghost formers and the formers of threads and locks. -/
inductive CTm (T : ThrModel I 𝒩) : (Γ : Ctx S) → Comp Γ → S.LTy → S.CTy → Type
  /-- the stoup variable `k` -/
  | stoup {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} : CTm T Γ ξ L (.lab L)
  | fst {Γ : Ctx S} {ξ : Comp Γ} {L M₁ M₂ : S.LTy} : CTm T Γ ξ L (.lab (.prod M₁ M₂)) → CTm T Γ ξ L
      (.lab M₁)
  | snd {Γ : Ctx S} {ξ : Comp Γ} {L M₁ M₂ : S.LTy} : CTm T Γ ξ L (.lab (.prod M₁ M₂)) → CTm T Γ ξ L
      (.lab M₂)
  | pair {Γ : Ctx S} {ξ : Comp Γ} {L M₁ M₂ : S.LTy} :
      CTm T Γ ξ L (.lab M₁) → CTm T Γ ξ L (.lab M₂) → CTm T Γ ξ L (.lab (.prod M₁ M₂))
  | top {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} : CTm T Γ ξ L (.lab .top)
  /-- `λx. r` -/
  | lam {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} {A : S.Ty} : CTm T (A :: Γ) ξ.c L .reg → CTm T Γ ξ L
      (.lab (.arr A))
  /-- `fix s (k'. t)` -/
  | fix {Γ : Ctx S} {ξ : Comp Γ} {L L' M : S.LTy} :
      CTm T Γ ξ L (.lab L') → CTm T Γ ξ (.prod L' M) (.lab M) → CTm T Γ ξ L (.lab M)
  /-- `t(v)` -/
  | app {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} {A : S.Ty} :
      CTm T Γ ξ L (.lab (.arr A)) → Tm S .pure ξ.ctx A → CTm T Γ ξ L .reg
  /-- `let x = v; r` -/
  | let_ {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} {A : S.Ty} :
      Tm S .pure ξ.ctx A → CTm T (A :: Γ) ξ.c L .reg → CTm T Γ ξ L .reg
  /-- `let x = f(v); r` -/
  | op {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} (f : S.EOp) :
      Tm S .pure ξ.ctx (S.esrc f) → CTm T (S.etrg f :: Γ) ξ.c L .reg → CTm T Γ ξ L .reg
  /-- `let (x, y) = v; r` -/
  | letpair {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure ξ.ctx (.prod A B) → CTm T (B :: A :: Γ) ξ.c.c L .reg → CTm T Γ ξ L .reg
  | case {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure ξ.ctx (.sum A B) → CTm T (A :: Γ) ξ.c L .reg → CTm T (B :: Γ) ξ.c L .reg → CTm T Γ
          ξ L .reg
  | abort {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} : Tm S .pure ξ.ctx .zero → CTm T Γ ξ L .reg
  /-- the stoup let `let k' = t; u`, for `u` a label term or a region -/
  | slet {Γ : Ctx S} {ξ : Comp Γ} {L M : S.LTy} {P : S.CTy} :
      CTm T Γ ξ L (.lab M) → CTm T Γ ξ M P → CTm T Γ ξ L P
  /-- `let ‖y‖ = observe (y : A. P); r`: the variable that it binds is a ghost variable, which
  the values of `r` do not have -/
  | observe {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      CTm T (A :: Γ) ξ.g L .reg → CTm T Γ ξ L .reg
  /-- `let a = fork[P, Q] (k'. r_c); r` -/
  | fork {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} (P Q : FmlIn T Γ) :
      CTm T Γ ξ (.arr .unit) .reg → CTm T (.base T.tid :: Γ) ξ.c L .reg → CTm T Γ ξ L .reg
  /-- `join v; r` -/
  | join {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} :
      Tm S .pure ξ.ctx (.base T.tid) → CTm T Γ ξ L .reg → CTm T Γ ξ L .reg
  /-- `detach v; r` -/
  | detach {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} :
      Tm S .pure ξ.ctx (.base T.tid) → CTm T Γ ξ L .reg → CTm T Γ ξ L .reg
  /-- `let ℓ = newlock[R]; r` -/
  | newlock {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} (R : FmlIn T Γ) :
      CTm T (.base T.lck :: Γ) ξ.c L .reg → CTm T Γ ξ L .reg
  /-- `acquire v; r` -/
  | acquire {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} :
      Tm S .pure ξ.ctx (.base T.lck) → CTm T Γ ξ L .reg → CTm T Γ ξ L .reg
  /-- `release v; r` -/
  | release {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} :
      Tm S .pure ξ.ctx (.base T.lck) → CTm T Γ ξ L .reg → CTm T Γ ξ L .reg
  /-- `destroy v; r` -/
  | destroy {Γ : Ctx S} {ξ : Comp Γ} {L : S.LTy} :
      Tm S .pure ξ.ctx (.base T.lck) → CTm T Γ ξ L .reg → CTm T Γ ξ L .reg

/-- Where the denotation of a term lives: a tree for each exit of `M`, or one tree. -/
@[reducible]
def CSem (T : ThrModel I 𝒩) (l : S.LTy) : S.CTy → Type
  | .lab m => I.lab m → T.Tr (I.lab l)
  | .reg => T.Tr (I.lab l)

namespace CTm

variable {T : ThrModel I 𝒩}

/-- `⟦t⟧_γ` and `⟦r⟧_γ` -/
noncomputable def den : {Γ : Ctx S} → {ξ : Comp Γ} → {l : S.LTy} → {P : S.CTy} → CTm T Γ ξ l P →
    I.env Γ →
    CSem T l P
  | _, _, _, _, .stoup, _ => fun e => Tree.ret e
  | _, _, _, _, .fst t, γ => fun e => den t γ (.inl e)
  | _, _, _, _, .snd t, γ => fun e => den t γ (.inr e)
  | _, _, _, _, .pair t s, γ => fun e =>
      match e with
      | .inl e => den t γ e
      | .inr e => den s γ e
  | _, _, _, _, .top, _ => fun e => e.elim
  | _, _, _, _, .lam r, γ => fun a => den r (γ, a)
  | _, _, _, _, .fix s t, γ => fun e => Tree.bind (Tree.dagger (den t γ) e) (den s γ)
  | _, _, _, _, .app t v, γ => den t γ (I.val v.lg γ)
  | _, _, _, _, .let_ v r, γ => den r (γ, I.val v.lg γ)
  | _, _, _, _, .op f v r, γ =>
    Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v.lg γ))) fun a => den r (γ, a)
  | _, _, _, _, .letpair v r, γ => den r ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2)
  | _, _, _, _, .case v r₁ r₂, γ =>
      match I.val v.lg γ with
      | .inl a => den r₁ (γ, a)
      | .inr b => den r₂ (γ, b)
  | _, _, _, _, .abort v, γ => (I.val v.lg γ).elim
  | _, _, _, .lab _, .slet t u, γ => fun e => Tree.bind (den u γ e) (den t γ)
  | _, _, _, .reg, .slet t u, γ => Tree.bind (den u γ) (den t γ)
  | _, _, _, _, .observe A P r, γ =>
    Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A (P.fam γ))) fun a => den r (γ, a)
  | _, _, _, _, .fork P Q c r, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .fork (P.at γ, Q.at γ)) fun b =>
        match b with
        | .inl a => den r (γ, T.tidN.of a)
        | .inr _ => Tree.bind (den c γ) fun _ => Tree.stopT
  | _, _, _, _, .join v r, γ =>
    Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .join (T.tidN.nm (I.val v.lg γ))) fun _ => den
        r γ
  | _, _, _, _, .detach v r, γ =>
    Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .detach (T.tidN.nm (I.val v.lg γ))) fun _ =>
        den r γ
  | _, _, _, _, .newlock R r, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .newlock (R.at γ)) fun ℓ => den r (γ, T.lckN.of ℓ)
  | _, _, _, _, .acquire v r, γ =>
    Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .acquire (T.lckN.nm (I.val v.lg γ))) fun _ =>
        den r γ
  | _, _, _, _, .release v r, γ =>
    Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .release (T.lckN.nm (I.val v.lg γ))) fun _ =>
        den r γ
  | _, _, _, _, .destroy v r, γ =>
    Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .destroy (T.lckN.nm (I.val v.lg γ))) fun _ =>
        den r γ

/-- Two denotations related by a permutation. -/
@[reducible]
def CSemRel (T : ThrModel I 𝒩) (π : FinPerm 𝔸) (l : S.LTy) :
    (P : S.CTy) → CSem T l P → CSem T l P → Prop
  | .lab _, f, f' => ∀ e, π • f e = f' (π • e)
  | .reg, c, c' => π • c = c'

end CTm

end Ref

end SSA.Designated
