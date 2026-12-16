module

public import Silmaril.SSA.Krishnaswami.Conc.Term.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Model.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Ref.Term.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Term.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The thread trees of the model, with formulas at `fork` and `newlock`. -/
abbrev ThrModelD16.Tr (T : ThrModelD16 I) (X : Type) : Type := Tree (thrSigF 𝔸 T.Fml I.sig).R X

/-- Label terms and regions, with the ghost formers and the formers of threads and locks. -/
inductive CTmD16 (T : ThrModelD16 I) : Ctx S → S.LTy → S.CTy → Type
  /-- the stoup variable `k` -/
  | stoup {Γ : Ctx S} {L : S.LTy} : CTmD16 T Γ L (.lab L)
  | fst {Γ : Ctx S} {L M₁ M₂ : S.LTy} : CTmD16 T Γ L (.lab (.prod M₁ M₂)) → CTmD16 T Γ L (.lab M₁)
  | snd {Γ : Ctx S} {L M₁ M₂ : S.LTy} : CTmD16 T Γ L (.lab (.prod M₁ M₂)) → CTmD16 T Γ L (.lab M₂)
  | pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} :
      CTmD16 T Γ L (.lab M₁) → CTmD16 T Γ L (.lab M₂) → CTmD16 T Γ L (.lab (.prod M₁ M₂))
  | top {Γ : Ctx S} {L : S.LTy} : CTmD16 T Γ L (.lab .top)
  /-- `λx. r` -/
  | lam {Γ : Ctx S} {L : S.LTy} {A : S.Ty} : CTmD16 T (A :: Γ) L .reg → CTmD16 T Γ L (.lab (.arr A))
  /-- `fix s (k'. t)` -/
  | fix {Γ : Ctx S} {L L' M : S.LTy} :
      CTmD16 T Γ L (.lab L') → CTmD16 T Γ (.prod L' M) (.lab M) → CTmD16 T Γ L (.lab M)
  /-- `t(v)` -/
  | app {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      CTmD16 T Γ L (.lab (.arr A)) → Tm S .pure Γ A → CTmD16 T Γ L .reg
  /-- `let x = v; r` -/
  | let_ {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Tm S .pure Γ A → CTmD16 T (A :: Γ) L .reg → CTmD16 T Γ L .reg
  /-- `let x = f(v); r` -/
  | op {Γ : Ctx S} {L : S.LTy} (f : S.EOp) :
      Tm S .pure Γ (S.esrc f) → CTmD16 T (S.etrg f :: Γ) L .reg → CTmD16 T Γ L .reg
  /-- `let (x, y) = v; r` -/
  | letpair {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.prod A B) → CTmD16 T (B :: A :: Γ) L .reg → CTmD16 T Γ L .reg
  | case {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → CTmD16 T (A :: Γ) L .reg → CTmD16 T (B :: Γ) L .reg → CTmD16 T Γ L .reg
  | abort {Γ : Ctx S} {L : S.LTy} : Tm S .pure Γ .zero → CTmD16 T Γ L .reg
  /-- the stoup let `let k' = t; u`, for `u` a label term or a region -/
  | slet {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} :
      CTmD16 T Γ L (.lab M) → CTmD16 T Γ M P → CTmD16 T Γ L P
  /-- `let y = observe (y : A. P); r` -/
  | observe {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : AssnD16 I (A :: Γ)) :
      CTmD16 T (A :: Γ) L .reg → CTmD16 T Γ L .reg
  /-- `let a = fork[P, Q] (k'. r_c); r` -/
  | fork {Γ : Ctx S} {L : S.LTy} (P Q : FmlInD16 T Γ) :
      CTmD16 T Γ (.arr .unit) .reg → CTmD16 T (.base T.tid :: Γ) L .reg → CTmD16 T Γ L .reg
  /-- `join v; r` -/
  | join {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base T.tid) → CTmD16 T Γ L .reg → CTmD16 T Γ L .reg
  /-- `detach v; r` -/
  | detach {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base T.tid) → CTmD16 T Γ L .reg → CTmD16 T Γ L .reg
  /-- `let ℓ = newlock[R]; r` -/
  | newlock {Γ : Ctx S} {L : S.LTy} (R : FmlInD16 T Γ) :
      CTmD16 T (.base T.lck :: Γ) L .reg → CTmD16 T Γ L .reg
  /-- `acquire v; r` -/
  | acquire {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CTmD16 T Γ L .reg → CTmD16 T Γ L .reg
  /-- `release v; r` -/
  | release {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CTmD16 T Γ L .reg → CTmD16 T Γ L .reg
  /-- `destroy v; r` -/
  | destroy {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CTmD16 T Γ L .reg → CTmD16 T Γ L .reg

/-- Where the denotation of a term lives: a tree for each exit of `M`, or one tree. -/
@[reducible]
def CSemD16 (T : ThrModelD16 I) (l : S.LTy) : S.CTy → Type
  | .lab m => I.lab m → T.Tr (I.lab l)
  | .reg => T.Tr (I.lab l)

namespace CTmD16

variable {T : ThrModelD16 I}

/-- `⟦t⟧_γ` and `⟦r⟧_γ` -/
noncomputable def den : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTmD16 T Γ l P → I.env Γ →
    CSemD16 T l P
  | _, _, _, .stoup, _ => fun e => Tree.ret e
  | _, _, _, .fst t, γ => fun e => den t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => den t γ (.inr e)
  | _, _, _, .pair t s, γ => fun e =>
      match e with
      | .inl e => den t γ e
      | .inr e => den s γ e
  | _, _, _, .top, _ => fun e => e.elim
  | _, _, _, .lam r, γ => fun a => den r (γ, a)
  | _, _, _, .fix s t, γ => fun e => Tree.bind (Tree.dagger (den t γ) e) (den s γ)
  | _, _, _, .app t v, γ => den t γ (I.val v γ)
  | _, _, _, .let_ v r, γ => den r (γ, I.val v γ)
  | _, _, _, .op f v r, γ => Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.act f (I.val v γ))) fun a => den r (γ, a)
  | _, _, _, .letpair v r, γ => den r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, γ =>
      match I.val v γ with
      | .inl a => den r₁ (γ, a)
      | .inr b => den r₂ (γ, b)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, γ => fun e => Tree.bind (den u γ e) (den t γ)
  | _, _, .reg, .slet t u, γ => Tree.bind (den u γ) (den t γ)
  | _, _, _, .observe A P r, γ => Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A (P.fam γ))) fun a => den r (γ, a)
  | _, _, _, .fork P Q c r, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .fork (P.at γ, Q.at γ)) fun b =>
        match b with
        | .inl a => den r (γ, T.tidN.of a)
        | .inr _ => Tree.bind (den c γ) fun _ => Tree.stopT
  | _, _, _, .join v r, γ => Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .join (T.tidN.nm (I.val v γ))) fun _ => den r γ
  | _, _, _, .detach v r, γ => Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .detach (T.tidN.nm (I.val v γ))) fun _ => den r γ
  | _, _, _, .newlock R r, γ =>
      Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .newlock (R.at γ)) fun ℓ => den r (γ, T.lckN.of ℓ)
  | _, _, _, .acquire v r, γ => Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .acquire (T.lckN.nm (I.val v γ))) fun _ => den r γ
  | _, _, _, .release v r, γ => Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .release (T.lckN.nm (I.val v γ))) fun _ => den r γ
  | _, _, _, .destroy v r, γ => Tree.bind (Tree.thrOp (S := I.sig) (Fml := T.Fml) .destroy (T.lckN.nm (I.val v γ))) fun _ => den r γ

/-- Two denotations related by a permutation. -/
@[reducible]
def CSemRel (T : ThrModelD16 I) (π : FinPerm 𝔸) (l : S.LTy) :
    (P : S.CTy) → CSemD16 T l P → CSemD16 T l P → Prop
  | .lab _, f, f' => ∀ e, π • f e = f' (π • e)
  | .reg, c, c' => π • c = c'

end CTmD16

end Ref

end SSA
