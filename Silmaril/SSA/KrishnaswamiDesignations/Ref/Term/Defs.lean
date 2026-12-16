module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Term.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Assn.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Term.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]

/-- Label terms and regions, with the ghost formers. -/
inductive RTm (I : Interpretation 𝔸 𝒟 W) : Ctx S → S.LTy → S.CTy → Type
  /-- the stoup variable `k` -/
  | stoup {Γ : Ctx S} {L : S.LTy} : RTm I Γ L (.lab L)
  | fst {Γ : Ctx S} {L M₁ M₂ : S.LTy} : RTm I Γ L (.lab (.prod M₁ M₂)) → RTm I Γ L (.lab M₁)
  | snd {Γ : Ctx S} {L M₁ M₂ : S.LTy} : RTm I Γ L (.lab (.prod M₁ M₂)) → RTm I Γ L (.lab M₂)
  | pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} :
      RTm I Γ L (.lab M₁) → RTm I Γ L (.lab M₂) → RTm I Γ L (.lab (.prod M₁ M₂))
  | top {Γ : Ctx S} {L : S.LTy} : RTm I Γ L (.lab .top)
  /-- `λx. r` -/
  | lam {Γ : Ctx S} {L : S.LTy} {A : S.Ty} : RTm I (A :: Γ) L .reg → RTm I Γ L (.lab (.arr A))
  /-- `fix s (k'. t)` -/
  | fix {Γ : Ctx S} {L L' M : S.LTy} :
      RTm I Γ L (.lab L') → RTm I Γ (.prod L' M) (.lab M) → RTm I Γ L (.lab M)
  /-- `t(v)` -/
  | app {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      RTm I Γ L (.lab (.arr A)) → Tm S .pure Γ A → RTm I Γ L .reg
  /-- `let x = v; r` -/
  | let_ {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Tm S .pure Γ A → RTm I (A :: Γ) L .reg → RTm I Γ L .reg
  /-- `let x = f(v); r` -/
  | op {Γ : Ctx S} {L : S.LTy} (f : S.EOp) :
      Tm S .pure Γ (S.esrc f) → RTm I (S.etrg f :: Γ) L .reg → RTm I Γ L .reg
  /-- `let (x, y) = v; r` -/
  | letpair {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.prod A B) → RTm I (B :: A :: Γ) L .reg → RTm I Γ L .reg
  | case {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → RTm I (A :: Γ) L .reg → RTm I (B :: Γ) L .reg → RTm I Γ L .reg
  | abort {Γ : Ctx S} {L : S.LTy} : Tm S .pure Γ .zero → RTm I Γ L .reg
  /-- the stoup let `let k' = t; u`, for `u` a label term or a region -/
  | slet {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} :
      RTm I Γ L (.lab M) → RTm I Γ M P → RTm I Γ L P
  /-- `let y = inhale (y : A. P); r` -/
  | inhale {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      RTm I (A :: Γ) L .reg → RTm I Γ L .reg
  /-- `let y = exhale (y : A. P); r` -/
  | exhale {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      RTm I (A :: Γ) L .reg → RTm I Γ L .reg
  /-- `let y = observe (y : A. P); r` -/
  | observe {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      RTm I (A :: Γ) L .reg → RTm I Γ L .reg
  /-- `let x = new; r` -/
  | new {Γ : Ctx S} {L : S.LTy} : RTm I (.base I.loc :: Γ) L .reg → RTm I Γ L .reg
  /-- `let (x, y) = par (k₁. r₁) (k₂. r₂); r` (lab-assertions-par.md 1.1) -/
  | par {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      RTm I Γ (.arr A) .reg → RTm I Γ (.arr B) .reg → RTm I (B :: A :: Γ) L .reg → RTm I Γ L .reg

/-- Where the denotation of a term lives: a tree for each exit of `M`, or one tree. -/
@[reducible]
def Sem (I : Interpretation 𝔸 𝒟 W) (l : S.LTy) : S.CTy → Type
  | .lab m => I.lab m → I.T (I.lab l)
  | .reg => I.T (I.lab l)

namespace Interpretation

variable (I : Interpretation 𝔸 𝒟 W)

/-- The tree of an action at an argument. -/
noncomputable def act (f : S.EOp) (a : I.ty (S.esrc f)) : I.T (I.ty (S.etrg f)) :=
  actT (S₀ := actSigOf S I.base) (El := TyDen I.base) (W := W) ⟨f, a⟩

/-- The tree `inhale(𝓟) ▹ ret`. -/
noncomputable def inhale (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) : I.T (I.ty A) :=
  inhaleT (actSigOf S I.base) A 𝓟

noncomputable def exhale (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) : I.T (I.ty A) :=
  exhaleT (actSigOf S I.base) A 𝓟

noncomputable def observe (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) : I.T (I.ty A) :=
  observeT (actSigOf S I.base) A 𝓟

/-- The tree `new ▹ ret`. -/
noncomputable def new : I.T 𝔸 := newT 𝔸 (actSigOf S I.base) (TyDen I.base) W

theorem smul_act (π : FinPerm 𝔸) (f : S.EOp) (a : I.ty (S.esrc f)) :
    π • I.act f a = I.act f (π • a) :=
  Tree.smul_op π _

theorem smul_inhale (π : FinPerm 𝔸) (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) :
    π • I.inhale A 𝓟 = I.inhale A (π • 𝓟) :=
  Tree.smul_op π _

theorem smul_exhale (π : FinPerm 𝔸) (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) :
    π • I.exhale A 𝓟 = I.exhale A (π • 𝓟) :=
  Tree.smul_op π _

theorem smul_observe (π : FinPerm 𝔸) (A : S.Ty) (𝓟 : Fam 𝔸 (I.ty A) W) :
    π • I.observe A 𝓟 = I.observe A (π • 𝓟) :=
  Tree.smul_op π _

theorem smul_new (π : FinPerm 𝔸) : π • I.new = I.new :=
  Tree.smul_op π _

end Interpretation

namespace RTm

variable {I : Model 𝔸 𝒟 W}

/-- `⟦t⟧_γ` and `⟦r⟧_γ` -/
noncomputable def den : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → RTm I♭ Γ l P → I.env Γ →
    Sem I♭ l P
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
  | _, _, _, .op f v r, γ => Tree.bind (I.act f (I.val v γ)) fun a => den r (γ, a)
  | _, _, _, .letpair v r, γ => den r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, γ =>
      match I.val v γ with
      | .inl a => den r₁ (γ, a)
      | .inr b => den r₂ (γ, b)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, γ => fun e => Tree.bind (den u γ e) (den t γ)
  | _, _, .reg, .slet t u, γ => Tree.bind (den u γ) (den t γ)
  | _, _, _, .inhale A P r, γ => Tree.bind (I.inhale A (P.fam γ)) fun a => den r (γ, a)
  | _, _, _, .exhale A P r, γ => Tree.bind (I.exhale A (P.fam γ)) fun a => den r (γ, a)
  | _, _, _, .observe A P r, γ => Tree.bind (I.observe A (P.fam γ)) fun a => den r (γ, a)
  | _, _, _, .new r, γ => Tree.bind I.new fun l => den r (γ, I.ofName l)
  | _, _, _, .par r₁ r₂ r, γ =>
      Tree.bind (I.sch.inter (den r₁ γ) (den r₂ γ)) fun p => den r ((γ, p.1), p.2)

/-- Two denotations related by a permutation. -/
@[reducible]
def SemRel (I : Model 𝔸 𝒟 W) (π : FinPerm 𝔸) (l : S.LTy) : (P : S.CTy) → Sem I♭ l P → Sem I♭ l P → Prop
  | .lab _, f, f' => ∀ e, π • f e = f' (π • e)
  | .reg, c, c' => π • c = c'

end RTm

end Ref

end SSA.Designated
