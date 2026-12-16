module

public import Silmaril.SSA.Krishnaswami.Conc.Model.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Term.Thms
public import Silmaril.SSA.Krishnaswami.Thread.SafeDLaws.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Term.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Terms with threads and locks, and their denotations (notes/concurrent/syntax.md 1.2, model.md 5.11)

* `Tree.thrOp k v`: the tree of a thread node, which returns its result.  `smul_thrOp`, `thrOp_bind`.
  `Tree.stopT`: the tree that stops its thread.
* `CTm T Γ l P`: label terms and regions over `Γ`, with the stoup of erased type `l`.  They are the
  terms of `Ref/Term.lean` without `par`, and with the seven formers of threads and locks.  `fork[P, Q]`
  and `newlock[R]` carry their formulas.  The assertion of a ghost former is about the state.
* `ThrModel.Tr X`: the thread trees of the model, with formulas at `fork` and `newlock`.
* `CTm.den`: `⟦t⟧_γ` and `⟦r⟧_γ`.  An action of the model and a ghost operation are the trees of
  `Ref/Term.lean`, read as thread trees.  The child of a `fork` runs its region and stops.
* `CTm.den_smul`: every clause is equivariant in `γ` (M0).  `CTm.supports_den`, `CTm.funSupports_den`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Tree

section Ops

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u}

/-- The tree of a thread node: it returns the result of the node. -/
noncomputable def thrOp (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) :
    Tree (thrSigF 𝔸 Fml S).R (ThrKind.Ret 𝔸 k) :=
  Tree.op (R := (thrSigF 𝔸 Fml S).R) (ActSig.Act.mk (S := thrSigF 𝔸 Fml S) (.inr k) v)

omit [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- A thread node followed by a continuation is the node. -/
theorem thrOp_bind (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X) :
    Tree.bind (thrOp (S := S) k v) κ =
      Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ :=
  (Tree.bind_node (R := (thrSigF 𝔸 Fml S).R)
    (ActSig.Act.mk (S := thrSigF 𝔸 Fml S) (.inr k) v) Tree.ret κ).trans
    (congrArg (Tree.node _) (funext fun r => Tree.ret_bind r κ))

/-- The tree of a thread node is equivariant in its argument. -/
theorem smul_thrOp (π : FinPerm 𝔸) (k : ThrKind.{u}) (v : ThrKind.ArgF 𝔸 Fml k) :
    π • thrOp (S := S) k v = thrOp k (π • v) :=
  Tree.smul_op π _

/-- The tree that stops its thread. -/
noncomputable def stopT : Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.bind (thrOp (S := S) .stop PUnit.unit) fun e : PEmpty => e.elim

end Ops

end Tree

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W}

/-- The thread trees of the model, with formulas at `fork` and `newlock`. -/
abbrev ThrModel.Tr (T : ThrModel I) (X : Type) : Type := Tree (thrSigF 𝔸 T.Fml I.sig).R X

/-- Label terms and regions, with the ghost formers and the formers of threads and locks. -/
inductive CTm (T : ThrModel I) : Ctx S → S.LTy → S.CTy → Type
  /-- the stoup variable `k` -/
  | stoup {Γ : Ctx S} {L : S.LTy} : CTm T Γ L (.lab L)
  | fst {Γ : Ctx S} {L M₁ M₂ : S.LTy} : CTm T Γ L (.lab (.prod M₁ M₂)) → CTm T Γ L (.lab M₁)
  | snd {Γ : Ctx S} {L M₁ M₂ : S.LTy} : CTm T Γ L (.lab (.prod M₁ M₂)) → CTm T Γ L (.lab M₂)
  | pair {Γ : Ctx S} {L M₁ M₂ : S.LTy} :
      CTm T Γ L (.lab M₁) → CTm T Γ L (.lab M₂) → CTm T Γ L (.lab (.prod M₁ M₂))
  | top {Γ : Ctx S} {L : S.LTy} : CTm T Γ L (.lab .top)
  /-- `λx. r` -/
  | lam {Γ : Ctx S} {L : S.LTy} {A : S.Ty} : CTm T (A :: Γ) L .reg → CTm T Γ L (.lab (.arr A))
  /-- `fix s (k'. t)` -/
  | fix {Γ : Ctx S} {L L' M : S.LTy} :
      CTm T Γ L (.lab L') → CTm T Γ (.prod L' M) (.lab M) → CTm T Γ L (.lab M)
  /-- `t(v)` -/
  | app {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      CTm T Γ L (.lab (.arr A)) → Tm S .pure Γ A → CTm T Γ L .reg
  /-- `let x = v; r` -/
  | let_ {Γ : Ctx S} {L : S.LTy} {A : S.Ty} :
      Tm S .pure Γ A → CTm T (A :: Γ) L .reg → CTm T Γ L .reg
  /-- `let x = f(v); r` -/
  | op {Γ : Ctx S} {L : S.LTy} (f : S.EOp) :
      Tm S .pure Γ (S.esrc f) → CTm T (S.etrg f :: Γ) L .reg → CTm T Γ L .reg
  /-- `let (x, y) = v; r` -/
  | letpair {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.prod A B) → CTm T (B :: A :: Γ) L .reg → CTm T Γ L .reg
  | case {Γ : Ctx S} {L : S.LTy} {A B : S.Ty} :
      Tm S .pure Γ (.sum A B) → CTm T (A :: Γ) L .reg → CTm T (B :: Γ) L .reg → CTm T Γ L .reg
  | abort {Γ : Ctx S} {L : S.LTy} : Tm S .pure Γ .zero → CTm T Γ L .reg
  /-- the stoup let `let k' = t; u`, for `u` a label term or a region -/
  | slet {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} :
      CTm T Γ L (.lab M) → CTm T Γ M P → CTm T Γ L P
  /-- `let y = inhale (y : A. P); r` -/
  | inhale {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      CTm T (A :: Γ) L .reg → CTm T Γ L .reg
  /-- `let y = exhale (y : A. P); r` -/
  | exhale {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      CTm T (A :: Γ) L .reg → CTm T Γ L .reg
  /-- `let y = observe (y : A. P); r` -/
  | observe {Γ : Ctx S} {L : S.LTy} (A : S.Ty) (P : Assn I (A :: Γ)) :
      CTm T (A :: Γ) L .reg → CTm T Γ L .reg
  /-- `let x = new; r` -/
  | new {Γ : Ctx S} {L : S.LTy} : CTm T (.base I.loc :: Γ) L .reg → CTm T Γ L .reg
  /-- `let a = fork[P, Q] (k'. r_c); r` -/
  | fork {Γ : Ctx S} {L : S.LTy} (P Q : FmlIn T Γ) :
      CTm T Γ (.arr .unit) .reg → CTm T (.base T.tid :: Γ) L .reg → CTm T Γ L .reg
  /-- `join v; r` -/
  | join {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base T.tid) → CTm T Γ L .reg → CTm T Γ L .reg
  /-- `detach v; r` -/
  | detach {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base T.tid) → CTm T Γ L .reg → CTm T Γ L .reg
  /-- `let ℓ = newlock[R]; r` -/
  | newlock {Γ : Ctx S} {L : S.LTy} (R : FmlIn T Γ) :
      CTm T (.base T.lck :: Γ) L .reg → CTm T Γ L .reg
  /-- `acquire v; r` -/
  | acquire {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CTm T Γ L .reg → CTm T Γ L .reg
  /-- `release v; r` -/
  | release {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CTm T Γ L .reg → CTm T Γ L .reg
  /-- `destroy v; r` -/
  | destroy {Γ : Ctx S} {L : S.LTy} :
      Tm S .pure Γ (.base T.lck) → CTm T Γ L .reg → CTm T Γ L .reg

/-- Where the denotation of a term lives: a tree for each exit of `M`, or one tree. -/
@[reducible]
def CSem (T : ThrModel I) (l : S.LTy) : S.CTy → Type
  | .lab m => I.lab m → T.Tr (I.lab l)
  | .reg => T.Tr (I.lab l)

namespace CTm

variable {T : ThrModel I}

/-- `⟦t⟧_γ` and `⟦r⟧_γ` -/
noncomputable def den : {Γ : Ctx S} → {l : S.LTy} → {P : S.CTy} → CTm T Γ l P → I.env Γ →
    CSem T l P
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
  | _, _, _, .inhale A P r, γ => Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.inhale A (P.fam γ))) fun a => den r (γ, a)
  | _, _, _, .exhale A P r, γ => Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.exhale A (P.fam γ))) fun a => den r (γ, a)
  | _, _, _, .observe A P r, γ => Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (I.observe A (P.fam γ))) fun a => den r (γ, a)
  | _, _, _, .new r, γ => Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) I.new) fun l => den r (γ, I.ofName l)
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
def CSemRel (T : ThrModel I) (π : FinPerm 𝔸) (l : S.LTy) :
    (P : S.CTy) → CSem T l P → CSem T l P → Prop
  | .lab _, f, f' => ∀ e, π • f e = f' (π • e)
  | .reg, c, c' => π • c = c'

end CTm

end Ref

end SSA
