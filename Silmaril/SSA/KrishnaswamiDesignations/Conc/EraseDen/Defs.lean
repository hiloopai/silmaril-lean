module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EraseDen.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Erase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseDen.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

@[expose] public section

universe u

namespace SSA.Designated

open _root_.SSA.Ref

open Nom SepAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W}

/-- Where the tree of an erased term lives: a thread tree without formulas for each exit, or one
tree. -/
@[reducible]
def ESem (I : Model 𝔸 𝒟 W) (l : S.LTy) : S.CTy → Type
  | .lab m => I.lab m → Tree (thrSig 𝔸 I.sig).R (I.lab l)
  | .reg => Tree (thrSig 𝔸 I.sig).R (I.lab l)

/-- **The tree of an erased term**: the clauses of `CTm.den`, with thread nodes without
formulas. -/
noncomputable def _root_.SSA.Designated.ETm.den (T : ThrModel I.toInterpretation 𝒩) : {Γ : Ctx S} →
    {l : S.LTy} →
    {P : S.CTy} → ETm 𝒩 Γ l P → I.env Γ → ESem I l P
  | _, _, _, .stoup, _ => fun e => Tree.ret e
  | _, _, _, .fst t, γ => fun e => ETm.den T t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => ETm.den T t γ (.inr e)
  | _, _, _, .pair t s, γ => fun e =>
      match e with
      | .inl e => ETm.den T t γ e
      | .inr e => ETm.den T s γ e
  | _, _, _, .top, _ => fun e => e.elim
  | _, _, _, .lam r, γ => fun a => ETm.den T r (γ, a)
  | _, _, _, .fix s t, γ => fun e => Tree.bind (Tree.dagger (ETm.den T t γ) e) (ETm.den T s γ)
  | _, _, _, .app t v, γ => ETm.den T t γ (I.val v γ)
  | _, _, _, .let_ v r, γ => ETm.den T r (γ, I.val v γ)
  | _, _, _, .op f v r, γ =>
    Tree.bind (Tree.thr (𝔸 := 𝔸) (I.act f (I.val v γ))) fun a => ETm.den T r (γ, a)
  | _, _, _, .letpair v r, γ => ETm.den T r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, γ =>
      match I.val v γ with
      | .inl a => ETm.den T r₁ (γ, a)
      | .inr b => ETm.den T r₂ (γ, b)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, γ => fun e => Tree.bind (ETm.den T u γ e) (ETm.den T t γ)
  | _, _, .reg, .slet t u, γ => Tree.bind (ETm.den T u γ) (ETm.den T t γ)
  | _, _, _, .fork c r, γ =>
      Tree.bind (Tree.thrOp₀ (S := I.sig) .fork PUnit.unit) fun b =>
        match b with
        | .inl a => ETm.den T r (γ, T.tidN.of a)
        | .inr _ => Tree.bind (ETm.den T c γ) fun _ => Tree.stop₀
  | _, _, _, .join v r, γ =>
    Tree.bind (Tree.thrOp₀ (S := I.sig) .join (T.tidN.nm (I.val v γ))) fun _ => ETm.den T r γ
  | _, _, _, .detach v r, γ =>
    Tree.bind (Tree.thrOp₀ (S := I.sig) .detach (T.tidN.nm (I.val v γ))) fun _ => ETm.den T r γ
  | _, _, _, .newlock r, γ =>
    Tree.bind (Tree.thrOp₀ (S := I.sig) .newlock PUnit.unit) fun ℓ =>
      ETm.den T r (γ, T.lckN.of ℓ)
  | _, _, _, .acquire v r, γ =>
    Tree.bind (Tree.thrOp₀ (S := I.sig) .acquire (T.lckN.nm (I.val v γ))) fun _ => ETm.den T r γ
  | _, _, _, .release v r, γ =>
    Tree.bind (Tree.thrOp₀ (S := I.sig) .release (T.lckN.nm (I.val v γ))) fun _ => ETm.den T r γ
  | _, _, _, .destroy v r, γ =>
    Tree.bind (Tree.thrOp₀ (S := I.sig) .destroy (T.lckN.nm (I.val v γ))) fun _ => ETm.den T r γ

variable {T : ThrModel I.toInterpretation 𝒩}

/-! ## Equivariance -/

/-- Two trees of erased terms related by a permutation. -/
@[reducible]
def ESemRel (I : Model 𝔸 𝒟 W) (π : FinPerm 𝔸) (l : S.LTy) :
    (P : S.CTy) → ESem I l P → ESem I l P → Prop
  | .lab _, f, f' => ∀ e, π • f e = f' (π • e)
  | .reg, c, c' => π • c = c'

/-! ## The tree of a term and of its erasure -/

/-- The kinds of the ghost steps of the signature of the model. -/
def Model.IsGhost (I : Model 𝔸 𝒟 W) : I.sig.Kind → Prop
  | .inl _ => False
  | .inr _ => True

/-- `c'` is the thread tree `c` with its ghost nodes erased. -/
abbrev Model.Erases (I : Model 𝔸 𝒟 W) {X : Type} (c c' : Tree (thrSig 𝔸 I.sig).R X) : Prop :=
  Tree.Erases (obAct 𝔸 I.sig I.IsGhost) c c'

/-- The tree of a term and the tree of its erasure. -/
@[reducible]
def ErSem (T : ThrModel I.toInterpretation 𝒩) (l : S.LTy) : (P : S.CTy) → CSem T l P → ESem I l P →
    Prop
  | .lab _, f, f' => ∀ e, I.Erases (Tree.forget (f e)) (f' e)
  | .reg, c, c' => I.Erases (Tree.forget c) c'

end Ref

end SSA.Designated
