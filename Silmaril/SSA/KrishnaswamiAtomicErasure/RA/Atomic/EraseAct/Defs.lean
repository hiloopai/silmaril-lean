module

public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseDen.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.RelabelPool.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.RA.Atomic.RelabelSound.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/EraseAct.lean
   Revision 689b6d0ecb6b53ec173fd19382d91d3a749f3f63. See docs/ssa/ssa-v2/krishnaswami-atomic-erasure.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace Tree

section Relabel₀

variable {𝔸 : Type} [DecidableEq 𝔸] {S S' : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [∀ k, Nominal 𝔸 (S'.Arg k)]
  [∀ k, Nominal 𝔸 (S'.Ret k)] {X Y : Type} (f : ActSig.Hom 𝔸 S S') (hf : f.RetBij)

omit [DecidableEq 𝔸] in
/-- The relabelling keeps sequencing. -/
theorem relabel₀_bind (t : Tree (thrSig 𝔸 S).R X) (k : X → Tree (thrSig 𝔸 S).R Y) :
    relabel₀ f hf (bind t k) = bind (relabel₀ f hf t) fun x => relabel₀ f hf (k x) :=
  mapSig_bind _ _ t k

omit [DecidableEq 𝔸] in
/-- The relabelling keeps loops. -/
theorem relabel₀_dagger (c : X → Tree (thrSig 𝔸 S).R (Y ⊕ X)) (x : X) :
    relabel₀ f hf (dagger c x) = dagger (fun x => relabel₀ f hf (c x)) x :=
  mapSig_dagger _ _ c x

omit [DecidableEq 𝔸] in
/-- A thread node, then its continuation: the same thread node, then the relabelling of the
continuation. -/
theorem relabel₀_thrOp₀_bind (k : ThrKind.{0}) (v : ThrKind.Arg 𝔸 k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S).R X) :
    relabel₀ f hf (bind (thrOp₀ (S := S) k v) κ) =
      bind (thrOp₀ (S := S') k v) fun b => relabel₀ f hf (κ b) :=
  (congrArg (relabel₀ f hf) (thrOp₀_bind k v κ)).trans
    ((relabel₀_thr f hf k v κ).trans (thrOp₀_bind k v _).symm)

omit [DecidableEq 𝔸] in
/-- The tree that stops its thread is kept. -/
theorem relabel₀_stop₀ :
    relabel₀ f hf (stop₀ : Tree (thrSig 𝔸 S).R X) = (stop₀ : Tree (thrSig 𝔸 S').R X) :=
  (relabel₀_thrOp₀_bind f hf .stop PUnit.unit _).trans
    (congrArg (bind _) (funext fun e : PEmpty => e.elim))

end Relabel₀

end Tree

namespace Designated.Ref

open _root_.SSA.Ref (actSigOf TyDen)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

/-- The inclusion of the actions of the interpretation in its actions with the ghost
operations. -/
abbrev Interpretation.inclG (I : Interpretation 𝔸 𝒟 W) :
    ActSig.Hom 𝔸 (actSigOf S I.base) I.sig :=
  RAV.ghostIncl 𝔸 (actSigOf S I.base) (TyDen I.base) W

/-- Where the tree of an erased term over the actions alone lives: a thread tree for each exit,
or one tree. -/
@[reducible]
def ESem₀ (I : Interpretation 𝔸 𝒟 W) (l : S.LTy) : S.CTy → Type
  | .lab m => I.lab m → Tree (thrSig 𝔸 (actSigOf S I.base)).R (I.lab l)
  | .reg => Tree (thrSig 𝔸 (actSigOf S I.base)).R (I.lab l)

/-- **The tree of an erased term over the actions alone**: the clauses of `ETm.tree`, over the
signature with no ghost kind. -/
noncomputable def _root_.SSA.Designated.ETm.den₀ (T : ThrModel I 𝒩) : {Γ : Ctx S} →
    {l : S.LTy} →
    {P : S.CTy} → ETm 𝒩 Γ l P → I.env Γ → ESem₀ I l P
  | _, _, _, .stoup, _ => fun e => Tree.ret e
  | _, _, _, .fst t, γ => fun e => ETm.den₀ T t γ (.inl e)
  | _, _, _, .snd t, γ => fun e => ETm.den₀ T t γ (.inr e)
  | _, _, _, .pair t s, γ => fun e =>
      match e with
      | .inl e => ETm.den₀ T t γ e
      | .inr e => ETm.den₀ T s γ e
  | _, _, _, .top, _ => fun e => e.elim
  | _, _, _, .lam r, γ => fun a => ETm.den₀ T r (γ, a)
  | _, _, _, .fix s t, γ => fun e => Tree.bind (Tree.dagger (ETm.den₀ T t γ) e) (ETm.den₀ T s γ)
  | _, _, _, .app t v, γ => ETm.den₀ T t γ (I.val v γ)
  | _, _, _, .let_ v r, γ => ETm.den₀ T r (γ, I.val v γ)
  | _, _, _, .op f v r, γ =>
    Tree.node (⟨.inl f, I.val v γ⟩ : (thrSig 𝔸 (actSigOf S I.base)).Act) fun a =>
      ETm.den₀ T r (γ, a)
  | _, _, _, .letpair v r, γ => ETm.den₀ T r ((γ, (I.val v γ).1), (I.val v γ).2)
  | _, _, _, .case v r₁ r₂, γ =>
      match I.val v γ with
      | .inl a => ETm.den₀ T r₁ (γ, a)
      | .inr b => ETm.den₀ T r₂ (γ, b)
  | _, _, _, .abort v, γ => (I.val v γ).elim
  | _, _, .lab _, .slet t u, γ => fun e => Tree.bind (ETm.den₀ T u γ e) (ETm.den₀ T t γ)
  | _, _, .reg, .slet t u, γ => Tree.bind (ETm.den₀ T u γ) (ETm.den₀ T t γ)
  | _, _, _, .fork c r, γ =>
      Tree.bind (Tree.thrOp₀ (S := actSigOf S I.base) .fork PUnit.unit) fun b =>
        match b with
        | .inl a => ETm.den₀ T r (γ, T.tidN.of a)
        | .inr _ => Tree.bind (ETm.den₀ T c γ) fun _ => Tree.stop₀
  | _, _, _, .join v r, γ =>
    Tree.bind (Tree.thrOp₀ (S := actSigOf S I.base) .join (T.tidN.nm (I.val v γ))) fun _ =>
      ETm.den₀ T r γ
  | _, _, _, .detach v r, γ =>
    Tree.bind (Tree.thrOp₀ (S := actSigOf S I.base) .detach (T.tidN.nm (I.val v γ))) fun _ =>
      ETm.den₀ T r γ
  | _, _, _, .newlock r, γ =>
    Tree.bind (Tree.thrOp₀ (S := actSigOf S I.base) .newlock PUnit.unit) fun ℓ =>
      ETm.den₀ T r (γ, T.lckN.of ℓ)
  | _, _, _, .acquire v r, γ =>
    Tree.bind (Tree.thrOp₀ (S := actSigOf S I.base) .acquire (T.lckN.nm (I.val v γ))) fun _ =>
      ETm.den₀ T r γ
  | _, _, _, .release v r, γ =>
    Tree.bind (Tree.thrOp₀ (S := actSigOf S I.base) .release (T.lckN.nm (I.val v γ))) fun _ =>
      ETm.den₀ T r γ
  | _, _, _, .destroy v r, γ =>
    Tree.bind (Tree.thrOp₀ (S := actSigOf S I.base) .destroy (T.lckN.nm (I.val v γ))) fun _ =>
      ETm.den₀ T r γ

variable {T : ThrModel I 𝒩}

/-- The tree of an erased term over the actions alone, read with the ghost kinds, against its
tree. -/
@[reducible]
def ESemIncl (I : Interpretation 𝔸 𝒟 W) (l : S.LTy) :
    (P : S.CTy) → ESem₀ I l P → ErasedSem I l P → Prop
  | .lab _, f, f' => ∀ e, Tree.relabel₀ I.inclG RAV.ghostIncl_retBij (f e) = f' e
  | .reg, c, c' => Tree.relabel₀ I.inclG RAV.ghostIncl_retBij c = c'

end Designated.Ref

end SSA
