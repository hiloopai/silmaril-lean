module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EraseDen.Thms
public import Silmaril.SSA.Krishnaswami.Lab.SemSubst.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Seg.Trees.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Sig.ModelInterp.Thms
public import Silmaril.SSA.KrishnaswamiCAS.Sig.ToLab.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseLab.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

/-!
# The tree of an erased term is the semantics of λ_lab (notes/concurrent/bridge.md 2.2, (B2))

The trees over a family of actions are an indexed Elgot Freyd category over the types
(`Tree.indexedElgotFreyd`, (M1)).  A model of the calculus with its thread model is an interpretation
in it of the signature with the thread operations, and the tree of an erased term is the semantics
of its translation to λ_lab.

* `Tree.iter_eq_dagger`, `Tree.bind_iter_map`: the iteration of the indexed Elgot Freyd category of
  trees is `Tree.dagger`, and a loop read through two maps.
* `Ref.ThrModel.thrEop`: the tree of each thread operation, as a generic effect.
  `fork : 1 → Tid + 1` is the node `fork`; `stop : 1 → 0` is the node `stop`.
* `Ref.ThrModel.interp`: the interpretation.  An action of the signature is its one node.
* `Ref.LabRel`: the semantics of a term of λ_lab and the tree of an erased term agree, through the
  bijection of `Sig/ModelInterp`.
* `ETm.den_toLab`: **(B2)**, for every former, the thread formers among them.
* `LabRel.unique`: the semantics determines the tree.  `ETm.den_eq_interpL`: for a region, from the
  side of the model.
* `ETm.den_eq_of_toLab`: **(B3a)**, two erased terms whose translations are equal in the equality
  of λ_lab have one tree.  It is `Interp.sound_lab` and (B2); no rule is proved again.
-/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Tree

universe u

variable {Act : Type u} {R : Act → Type u} {Δ A B A' B' : Type u}

/-- The iteration of the indexed Elgot Freyd category of trees, at a context, is `dagger`. -/
theorem iter_eq_dagger (g : Δ × A → Tree R (B ⊕ A)) (δ : Δ) (x : A) :
    (contMonad R).iter g (δ, x) = dagger (fun x => g (δ, x)) x := by
  rw [dagger_eq_iter]
  exact congrFun ((contMonad R).iter_reidx (fun _ : PUnit => δ) g) (PUnit.unit, x)

end Tree

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- The tree of a thread operation at an argument: its node, with a name read as an element of
`Tid` or `Lock`. -/
noncomputable def ThrModelD16.thrEop (T : ThrModelD16 I) : (k : ThrOp) →
    (ThrOp.src T.tid T.lck k).interp I.base →
    Tree (thrSig 𝔸 I.sig).R ((ThrOp.trg T.tid T.lck k).interp I.base)
  | .fork, _ =>
      Tree.bind (Tree.thrOp₀ (S := I.sig) .fork PUnit.unit) fun b =>
        Tree.ret (Sum.map T.tidN.of id b)
  | .stop, _ => Tree.stop₀
  | .join, x => Tree.thrOp₀ (S := I.sig) .join (T.tidN.nm x)
  | .detach, x => Tree.thrOp₀ (S := I.sig) .detach (T.tidN.nm x)
  | .newlock, _ =>
      Tree.bind (Tree.thrOp₀ (S := I.sig) .newlock PUnit.unit) fun ℓ => Tree.ret (T.lckN.of ℓ)
  | .acquire, x => Tree.thrOp₀ (S := I.sig) .acquire (T.lckN.nm x)
  | .release, x => Tree.thrOp₀ (S := I.sig) .release (T.lckN.nm x)
  | .destroy, x => Tree.thrOp₀ (S := I.sig) .destroy (T.lckN.nm x)

/-- **A model with its thread model, as an interpretation** of the signature with the thread
operations in the indexed Elgot Freyd category of thread trees.  An action of the signature is the
tree with its one node. -/
@[reducible]
noncomputable def ThrModelD16.interp (T : ThrModelD16 I) :
    Interp (S.withThr T.tid T.lck) (Tree.indexedElgotFreyd (thrSig 𝔸 I.sig).R) :=
  I.interpExt (Tree.indexedElgotFreyd (thrSig 𝔸 I.sig).R) fun f =>
    match f with
    | .inl f => fun x =>
        Tree.bind (Tree.thr (𝔸 := 𝔸) (I.act f (tyTo I.base _ x))) fun a =>
          Tree.ret (tyOf I.base _ a)
    | .inr k => T.thrEop k

variable (T : ThrModelD16 I)

/-- A tree with results in the object of a type, with results in its set. -/
noncomputable abbrev toM (I : ModelD16 𝔸 S W) (A : S.Ty)
    (t : Tree (thrSig 𝔸 I.sig).R (A.interp I.base)) : Tree (thrSig 𝔸 I.sig).R (I.ty A) :=
  Tree.bind t fun x => Tree.ret (tyTo I.base A x)

/-- The semantics of a term of λ_lab and the tree of an erased term agree. -/
@[reducible]
def LabRel (Γ : Ctx S) (l : S.LTy) : (P : S.CTy) →
    T.interp.LSem (T.interp.ctx Γ) (T.interp.lty l) P → (I.env Γ → ESem I l P) → Prop
  | .lab m, f, g => ∀ (γ : T.interp.ctx Γ) (x : m.erase.interp I.base),
      toM I l.erase (f (γ, x)) = g (T.interp.envTo Γ γ) (tyTo I.base m.erase x)
  | .reg, f, g => ∀ γ : T.interp.ctx Γ, toM I l.erase (f γ) = g (T.interp.envTo Γ γ)

end Ref

end SSA
