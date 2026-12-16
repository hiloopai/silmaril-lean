module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EraseLab.Thms
public import Silmaril.SSA.KrishnaswamiInterpErasure.Conc.EraseDen.Thms
public import Silmaril.SSA.KrishnaswamiInterpErasure.Sig.ModelInterp.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EraseLab.lean
   Revision 69b13850639d9ae365ce4f883ed3627b6c9ebc0f. See docs/ssa/ssa-v2/krishnaswami-interp-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W}

/-- The tree of a thread operation at an argument: its node, with a name read as an element of
`Tid` or `Lock`. -/
noncomputable def ThrModel.threadTree (T : ThrModel I 𝒩) : (k : ThrOp) →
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
noncomputable def ThrModel.labInterp (T : ThrModel I 𝒩) :
    Interp (𝒩.withThr) (Tree.indexedElgotFreyd (thrSig 𝔸 I.sig).R) :=
  I.interpExt (Tree.indexedElgotFreyd (thrSig 𝔸 I.sig).R) fun f =>
    match f with
    | .inl f => fun x =>
        Tree.bind (Tree.thr (𝔸 := 𝔸) (I.act f (tyTo I.base _ x))) fun a =>
          Tree.ret (tyOf I.base _ a)
    | .inr k => T.threadTree k

variable (T : ThrModel I 𝒩)

/-- A tree with results in the object of a type, with results in its set. -/
noncomputable abbrev toValueTree (I : Interpretation 𝔸 𝒟 W) (A : S.Ty)
    (t : Tree (thrSig 𝔸 I.sig).R (A.interp I.base)) : Tree (thrSig 𝔸 I.sig).R (I.ty A) :=
  Tree.bind t fun x => Tree.ret (tyTo I.base A x)

/-- The semantics of a term of λ_lab and the tree of an erased term agree. -/
@[reducible]
def _root_.SSA.Designated.SC.LabTreeRel (Γ : Ctx S) (l : S.LTy) : (P : S.CTy) →
    T.labInterp.LSem (T.labInterp.ctx Γ) (T.labInterp.lty l) P → (I.env Γ → ErasedSem I l P) → Prop
  | .lab m, f, g => ∀ (γ : T.labInterp.ctx Γ) (x : m.erase.interp I.base),
      toValueTree I l.erase (f (γ, x)) = g (T.labInterp.envTo Γ γ) (tyTo I.base m.erase x)
  | .reg, f, g => ∀ γ : T.labInterp.ctx Γ, toValueTree I l.erase (f γ) = g (T.labInterp.envTo Γ γ)

/-! ## Lemmas for the clauses -/

section Lemmas

local notation "S⁺" => 𝒩.withThr

theorem toValueTree_bind {X : Type} (A : S.Ty) (t : Tree (thrSig 𝔸 I.sig).R X)
    (k : X → Tree (thrSig 𝔸 I.sig).R (A.interp I.base)) :
    toValueTree I A (Tree.bind t k) = Tree.bind t fun y => toValueTree I A (k y) :=
  Tree.bind_assoc _ _ _

/-- After `stop` nothing runs. -/
theorem Erasure.stop₀_bind {X Y : Type} (k : X → Tree (thrSig 𝔸 I.sig).R Y) :
    Tree.bind (Tree.stop₀ : Tree (thrSig 𝔸 I.sig).R X) k = Tree.stop₀ :=
  (Tree.bind_assoc _ _ _).trans (congrArg (Tree.bind _) (funext fun e : PEmpty => e.elim))

/-- The semantics of a term weakened by one variable. -/
theorem Erasure.interpL_wk {Γ : Ctx S⁺} {L : S⁺.LTy} {B : S⁺.Ty}
    (u : LTm S⁺ Γ L .reg) (γ : T.labInterp.ctx Γ) (b : B.interp I.base) :
    T.labInterp.interpL (u.wk (B := B)) (γ, b) = T.labInterp.interpL u γ := by
  have h := T.labInterp.interpL_ren (Ren.wk (S := S⁺) (Γ := Γ) (A := B)) u
  rw [Interp.ren_wk] at h
  exact congrFun h (γ, b)

/-- The semantics of a term weakened by two variables. -/
theorem Erasure.interpL_wk_wk {Γ : Ctx S⁺} {L : S⁺.LTy} {B C : S⁺.Ty}
    (u : LTm S⁺ Γ L .reg) (γ : T.labInterp.ctx Γ) (b : B.interp I.base)
    (c : C.interp I.base) :
    T.labInterp.interpL (u.wk (B := B)).wk ((γ, b), c) = T.labInterp.interpL u γ :=
  (Erasure.interpL_wk T (B := C) (u.wk (B := B)) (γ, b) c).trans (Erasure.interpL_wk T u γ b)

/-- The semantics of a term weakened by one variable, under a binder. -/
theorem Erasure.interpL_wk₁ {Γ : Ctx S⁺} {L : S⁺.LTy} {A B : S⁺.Ty}
    (u : LTm S⁺ (A :: Γ) L .reg) (γ : T.labInterp.ctx Γ) (b : B.interp I.base)
    (a : A.interp I.base) :
    T.labInterp.interpL (u.wk₁ (C := B)) ((γ, b), a) = T.labInterp.interpL u (γ, a) := by
  have h := T.labInterp.interpL_ren ((Ren.wk (S := S⁺) (Γ := Γ) (A := B)).lift (A := A)) u
  rw [Interp.ren_lift, Interp.ren_wk] at h
  exact congrFun h ((γ, b), a)

/-- The newest variable, as a value. -/
theorem Erasure.interpP_var_z {Γ : Ctx S⁺} {A : S⁺.Ty} (p : T.labInterp.ctx (A :: Γ)) :
    T.labInterp.interpP (Tm.var (S := S⁺) (Var.z (Γ := Γ) (A := A))) p = p.2 := by
  simp only [Interp.interpP, Interp.var_z]
  rfl

/-- The label term that stops is the tree that stops. -/
theorem Erasure.interpL_stopLbl {Γ : Ctx S⁺} {L : S⁺.LTy} (γ : T.labInterp.ctx Γ) (x : PUnit) :
    T.labInterp.interpL (ETm.stopLbl (𝒩 := 𝒩) (Γ := Γ) (L := L)) (γ, x) =
      Tree.stop₀ :=
  Erasure.stop₀_bind _

/-- A thread node, then two continuations that agree. -/
theorem toValueTree_thrOp₀ (A : S.Ty) (k : ThrKind.{0}) (v : ThrKind.Arg 𝔸 k)
    (f : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 I.sig).R (A.interp I.base))
    (g : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 I.sig).R (I.ty A)) (h : ∀ b, toValueTree I A (f b) = g b) :
    toValueTree I A (Tree.bind (Tree.thrOp₀ (S := I.sig) k v) f) =
      Tree.bind (Tree.thrOp₀ (S := I.sig) k v) g :=
  (toValueTree_bind A _ f).trans (congrArg (Tree.bind _) (funext h))

end Lemmas

end Ref

end SSA.Designated
