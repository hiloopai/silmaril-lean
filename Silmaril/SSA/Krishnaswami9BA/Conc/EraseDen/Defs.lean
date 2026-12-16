module

public import Silmaril.SSA.Krishnaswami9BA.Conc.Erase.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolErase.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EraseDen.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The trees of erased terms, and the tree of a term and of its erasure

An erased term (`ETm`, `Conc/Erase.lean`) has no ghost code and no annotation.  Its tree is a
thread tree without formulas, over `thrSig 𝔸 I.sig`: the signature of the trees that the scheduler
runs, in which `Tree.forget` lands.  So an erased term is run by the machine of pools as it is,
with no part and no token.

* `Tree.thrOp₀`, `Tree.stop₀`: the tree of a thread node without formulas, and the tree that stops
  its thread.  `Tree.forget_thrOp_bind`, `Tree.forget_stopT`: they are the trees with formulas,
  with the formulas forgotten.
* `ESem I l K`, `ETm.den T e γ`: **the tree of an erased term**.  The clauses are those of
  `CTm.den` without `observe` and without the formulas of `fork` and `newlock`.
* `ETm.den_smul`, `ETm.supports_den`: it is equivariant, so the names of the environment support
  it.
* `ETm.den_ren`, `ETm.den_subst`, `ETm.den_wk`, `ETm.den_subst₁`: the tree of a renamed and of a
  substituted term.
* `Model.IsGhost`: the kinds of the ghost steps.  `Model.Erases c c'`: `c'` is `c` with its ghost
  nodes erased (`Tree.Erases`, `Tree/Erases.lean`).
* `CTm.den_er`: **the tree of the erasure is the tree of the term, with the formulas forgotten and
  the ghost nodes erased**, at the computational part of the environment.  By induction on the
  term, with no typing.  At `observe` the tree of the term is a ghost node whose subtrees, at
  each value observed, are all erased to the one tree of the erasure, because the variable is a
  ghost variable (`Model.cenv_g`).  At `fix` it is `Tree.Erases.dagger`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Tree

section Ops

variable {𝔸 : Type u} [DecidableEq 𝔸] {Fml : Type u} [Nominal 𝔸 Fml] {S : ActSig.{u}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {X : Type u}

/-- The tree of a thread node without formulas: it returns the result of the node. -/
noncomputable def thrOp₀ (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k) :
    Tree (thrSig 𝔸 S).R (ThrKind.Ret 𝔸 k) :=
  Tree.op (R := (thrSig 𝔸 S).R) (ActSig.Act.mk (S := thrSig 𝔸 S) (.inr k) v)

omit [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- A thread node followed by a continuation is the node. -/
theorem thrOp₀_bind (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k)
    (κ : ThrKind.Ret 𝔸 k → Tree (thrSig 𝔸 S).R X) :
    Tree.bind (thrOp₀ (S := S) k v) κ = Tree.node (⟨.inr k, v⟩ : (thrSig 𝔸 S).Act) κ :=
  (Tree.bind_node (R := (thrSig 𝔸 S).R)
    (ActSig.Act.mk (S := thrSig 𝔸 S) (.inr k) v) Tree.ret κ).trans
    (congrArg (Tree.node _) (funext fun r => Tree.ret_bind r κ))

/-- The tree of a thread node is equivariant in its argument. -/
theorem smul_thrOp₀ (π : FinPerm 𝔸) (k : ThrKind.{u}) (v : ThrKind.Arg 𝔸 k) :
    π • thrOp₀ (S := S) k v = thrOp₀ k (π • v) :=
  Tree.smul_op π _

/-- The tree without formulas that stops its thread. -/
noncomputable def stop₀ : Tree (thrSig 𝔸 S).R X :=
  Tree.bind (thrOp₀ (S := S) .stop PUnit.unit) fun e : PEmpty => e.elim

omit [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- It is a `stop` node. -/
theorem stop₀_eq : (stop₀ : Tree (thrSig 𝔸 S).R X) =
    Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSig 𝔸 S).Act) fun e : PEmpty => e.elim :=
  thrOp₀_bind .stop PUnit.unit _

end Ops

end Tree

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W}

/-- Where the tree of an erased term lives: a thread tree without formulas for each exit, or one
tree. -/
@[reducible]
def ESem (I : ModelD16 𝔸 S W) (l : S.LTy) : S.CTy → Type
  | .lab m => I.lab m → Tree (thrSig 𝔸 I.sig).R (I.lab l)
  | .reg => Tree (thrSig 𝔸 I.sig).R (I.lab l)

/-- **The tree of an erased term**: the clauses of `CTm.den`, with thread nodes without
formulas. -/
noncomputable def _root_.SSA.ETm.den (T : ThrModelD16 I) : {Γ : Ctx S} → {l : S.LTy} →
    {P : S.CTy} → ETm S T.tid T.lck Γ l P → I.env Γ → ESem I l P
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

variable {T : ThrModelD16 I}

/-! ## Equivariance -/

/-- Two trees of erased terms related by a permutation. -/
@[reducible]
def ESemRel (I : ModelD16 𝔸 S W) (π : FinPerm 𝔸) (l : S.LTy) :
    (P : S.CTy) → ESem I l P → ESem I l P → Prop
  | .lab _, f, f' => ∀ e, π • f e = f' (π • e)
  | .reg, c, c' => π • c = c'

/-! ## The tree of a term and of its erasure -/

/-- The kinds of the ghost steps of the signature of the model. -/
def ModelD16.IsGhost (I : ModelD16 𝔸 S W) : I.sig.Kind → Prop
  | .inl _ => False
  | .inr _ => True

/-- `c'` is the thread tree `c` with its ghost nodes erased. -/
abbrev ModelD16.Erases (I : ModelD16 𝔸 S W) {X : Type} (c c' : Tree (thrSig 𝔸 I.sig).R X) : Prop :=
  Tree.Erases (obAct 𝔸 I.sig I.IsGhost) c c'

/-- The tree of a term and the tree of its erasure. -/
@[reducible]
def ErSem (T : ThrModelD16 I) (l : S.LTy) : (P : S.CTy) → CSemD16 T l P → ESem I l P → Prop
  | .lab _, f, f' => ∀ e, I.Erases (Tree.forget (f e)) (f' e)
  | .reg, c, c' => I.Erases (Tree.forget c) c'

end Ref

end SSA
