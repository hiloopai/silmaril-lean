module

public import Silmaril.SSA.LoopConversion.Cuts.Thms
public import Silmaril.SSA.Refinement.UniformDer.Finite.Thms

/-!
# Finite feedback in Neel Krishnaswami's loop simulation square

Independent tests for *ssa-v2*, `notes/concurrent/ghost.md`, case (c)
at `40205948d21147ae5b2b42aff969102051e0c930`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section
namespace SSA.LoopConversion.Divergence
universe u

open Nom Pool SepAlg
open scoped ProdAlg
section Pool

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]

/-- Run the original observer beside a finite number of rounds.
Ordinary returns carry a left tag. A right return is a pending
backedge, which the observer cannot consume. -/
def roundObserver (Y : Type u) (E : Pool.Env A W F X) : Pool.Env A W F (X ⊕ Y) where
  Q := E.Q
  part := E.part
  move q B N l b q' := ∃ v, E.move q B N v b q' ∧ LRel (fun x y => InlRel y x) v l

/-- Can the distinguished thread reach its `n`-th backedge at a
state where the observer has an outgoing move? The move need not
fit the current pool. All paths in this test are finite. -/
def LiveFeedback (M : Machine A S W) (sem : F → Set (Part A W F))
    (c : Y → Tree (thrSigF A F S).R (X ⊕ Y)) (E : Pool.Env A W F X)
    (D : Finset A) (U : Tbl A W F) (i : A) (x : Y) (p : Part A W F) (o : Option F) (q : E.Q)
    (n : ℕ) : Prop :=
  ∃ V σ r y w, (sys M sem (roundObserver Y E)).Reach (D, Cfg.one U i (Tree.rounds c n x) p o, q) (V, σ, r) ∧
    σ.pool.val i = some (Tree.ret (Sum.inr y), w) ∧ ∃ B N l b s, E.move r B N l b s

end Pool

open Designated.SC Designated.Ref

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Model A B W} {T : ThrModel I.toInterpretation N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m m' : S.LTy}

/-- A single named observer and input with live original feedback at
every finite depth. The converted program adds divergence at some
observer state, or the programs differ on infinitely many marks. -/
def Separation (J : LTyR T.parts Γ m) (e : CTm T Γ ξ l (.lab k))
    (t : CTm T Γ ξ (.prod k m) (.lab m)) (u : CTm T Γ ξ (.prod k m') (.lab m'))
    (h : CTm T Γ ξ m' (.lab m)) : Prop :=
  ∃ (γ : I.env Γ) (x : I.lab m) (p : LPart A W T.Fml) (D : Finset A)
    (E : Pool.Env A W T.Fml (I.lab l)) (_ : MulAction (FinPerm A) E.Q)
    (U : Tbl A W T.Fml) (i : A) (o : Option T.Fml) (q : E.Q),
    let old := Cfg.one U i ((CTm.fix e t).den γ x) p.1 o
    let new := Cfg.one U i ((h.ssubst (.fix e u)).den γ x) p.1 o
    p ∈ J.at γ x ∧ supp γ ∪ supp x ⊆ D ∧ Start E D U i p.1 o q ∧ Fits T.sem old (E.part q) ∧
    (∀ n, LiveFeedback I.Mt T.sem ((UniformDer.withExit e t).den γ) E D U i x p.1 o q n) ∧
    ((∃ s, DivAt I.Mt T.sem E D new q s ∧ ¬ DivAt I.Mt T.sem E D old q s) ∨
      ¬ (Infs I.Mt T.sem E D old q ↔ Infs I.Mt T.sem E D new q))

end SSA.LoopConversion.Divergence
