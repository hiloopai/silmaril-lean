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

end SSA.LoopConversion.Divergence
