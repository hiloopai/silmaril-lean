module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Std.HeapAlongSteps.Thms

/-!
# Releasing the base part of an SC thread

Independent constructions for **Neel Krishnaswami**'s *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/deterministic-loops.md`.
-/

@[expose] public section

namespace SSA.RunEffects.DetLoop

universe u

open Nom SepAlg Pool
open scoped ProdAlg

/-- The lifted tree can reach bottom by pool steps alone, discarding the
base part and preserving the table, thread tokens and known names. -/
def Releases {A F W Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
    [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    [Nominal A Y] (M : Machine A S W) (sem : F → Set (Part A W F))
    (D : Finset A) (p : Part A W F) (b : Tree S.R Y) : Prop :=
  ∀ (E : Pool.Env A W F Y) [MulAction (FinPerm A) E.Q] K T t o q, D ⊆ K →
    Known E K (Cfg.one T t b.thrF p o) q → Fits sem (Cfg.one T t b.thrF p o) (E.part q) →
    (sys M sem E).SReach (K, Cfg.one T t b.thrF p o, q) (K, Cfg.one T t ⊥ (emp, p.2) o, q)

/-- Free the listed addresses in order, then diverge. There are no
thread operations and the result type is unrestricted. -/
noncomputable def freeThenBot {A : Type} [DecidableEq A] [Infinite A] (Y : Type) :
    List A → Tree (Designated.SC.Std.model A).sig.R Y
  | [] => ⊥
  | l :: ls => Tree.node (Designated.SC.Std.freeA l) fun _ => freeThenBot Y ls

/-- Example body. Allocate a cell containing the previous address.
Feed the fresh address back (true), or return it as the result (false). -/
noncomputable def allocBody {A : Type} [DecidableEq A] [Infinite A] (feedback : Bool) (x : A) :
    Tree (Designated.SC.Std.model A).sig.R (A ⊕ A) :=
  (Tree.op (Designated.SC.Std.allocA (.name x))).bind fun y =>
    Tree.ret (if feedback then Sum.inr y else Sum.inl y)

end SSA.RunEffects.DetLoop
