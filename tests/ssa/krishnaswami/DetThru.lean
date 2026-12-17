module

import Silmaril.SSA.KrishnaswamiDetThru.Thms
import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffRBind.Thms
import Silmaril.SSA.KrishnaswamiDesignations.Std.FlipAx.Thms
import Silmaril.SSA.KrishnaswamiOpSpecs.Std.ModelBlock.Thms

/-! Applications of Neel Krishnaswami's replay theorems at 54a6cc9d. -/

universe u

namespace SSA.DetThruClient

open Nom SepAlg V54a6cc9d.SC.Pool
open scoped ProdAlg

-- The upper tree embeds a deterministic base tree. Its run validity already
-- follows from the refinement. Use it to discharge the nonblocking premise.
example {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg A W] {Fml X : Type u} [Nominal A Fml] [Nominal A X]
    [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    {M : Machine A S W} {sem : Fml → Set (Part A W Fml)}
    (hW : NomSepAlg.W1 A W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hL : ∀ a, M.LocalAct a) (hnb : ∀ a w, M.step a w ≠ some ∅)
    (hsem : ∀ (π : FinPerm A) (φ : Fml) (p : Part A W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset A} {c : Tree (thrSigF A Fml S).R X} {b : Tree S.R X} {p : Part A W Fml}
    (le : Pool.LeRet M sem D c (Tree.thrF b) p)
    (hs : Supports (↑D : Set A) b) (hd : M.Det b {p.1})
    (hnd : ∀ (E : Pool.Env A W Fml X) D₁ T t o (q : E.Q),
      D ⊆ D₁ → ¬ (Pool.sys M sem E).Div (D₁, Pool.Cfg.one T t (Tree.thrF b) p o, q)) :
    Pool.EquivRet M sem D c (Tree.thrF b) p :=
  ⟨le, DetThru.conv hW hE hsem le (DetThru.thrF hW hE hI hL hnb hsem hs hd)
    (Pool.NbR.thrF hW hnb le.valid') hnd⟩

open Designated.SC.Std

-- The standard heap model supplies every machine law. The empty token
-- supplies a fitting start even if the heap's support extends beyond D.
example {A : Type} [DecidableEq A] [Infinite A] (D : Finset A) (w : Heap A) :
    ¬ DetThru (model A).Mt (thr A).sem D (Tree.thrF (Tree.op (flipS A).ch)) (w, emp) :=
  V54a6cc9d.Machine.Sched.not_detThru (flipS A) Heap.w1 mt_equivariant mt_noInvent
    (thr A).sem_smul mt_not_blocked (hasStart_emp _ _ _ D w)

end SSA.DetThruClient
