module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong6.Thms
import Silmaril.Proofs.SSA.FiniteFeedback.Splice

/-!
# Splicing a finite exit beside an open environment

New proofs using Neel Krishnaswami's pool semantics (*ssa-v2*,
`lean/SSA/Thread/{PoolUnframe,PoolSync,PoolLoopCong}.lean`).
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.FiniteFeedback

open Nom Pool SepAlg
open scoped ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] {E : Env 𝔸 W Fml Y}

variable {D : Finset 𝔸} {tbl : Tbl 𝔸 W Fml} {t : 𝔸} {o : Option Fml}
  {q q' : E.Q} {p : Part 𝔸 W Fml} {σf : Cfg 𝔸 S W Fml Y}

/-- In a completed open run, a continuation safe for empty return and stop
posts was never reached. Replace it by any tree family, even one without a
common support. The observation includes the entire final pool. -/
theorem ends_replace [MulAction (FinPerm 𝔸) E.Q]
    {b : Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {d : X → Tree (thrSigF 𝔸 Fml S).R Y}
    (d' : X → Tree (thrSigF 𝔸 Fml S).R Y)
    {Q : Finset 𝔸 → Set ((Y ⊕ X) × Part 𝔸 W Fml)}
    (w1 : NomSepAlg.W1 𝔸 W) (mq : Monotone Q) (start : Start E D tbl t p o q)
    (fit : Fits sem (Cfg.one tbl t (Tree.bind b (Sum.elim Tree.ret d)) p o) (E.part q))
    (hb : M.SafeD sem Q (fun _ => ∅) D b p)
    (hd : M.SafeD sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.bind b (Sum.elim Tree.ret d)) p)
    (never : ∀ D' x r, D ⊆ D' → Supports (↑D' : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) →
      (Sum.inr x, r) ∈ Q D' → M.SafeD sem (fun _ => ∅) (fun _ => ∅) D' (d x) r)
    (ends : Ends M sem E D (Cfg.one tbl t (Tree.bind b (Sum.elim Tree.ret d)) p o) q σf q') :
    Ends M sem E D (Cfg.one tbl t (Tree.bind b (Sum.elim Tree.ret d')) p o) q σf q' :=
  Proofs.ends_replace d' w1 mq start fit hb hd never ends

omit [Nominal 𝔸 X] [Nominal 𝔸 Y] [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- A completed run after an arbitrary prefix survives every sufficiently
late cutoff with the given tail. The bound is for this run. Even the final
known names are unchanged. No validity or locality premise is needed. -/
theorem cut_after_prefix (c : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X))
    (d : X → Tree (thrSigF 𝔸 Fml S).R Y) (a : Tree (thrSigF 𝔸 Fml S).R X) {Df : Finset 𝔸}
    (run : (sys M sem E).Reach (D, Cfg.one tbl t (Tree.bind a (Tree.dagger c)) p o, q) (Df, σf, q'))
    (empty : σf.pool.dom = ∅) :
    ∃ n : ℕ, ∀ m ≥ n, (sys M sem E).Reach
      (D, Cfg.one tbl t (Tree.bind a (Tree.cutOff c d m)) p o, q) (Df, σf, q') :=
  Proofs.cut_after_prefix c d a run empty

end SSA.FiniteFeedback
