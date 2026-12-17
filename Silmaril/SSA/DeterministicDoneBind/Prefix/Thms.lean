module

public import Silmaril.SSA.DeterministicDoneBind.Setup.Thms
public import Silmaril.SSA.DeterministicDoneBind.Replay.Thms
public import Silmaril.SSA.DeterministicThrough.Defs
import Silmaril.Proofs.SSA.DeterministicDoneBind.Prefix

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : Z → Tree (thrSigF A F S).R Y} {G D K : Finset A}

variable {H : Env A W F Z} {T : Tbl A W F} {t : A} {o : Option F}
  {p r : Part A W F} {q : E.Q} {x : H.Q} {c : Tree (thrSigF A F S).R Z} {z : Z}

variable (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hE : M.Equivariant)
  (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))

include hW hP hE hI hsem

/-- An interactive end of a bind supplies a clean solo prefix return in the same ambient part. -/
theorem prefix_exists (hd : FunSupports (↑G : Set A) d)
    (through : DetThruDone M sem D c p) (sub : D ⊆ G) (hk : Start E G T t p o q)
    (hv : Sound M sem E (G, Cfg.one T t (Tree.bind c d) p o, q))
    (he : ∃ σ q', Ends M sem E G (Cfg.one T t (Tree.bind c d) p o) q σ q') :
    ∃ K z r, (sys M sem (Env.quiet A W F Z)).SReach (G, Cfg.one T t c p o, E.part q)
      (K, Cfg.oneRet T t z r o, E.part q) :=
  Proofs.prefix_exists hW hP hE hI hsem hd through sub hk hv he

/-- Replay every bind observation from the continuation at a prescribed clean prefix return. -/
theorem prefix_shows (hd : FunSupports (↑G : Set A) d)
    (through : DetThruDone M sem D c p) (sub : D ⊆ G) (hk : Start E G T t p o q)
    (hv : Sound M sem E (G, Cfg.one T t (Tree.bind c d) p o, q))
    (done : (sys M sem (Env.quiet A W F Z)).SReach (G, Cfg.one T t c p o, E.part q)
      (K, Cfg.oneRet T t z r o, E.part q))
    (fit : Fits sem (Cfg.one T t (d z) r o) (E.part q)) :
    ShLeB387 M sem E G (G, Cfg.one T t (Tree.bind c d) p o, q) (K, Cfg.one T t (d z) r o, q) :=
  Proofs.prefix_shows hW hP hE hI hsem hd through sub hk hv done fit

end SSA.Pool.DoneBind
