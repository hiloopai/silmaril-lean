module

public import Silmaril.SSA.DeterministicDoneBind.Prefix.Thms
public import Silmaril.SSA.DeterministicDoneBind.Defs
import Silmaril.Proofs.SSA.DeterministicDoneBind.Anchor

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

variable {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {p r : Part A W F} {c : Tree (thrSigF A F S).R Y} {z : Y}

/-- Observation comparison preserves the possibility of an interactive empty pool. -/
theorem shows_end {σ τ : Cfg A S W F Y}
    (sh : ShLeB387 M sem E G (D, σ, q) (K, τ, q))
    (he : ∃ σ' q', Ends M sem E D σ q σ' q') : ∃ τ' q', Ends M sem E K τ q τ' q' :=
  Proofs.shows_end sh he

/-- The revised predicate gives the two comparisons at any start admitting an end. -/
theorem shows_return (h : DetThruDone M sem D c p) (sub : D ⊆ G) (hk : Start E G T t p o q)
    (hf : Fits sem (Cfg.one T t c p o) (E.part q))
    (he : ∃ σ q', Ends M sem E G (Cfg.one T t c p o) q σ q') :
    ShowsReturn M sem E G q T t o c p :=
  Proofs.shows_return h sub hk hf he

/-- Replay through any specified clean return by comparing returns with the observer frozen. -/
theorem prescribed (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (known : Known E G (Cfg.one T t c p o) q)
    (h : ShowsReturn M sem E G q T t o c p)
    (hs : (sys M sem E).SReach (G, Cfg.one T t c p o, q) (K, Cfg.oneRet T t z r o, q)) :
    ShLeB387 M sem E G (G, Cfg.one T t c p o, q) (K, Cfg.oneRet T t z r o, q) :=
  Proofs.prescribed hW hE hsem known h hs

/-- Recover both clauses of the revised predicate from a common witness at each terminating start. -/
theorem of_shows_return (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hc : Supports (↑D : Set A) c)
    (h : ∀ (E : Env A W F Y) [MulAction (FinPerm A) E.Q] (G : Finset A) (q : E.Q) t T o,
      D ⊆ G → Start E G T t p o q → Fits sem (Cfg.one T t c p o) (E.part q) →
      (∃ σ q', Ends M sem E G (Cfg.one T t c p o) q σ q') → ShowsReturn M sem E G q T t o c p) :
    DetThruDone M sem D c p :=
  Proofs.of_shows_return hW hE hsem hc h

end SSA.Pool.DoneBind
