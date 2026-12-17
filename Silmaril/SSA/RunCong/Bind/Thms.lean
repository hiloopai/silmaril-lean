module

public import Silmaril.SSA.RunCong.Bind.Defs
import Silmaril.Proofs.SSA.RunCong.Bind.Merge

/-!
# Right congruence of sequencing on valid runs

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.15,
row 1, revision `212a869c4e9041f8e76f2ae708ad5dfabe25f039`.
Independent proofs of his run-based congruences, 2026-12-17.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.RunCong.Bind

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F Y} {d d' : Z → Tree (thrSigF A F S).R Y}
  {u u' : State S E} {v v' : Shadow S E Z}

/-- Before a return, a step in the reading for `d` gives one actual step
of the composite with `d'`. The second pool can already have live threads. -/
theorem rmerge_step (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a)
    (read : Reads sem E d' u v) (nr : NoRet v.2.1) (st : (W3r M sem E d).joined.step v v') :
    ∃ u', (sys M sem E).step u u' ∧ Reads sem E d' u' v' :=
  Proofs.rmerge_step hW hM read nr st

/-- Reassemble an observer move, preserving its mark when present. -/
theorem rmerge_move (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a) {b : Bool}
    (read : Reads sem E d' u v) (hm : (W3r M sem E d).joined.move v b v') :
    ∃ b' u', (sys M sem E).move u b' u' ∧ (b = true → b' = true) ∧ Reads sem E d' u' v' :=
  Proofs.rmerge_move hW hM read hm

end SSA.RunCong.Bind
