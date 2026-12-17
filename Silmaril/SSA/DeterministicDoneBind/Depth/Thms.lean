module

public import Silmaril.SSA.DeterministicDoneBind.Depth.Defs
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms
import Silmaril.Proofs.SSA.DeterministicDoneBind.Depth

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
  {d : Z → Tree (thrSigF A F S).R Y} {G : Finset A}

variable {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {p : Part A W F} {c : Tree (thrSigF A F S).R Z}

section Tree

variable {Act : Type u} {R : Act → Type u} {X : Type u}

/-- Bottom remains bottom at any depth. -/
theorem take_bot (n : ℕ) : takeActions n (⊥ : Tree R X) = ⊥ :=
  Proofs.take_bot n

/-- A positive budget preserves a return. -/
theorem take_ret (n : ℕ) (x : X) : takeActions (n + 1) (Tree.ret x : Tree R X) = Tree.ret x :=
  Proofs.take_ret n x

/-- A positive budget preserves the action and decrements the budget in every branch. -/
theorem take_node (n : ℕ) (s : Act) (k : R s → Tree R X) :
    takeActions (n + 1) (Tree.node s k) = Tree.node s (fun r => takeActions n (k r)) :=
  Proofs.take_node n s k

end Tree

omit [DecidableEq A] [Infinite A] in
/-- Counting all actions commutes with renaming. -/
theorem smul_take (π : FinPerm A) (n : ℕ) (a : Tree S.R Y) :
    π • takeActions n a = takeActions n (π • a) :=
  Proofs.smul_take π n a

variable {x : Tree (thrSigF A F S).R Y}

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
/-- Every interactive empty endpoint can be reproduced exactly at some finite action depth. -/
theorem finite_depth {σ : Cfg A S W F Y} {q' : E.Q}
    (endRun : Ends M sem E G (Cfg.one T t x p o) q σ q') :
    ∃ n, Ends M sem E G (Cfg.one T t (takeActions n x) p o) q σ q' :=
  Proofs.finite_depth endRun

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
/-- An end at bounded depth entails an end of the unbounded tree. -/
theorem end_of_depth {n : ℕ} (he : ∃ σ q', Ends M sem E G (Cfg.one T t (takeActions n x) p o) q σ q') :
    ∃ σ q', Ends M sem E G (Cfg.one T t x p o) q σ q' :=
  Proofs.end_of_depth he

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q] in
/-- When the prefix is not a return, move the bound to the continuation and decrease it by one. -/
theorem end_bounded_tail {n : ℕ} (hc : ∀ z, c ≠ Tree.ret z)
    (he : ∃ σ q', Ends M sem E G (Cfg.one T t (takeActions (n + 1) (Tree.bind c d)) p o) q σ q') :
    ∃ σ q', Ends M sem E G (Cfg.one T t (Tree.bind c (fun z => takeActions n (d z))) p o) q σ q' :=
  Proofs.end_bounded_tail hc he

/-- Restricting the depth of a supported continuation preserves soundness at this start. -/
theorem sound_bounded_tail (hW : NomSepAlg.W1 A W) (n : ℕ)
    (hc : Supports (↑G : Set A) c) (hd : FunSupports (↑G : Set A) d)
    (st : Start E G T t p o q) (hs : Sound M sem E (G, Cfg.one T t (Tree.bind c d) p o, q)) :
    Sound M sem E (G, Cfg.one T t (Tree.bind c (fun z => takeActions n (d z))) p o, q) :=
  Proofs.sound_bounded_tail hW n hc hd st hs

end SSA.Pool.DoneBind
