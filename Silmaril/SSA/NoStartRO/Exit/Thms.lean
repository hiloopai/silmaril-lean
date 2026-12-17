module

public import Silmaril.SSA.KrishnaswamiTotalClosures.Thread.PoolTotBelow.Thms
public import Silmaril.SSA.NoStartRO.Defs
import Silmaril.Proofs.SSA.NoStartRO.Exit

/-! Inhabitation of an exit in Neel Krishnaswami's SC total relations.
These are independent Silmaril theorems. No fitting pool is required. -/

public section

universe u
namespace SSA.NoStartRO

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
  {D : Finset A} {p : Part A W F} {c : Tree (thrSigF A F S).R X}
  {m : WithTop ℕ} {O : Finset ℕ} {Q : PostT A W F X} {Sp : PostP A W F}

/-- The empty frame suffices for a free cell redeemable for the empty part. -/
theorem reserved_cell {a : A} {R : F} (h : Deposit sem a R emp) :
    Reserved sem (cell W a (LCell.full false R)) :=
  Proofs.reserved_cell h

/-- A threadwise total proof with no admissible wait gives an inhabited
return or stop post at the initial lockset. -/
theorem thread_exit (low : ∀ B, ¬ Below (lvl B) m O) (res : Reserved sem p)
    (total : M.SafeDTotRev True sem lvl Q Sp D c p m O) :
    ∃ E, D ⊆ E ∧ ((Q O E).Nonempty ∨ (Sp O E).Nonempty) :=
  Proofs.thread_exit low res total

/-- The same conclusion survives hereditary prefix replacement. This
is post inhabitation. It does not assert the existence of a pool run. -/
theorem hereditary_exit (low : ∀ B, ¬ Below (lvl B) m O) (res : Reserved sem p)
    (total : SC.Pool.TotCl M sem lvl Q Sp D c p m O) :
    ∃ E, D ⊆ E ∧ ((Q O E).Nonempty ∨ (Sp O E).Nonempty) :=
  Proofs.hereditary_exit low res total

/-- A pointwise witness has no root stop post. Its return post is inhabited. -/
theorem below_exit (low : ∀ B, ¬ Below (lvl B) m O) (res : Reserved sem p)
    (total : SC.Pool.TotBelow M sem lvl Q D c p m O) :
    ∃ E, D ⊆ E ∧ (Q O E).Nonempty := by
  obtain ⟨_, _, sub, _, h⟩ := total
  obtain ⟨E, le, post⟩ := thread_exit low res h
  exact ⟨E, sub.trans le, post.resolve_right Set.not_nonempty_empty⟩

end SSA.NoStartRO
