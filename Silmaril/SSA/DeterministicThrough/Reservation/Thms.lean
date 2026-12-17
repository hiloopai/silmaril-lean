module

public import Silmaril.SSA.DeterministicThrough.Clean.Thms
import Silmaril.Proofs.SSA.DeterministicThrough.Reservation

/-! Forgetting auxiliary names in Neel Krishnaswami's §7.14 (T3). -/

public section

universe u

namespace SSA.Pool

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F}
  (hw : NomSepAlg.W1 A W) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

variable {c c' : Tree (thrSigF A F S).R X}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {K L : Finset A} {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q} {σ : Cfg A S W F X}

variable {s : Finset A}

include hw he hs

/-- (T3) Remove a private reservation when the thread is supported by the
remaining names. The endpoint may have changed the table. -/
theorem DetThru.forget (hc : Supports (↑D : Set A) c)
    (h : DetThru M sem (D ∪ s) c p) : DetThru M sem D c p :=
  DeterministicThroughProofs.DetThru.forget hw he hs hc h

/-- (T3) Both conditional existence and replay survive forgetting names. -/
theorem DetThruDone.forget (hc : Supports (↑D : Set A) c)
    (h : DetThruDone M sem (D ∪ s) c p) : DetThruDone M sem D c p :=
  DeterministicThroughProofs.DetThruDone.forget hw he hs hc h

end SSA.Pool

namespace SSA.SC.Pool.DetThru
export _root_.SSA.Pool.DetThru (forget)
end SSA.SC.Pool.DetThru

namespace SSA.SC.Pool.DetThruDone
export _root_.SSA.Pool.DetThruDone (forget)
end SSA.SC.Pool.DetThruDone
