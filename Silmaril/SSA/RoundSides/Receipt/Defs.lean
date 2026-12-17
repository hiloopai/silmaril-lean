module

public import Silmaril.SSA.RoundSides.Observer.Thms

/-! Outbox transfers in Neel Krishnaswami's SC pool. -/

@[expose] public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

/-- While an inside thread entry is running, either the pool retains
its run token or the postcondition admits no outside keys. -/
def Retained (sem : F → Set (Part A W F)) (m : Sides A) (σ : Cfg A S W F X) : Prop :=
  ∀ a Q, a ∈ m.inside → σ.th.val a = some (Q, .running) →
    σ.tok.val a = some Q ∨ PostSafe sem m Q

/-- Only a receipt of the run token of a still-running, freshly created
inside entry needs a certificate. Results of ids from the cut are unrestricted. -/
def SafeReceipt (sem : F → Set (Part A W F)) (m : Sides A) (T : Tbl A W F)
    (l : MvLbl A W F X) : Prop :=
  ∀ a x p Q, l = .cont a x p (some Q) → a ∈ m.inside →
    T.th.val a = some (Q, .running) → PostSafe sem m Q

end SSA.Pool.RoundSides
