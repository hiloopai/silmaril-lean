module

public import Silmaril.SSA.RoundSides.Receipt.Defs
import Silmaril.Proofs.SSA.RoundSides.Receipt

/-! Run-token exclusivity and receipt in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

variable {a t : A} {Q : F} {p z : Part A W F} {l : MvLbl A W F X} {N : Finset A}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- Fitting excludes duplicate run tokens, so any outside stop is safe. -/
theorem retained_stop (keep : Retained sem m σ) (fit : FitsAt sem σ g z)
    (mv : Move sem σ g l τ g') : SafeStop m σ.toTbl l :=
  Proofs.retained_stop keep fit mv

/-- Native steps keep run tokens attached to running inside entries. -/
theorem retained_step (named : NamedKeys sem) (kn : Known E D σ q) (keep : Retained sem m σ)
    (st : Step M sem σ (E.part q) t B N τ) (dis : Disjoint B D) :
    Retained sem (m.after t B τ) τ :=
  Proofs.retained_step named kn keep st dis

/-- Observer receipt may remove such a token when its postcondition is safe. -/
theorem retained_move (named : NamedKeys sem) (h : Invariant sem E D₀ false m (D, σ, q))
    (keep : Retained sem m σ) (mv : Move sem σ g l τ g') (dis : Disjoint l.made D)
    (allow : SafeReceipt sem m σ.toTbl l) :
    Retained sem (m.add false l.made ∅) τ :=
  Proofs.retained_move named h keep mv dis allow

end SSA.Pool.RoundSides
