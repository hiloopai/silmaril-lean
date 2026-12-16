module

public import Silmaril.SSA.LockAnnotations.Table.Defs
import Silmaril.Proofs.SSA.LockAnnotations.Table

/-! The table component of Neel Krishnaswami's pool observations
(*ssa-v2*, concurrent/equations.md §4.16). -/

public section
namespace SSA.LockAnnotations.Table

open Nom SepAlg Pool
open scoped ProdAlg
universe u
variable {A F W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  {sem : F → Set (Part A W F)} {M : Machine A S W}
  {D : Finset A} {w : W} {t : A} {R R' : F} {k k' : A → X} {σ : Cfg A S W F X}

/-- With an empty table and stationary empty frame, every final
configuration records the chosen annotation and its deposited part. -/
theorem recorded (he : Ends M sem (Env.still X emp) D
    (Cfg.closed t (create R k) (w, emp)) .unit σ .unit) :
    ∃ ℓ r, r ∈ sem R ∧ σ.lk = FMap.empty.insert ℓ (R, .free r) :=
  Proofs.recorded he

/-- An available precise deposit suffices to construct an actual final
configuration. The caller may reserve any finite set of names. -/
theorem possible {r p : Part A W F}
    (hR : Precise sem R) (hm : r ∈ sem R) (hj : Join r p (w, emp)) :
    ∃ σ, Ends M sem (Env.still X emp) D
      (Cfg.closed t (create R k) (w, emp)) .unit σ .unit :=
  Proofs.possible hR hm hj

variable [Nominal A X]

/-- Even one direction of pool inclusion forces literal equality of
the formulas. The two return functions may differ. -/
theorem formula_eq {r p : Part A W F}
    (hR : Precise sem R) (hm : r ∈ sem R) (hj : Join r p (w, emp))
    (hs : ShowsLe M sem D (create R k) (create R' k') (w, emp)) : R = R' :=
  Proofs.formula_eq hR hm hj hs

end SSA.LockAnnotations.Table
