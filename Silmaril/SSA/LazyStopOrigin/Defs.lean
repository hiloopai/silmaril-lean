module

public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazy.Defs

/- Independent Silmaril proof (2026-12-17) for the stop restriction in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15 at
   acc83fbe422fbbfd473dd95b4902e70a8811e6bc. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.Pool.StopOrigin

open Nom SepAlg
open scoped Pointwise ProdAlg
universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W Fml X : Type u} {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]

/-- A run token with no thread-table entry whose formula admits a nonempty part. -/
structure NontrivialOrphan (sem : Fml → Set (Part 𝔸 W Fml)) (T : Tbl 𝔸 W Fml)
    (z : Part 𝔸 W Fml) (a : 𝔸) (Q : Fml) : Prop where
  missing : T.th.val a = none
  token : z.2.2.2.val a = some ⟨Q⟩
  nontrivial : ∃ p ∈ sem Q, p ≠ emp

/-- One-step matches preserve the mark and the entire successor state.
The two systems also agree on reachability and infinitely marked runs. -/
structure RunAgreement {A : Type u} (U V : Sys A) (s : A) : Prop where
  step : ∀ a b, U.step a b ↔ V.step a b
  move : ∀ a, U.Reach s a → ∀ m b, U.move a m b ↔ V.move a m b
  reach : ∀ b, U.Reach s b ↔ V.Reach s b
  div : ∀ b, U.Div b ↔ V.Div b
  inf : U.Inf s ↔ V.Inf s

open SSA.V2a3fbcd1.SC.Pool (LzSt LzBd)
open SSA.V2a3fbcd1.SC.Pool.Env (rest lazy)
open SSA.SC.Pool (stripTok)

variable {Y : Type u}
variable [∀ i, Nominal 𝔸 (S.Arg i)] [∀ i, Nominal 𝔸 (S.Ret i)] [Nominal 𝔸 Y] [Nominal 𝔸 X]

/-- The stop premise on the rest layer only, before adding the binding phases. -/
def guardedRest (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (hid : E.Q → Finset 𝔸)
    (Rs : X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    Env 𝔸 W Fml X :=
  let R := rest M sem E G hid Rs F
  { R with move := fun v B N l b w => R.move v B N l b w ∧
      (∀ a p, l = MvLbl.node (.stop a p) → stripTok (LzSt.priv v) p = p) }

/-- Use exactly the two binding phases of the original observer, retaining its state and part. -/
def guarded (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (hid : E.Q → Finset 𝔸)
    (Rs : X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    Env 𝔸 W Fml X :=
  let R := guardedRest M sem E G hid Rs F
  { lazy M sem E G hid Rs F with move := (R.late sem (LzBd (S := S) (Y := Y) (Z := X))).move }

/-- The observer states and their permutation action are unchanged. -/
instance guardedMulAction (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (hid : E.Q → Finset 𝔸)
    (Rs : X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop) (F : E.Q → Prop) :
    MulAction (FinPerm 𝔸) (guarded M sem E G hid Rs F).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (lazy M sem E G hid Rs F).Q)

end SSA.Pool.StopOrigin
