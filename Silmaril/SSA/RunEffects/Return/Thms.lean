module

public import Silmaril.SSA.RunEffects.Return.Defs
public import Silmaril.SSA.RunEffects.Reservation.Thms
public import Silmaril.SSA.RunEffects.Locks.Thms
import Silmaril.Proofs.SSA.RunEffects.Return

/-! Return bounds at fitting starts for **Neel Krishnaswami**, §7 (E2). -/

public section

namespace SSA.RunEffects.Reserved

universe u

open Nom Pool Refinement
open scoped ProdAlg

variable {A F W X : Type u} [DecidableEq A] [Infinite A] [Nominal A F] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {Sp : Finset A → Set (Part A W F)} {D : Finset A}
  {c d : Tree (thrSigF A F S).R X} {p : Part A W F}

variable {K : Finset A} {x y : X} {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {q : E.Q} {T : Tbl A W F} {t : A} {o : Option F}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
/-- Any named observer giving a fit can be replaced by a stationary one. -/
theorem Admits.of_start (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    Admits sem c p :=
  Proofs.admits st fit

/-- At every fitting start, there is an autonomous run to the exact return configuration. -/
theorem exists_end (le : LeRet M sem D c (Tree.ret x) p) (sub : D ⊆ K)
    (st : Start E K T t p o q) (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    ∃ K', (sys M sem E).SReach (K, Cfg.one T t c p o, q) (K', Cfg.oneRet T t x p o, q) :=
  Proofs.finish le sub st fit

/-- The abstract bound inhabits every constant run post on this domain. -/
theorem Admits.mem_post {Q : Set (X × Part A W F)} (a : Admits sem c p)
    (le : LeRet M sem D c (Tree.ret x) p) (v : ValidRuns M sem (fun _ => Q) (fun _ => ∅) D c p) :
    (x,p) ∈ Q :=
  Proofs.mem_post a le v

/-- In the absence of a fitting start only the support checks constrain the order. -/
theorem le_of_no_start (h : ¬ Admits sem c p) (hc : Supports (↑D : Set A) c)
    (hd : Supports (↑D : Set A) d) : LeRet M sem D c d p :=
  Proofs.no_start h hc hd

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] in
/-- A full unheld lock would have to store an invariant witness. -/
theorem no_start_empty_lock {ℓ : A} {R : F} (empty : sem R = ∅) :
    ¬ Admits sem c (cell W ℓ (LCell.full false R)) :=
  Proofs.impossible_lock empty

/-- On admitted parts even the value of the return is unique. -/
theorem Admits.ret_unique (hw : NomSepAlg.W1 A W) (a : Admits sem c p)
    (h : LeRet M sem D c (Tree.ret x) p) (k : LeRet M sem D c (Tree.ret y) p) : x = y :=
  (Prod.mk.inj (a.mem_post (Q := {(y,p)}) h
    (k.validRuns hw (fun _ _ _ _ _ _ z => z) (.ret k.valid'.sup fun _ _ => rfl)))).1

theorem Admits.not_bot (hw : NomSepAlg.W1 A W) (a : Admits sem c p)
    (h : LeRet M sem D c (Tree.ret x) p) : ¬ LeRet M sem D c ⊥ p :=
  fun k => a.mem_post (Q := ∅) h
    (k.validRuns hw (fun _ _ _ _ _ _ z => z) (.bot _ _ _ _))

/-- With a full unheld lock and an empty invariant, bottom is below
every supported return. No possible starting pool witnesses an end. -/
theorem empty_lock_bot_le {ℓ : A} {R : F} (empty : sem R = ∅)
    (hx : Supports (↑D : Set A) (Tree.ret x : Tree (thrSigF A F S).R X)) :
    LeRet M sem D ⊥ (Tree.ret x) (cell W ℓ (LCell.full false R)) :=
  le_of_no_start (no_start_empty_lock empty) (fun π _ => Tree.smul_bot π) hx

end SSA.RunEffects.Reserved
