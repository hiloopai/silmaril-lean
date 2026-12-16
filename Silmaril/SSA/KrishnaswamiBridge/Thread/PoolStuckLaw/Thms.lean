module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Defs
import Silmaril.Proofs.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolStuckLaw.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

/-- Two cells of one lock, as parts. -/
theorem join_cell {ℓ : 𝔸} {c₁ c₂ c : LCell Fml} (h : Cell.cjoin c₁ c₂ c) :
    Join (cell W ℓ c₁) (cell W ℓ c₂) (cell W ℓ c) :=
  proof_join_cell h

/-- The names of a cell: the lock, and the names of its formula. -/
theorem supports_cell {D : Finset 𝔸} {ℓ : 𝔸} {c : LCell Fml} (hℓ : ℓ ∈ D)
    (hc : supp c.fml ⊆ D) : Supports (↑D : Set 𝔸) (cell W ℓ c) :=
  proof_supports_cell hℓ hc

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool of one thread with the half of the cell of `ℓ`, not held, fits the half that is held:
the lock is held, by the environment. -/
theorem fitsAt_held {ℓ t : 𝔸} {R : Fml} (hR : Precise sem R)
    (c : Tree (thrSigF 𝔸 Fml S).R X) :
    FitsAt sem (Cfg.one (heldTbl ℓ R) t c (cell W ℓ (halfCell false R)) none)
      (cell W ℓ (halfCell true R)) (cell W ℓ (LCell.full true R)) :=
  proof_fitsAt_held hR c

/-- The names of that start, beside the environment that does not move. -/
theorem start_held {ℓ t : 𝔸} {R : Fml} {D : Finset 𝔸} (hℓ : ℓ ∈ D) (ht : t ∈ D)
    (hRD : supp R ⊆ D) :
    Start (Env.still X (cell W ℓ (halfCell true R))) D (heldTbl ℓ R) t
      (cell W ℓ (halfCell false R)) none PUnit.unit :=
  proof_start_held hℓ ht hRD

/-! ## Stuck at an `acquire`, and not stuck at a `ret` -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **A thread at `acquire ℓ`, with `ℓ` held in the table, beside an environment that has no move from
`q`, is stuck at `q`**, at once. -/
theorem stuckAt_acquire_held {E : Env 𝔸 W Fml X} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t ℓ : 𝔸}
    {R : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hT : T.lk.val ℓ = some (R, .held))
    (hE : ∀ B N l acc q', ¬ E.move q B N l acc q') :
    StuckAt M sem E D (Cfg.one T t (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p o) q q :=
  proof_stuckAt_acquire_held hT hE

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
/-- **The pool of `ret x` is not stuck beside the environment that does not move**: it has its step,
and after it the pool has no thread. -/
theorem not_stuckAt_ret {g : Part 𝔸 W Fml} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} {o : Option Fml}
    (hfit : Fits sem (Cfg.one T t (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p o) g) :
    ¬ StuckAt M sem (Env.still X g) D (Cfg.one T t (Tree.ret x) p o) PUnit.unit PUnit.unit :=
  proof_not_stuckAt_ret hfit

/-! ## `acquire ℓ; release ℓ; ret x ≤ ret x` fails with the fifth clause -/

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- **The fifth clause fails of `acquire ℓ; release ℓ; ret x` and `ret x`**, at the half of a lock with a
precise formula, whatever names are known (refinement.md 4.3).  Beside the environment that has
the other half, held, and does not move, the left waits for the lock: it is stuck.  The right
returns. -/
theorem not_showsStuckS_acquire_release {R : Fml} (hR : Precise sem R) (ℓ : 𝔸) (x : X)
    (s : Finset 𝔸) :
    ¬ ShowsStuckS M sem (fun _ => ∅) s
      (acquireN ℓ (releaseN ℓ (Tree.ret x) : Tree (thrSigF 𝔸 Fml S).R X)) (Tree.ret x)
      (cell W ℓ (halfCell false R)) :=
  proof_not_showsStuckS_acquire_release hR ℓ x s

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- A cell of `m` and a cell of `ℓ`. -/
theorem join_cell_cell2 {ℓ m : 𝔸} (hℓm : ℓ ≠ m) (cℓ cm : LCell Fml) :
    Join (cell W m cm) (cell W ℓ cℓ) (cell2 W ℓ cℓ m cm) :=
  proof_join_cell_cell2 hℓm cℓ cm

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- Two parts with cells of the two locks. -/
theorem join_cell2 {ℓ m : 𝔸} {a a' b b' c c' : LCell Fml} (h : Cell.cjoin a b c)
    (h' : Cell.cjoin a' b' c') :
    Join (cell2 W ℓ a m a') (cell2 W ℓ b m b') (cell2 W ℓ c m c') :=
  proof_join_cell2 h h'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The names of the cells of two locks. -/
theorem supports_cell2 {D : Finset 𝔸} {ℓ m : 𝔸} {cℓ cm : LCell Fml} (hℓ : ℓ ∈ D) (hm : m ∈ D)
    (hcℓ : supp cℓ.fml ⊆ D) (hcm : supp cm.fml ⊆ D) :
    Supports (↑D : Set 𝔸) (cell2 W ℓ cℓ m cm) :=
  proof_supports_cell2 hℓ hm hcℓ hcm

/-- Two halves that are not held are the cell, not held. -/
theorem cjoin_half_free (R : Fml) :
    Cell.cjoin (halfCell false R) (halfCell false R) (LCell.full false R) :=
  proof_cjoin_half_free R

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem tbl2_lk_left (ℓ : 𝔸) (R : Fml) (m : 𝔸) (R' : Fml) :
    (tbl2 (W := W) ℓ R m R').lk.val ℓ = some (R, .free emp) :=
  proof_tbl2_lk_left ℓ R m R'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem tbl2_lk_right {ℓ m : 𝔸} (hℓm : ℓ ≠ m) (R R' : Fml) :
    (tbl2 (W := W) ℓ R m R').lk.val m = some (R', .held) :=
  proof_tbl2_lk_right hℓm R R'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem tbl2_lk_ne {ℓ m x : 𝔸} (hx : x ≠ ℓ) (hx' : x ≠ m) (R R' : Fml) :
    (tbl2 (W := W) ℓ R m R').lk.val x = none :=
  proof_tbl2_lk_ne hx hx' R R'

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- The pool of one thread with a half of each lock, not held, fits the other halves, that of `m`
held: `ℓ` is free and `m` is held, by the environment. -/
theorem fitsAt_two {ℓ m t : 𝔸} (hℓm : ℓ ≠ m) {R R' : Fml} (hR : Precise sem R)
    (hR' : Precise sem R') (hemp : (emp : Part 𝔸 W Fml) ∈ sem R)
    (c : Tree (thrSigF 𝔸 Fml S).R X) :
    FitsAt sem (Cfg.one (tbl2 ℓ R m R') t c (cell2 W ℓ (halfCell false R) m (halfCell false R')) none)
      (cell2 W ℓ (halfCell false R) m (halfCell true R'))
      (cell2 W ℓ (LCell.full false R) m (LCell.full true R')) :=
  proof_fitsAt_two hℓm hR hR' hemp c

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
/-- It is an environment with names: it has the lock and the names of its two parts for good. -/
theorem Env.acq_named {ℓ : 𝔸} {g₀ g₁ : Part 𝔸 W Fml} {G : Finset 𝔸} (hℓ : ℓ ∈ G)
    (hg₀ : supp g₀ ⊆ G) (hg₁ : supp g₁ ⊆ G) : (Env.acq X ℓ g₀ g₁).Named G :=
  Env.proof_acq_named hℓ hg₀ hg₁

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
/-- **The fifth clause fails of `acquire ℓ; acquire m; r` and `acquire m; acquire ℓ; r`**, at a half of each of two
locks with precise formulas, the first of which has the empty part (refinement.md 4.1, 4.3).  The
environment holds `m`, has a half of `ℓ`, and has one move: it takes `ℓ`.  The left takes `ℓ` and waits for
`m`; the move of the environment is refused: stuck at the first state.  The right waits for `m` with
nothing, and has no other run; the environment has its move: not stuck there. -/
theorem not_showsStuckS_acquire_acquire {R R' : Fml} (hR : Precise sem R)
    (hR' : Precise sem R') (hemp : (emp : Part 𝔸 W Fml) ∈ sem R) {ℓ m : 𝔸} (hℓm : ℓ ≠ m)
    (r : Tree (thrSigF 𝔸 Fml S).R X) (s : Finset 𝔸) :
    ¬ ShowsStuckS M sem (fun _ => ∅) s (acquireN ℓ (acquireN m r)) (acquireN m (acquireN ℓ r))
      (cell2 W ℓ (halfCell false R) m (halfCell false R')) :=
  proof_not_showsStuckS_acquire_acquire hR hR' hemp hℓm r s

end Pool

end SSA
