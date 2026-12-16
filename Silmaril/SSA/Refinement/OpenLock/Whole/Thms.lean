module

public import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Shares
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Progress
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Cycle
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Shift
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Commute
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Release
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Repartition
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Rival
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Proper
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Shared
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Mixed

/-!
# Whole locks in the five-clause SC order

Independent proofs for Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md`
§§4.3, 4.11 at `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. They extend his
two simulations to the observation of deadlock at a specified environment state.
-/

public section

namespace SSA.Refinement.OpenLock.Whole

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {sem : F → Set (Part A W F)}
  {D : Finset A} {ℓ m t : A} {R R' : F} {p a b : Part A W F}
  {E : Pool.Env A W F X} {q : E.Q}
  {c d r : Tree (thrSigF A F S).R X} {σ : Cfg A S W F X}
  {cl cm : LCell F}

/-- An unheld share at a distinct key survives acquisition, even if the frames overlap. -/
theorem acqThen (ne : ℓ ≠ m) (l : cl.held = false) (jl : Join a (cell W ℓ cl) p)
    (k : cm.held = false) (jm : Join b (cell W m cm) p) : AcqThen sem ℓ m p :=
  Proofs.acqThen ne l jl k jm

/-- In any fitting pool a whole unheld local cell forces a free table entry. -/
theorem free {g : Part A W F} (fit : Fits sem σ g) (val : σ.pool.val t = some (c, p))
    (full : Join a (cell W ℓ (LCell.full false R)) p) :
    ∃ v, σ.lk.val ℓ = some (R, .free v) :=
  Proofs.free fit val full

section Fractions

variable {T : Tbl A W F} {o : Option F} {p' g g' v z : Part A W F}

/-- Any split of the same combined thread and environment part fits with the same whole. -/
theorem repartition (fit : FitsAt sem (Cfg.one T t c p o) g z)
    (init : Join p g v) (next : Join p' g' v) : FitsAt sem (Cfg.one T t c p' o) g' z :=
  Proofs.repartition fit init next

/-- The partner can hold the complementary fraction or leave the lock free. -/
theorem complement (l : cl.held = false) (lt : cl.q < 1) (h : Bool) :
    ∃ c, c.held = h ∧ c.fml = cl.fml ∧ Cell.cjoin cl c (LCell.full h cl.fml) :=
  Proofs.complement l lt h

end Fractions

variable [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}

/-- Acquisition of that cell is enabled, even without a safety or scheduling assumption. -/
theorem full_steps (fit : Fits sem σ (E.part q))
    (val : σ.pool.val t = some (acquireN ℓ r, p))
    (full : Join a (cell W ℓ (LCell.full false R)) p) :
    ∃ w, (sys M sem E).step (D, σ, q) w :=
  Proofs.full_steps fit val full

section Refutations

variable {T : Tbl A W F} {g g' : Part A W F}

/-- The three G4 endpoints with Krishnaswami's rival, for any fitting parts admitting
the two contending acquisitions. No condition on the continuation. -/
theorem rival_test (ne : ℓ ≠ m) (l : cl.held = false) (jl : Join a (cell W ℓ cl) p)
    (held : T.lk.val m = some (R', .held))
    (act : TAct sem T g (.acquire ℓ emp) (T.lkIns ℓ (R, .held)) g')
    (fit : Fits sem (Cfg.one T t (pair ℓ m r) p none) g) :
    let E := Pool.Env.acq X ℓ g g'
    let σ := fun c => Cfg.one T t c p none
    Pool.StuckAt M sem E D (σ (pair ℓ m r)) ⟨false⟩ ⟨false⟩ ∧
    ¬ Pool.StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨false⟩ ∧
    Pool.StuckAt M sem E D (σ (pair m ℓ r)) ⟨false⟩ ⟨true⟩ :=
  Proofs.rival_test ne l jl held act fit

variable [Nominal A X] {x : X}

/-- At any proper share a stationary partner can separate an acquire from return. -/
theorem proper_one (pr : Precise sem cl.fml) (l : cl.held = false) (lt : cl.q < 1) :
    ¬ ShowsStuckS M sem (fun _ => ∅) D (acquireN ℓ r) (Tree.ret x) (cell W ℓ cl) :=
  Proofs.proper_one pr l lt

/-- At any two proper shares the first order fails the fifth clause against the second.
The first formula must admit the empty part. The second lock starts held. -/
theorem proper_pair (ne : ℓ ≠ m) (pr : Precise sem cl.fml) (pr' : Precise sem cm.fml)
    (ok : emp ∈ sem cl.fml) (l : cl.held = false) (k : cm.held = false)
    (lt : cl.q < 1) (lt' : cm.q < 1) :
    ¬ ShowsStuckS M sem (fun _ => ∅) D (pair ℓ m r) (pair m ℓ r) (cell2 W ℓ cl m cm) :=
  Proofs.proper_pair ne pr pr' ok l k lt lt'

/-- One lock is whole and the other shared. Both orders can be stuck beside
the same stationary partner. Observing the table at deadlock separates them. -/
theorem mixed_test (ne : ℓ ≠ m) (pr : Precise sem R) (pr' : Precise sem cm.fml)
    (ok : emp ∈ sem R) (k : cm.held = false) (lt : cm.q < 1) :
    let p := cell2 W ℓ (LCell.full false R) m cm
    let T := tbl2 (W := W) ℓ R m cm.fml
    let x := Cfg.one T ℓ (pair ℓ m r) p none
    let y := Cfg.one T ℓ (pair m ℓ r) p none
    ∃ B g, let E := Pool.Env.still X g
      D ⊆ B ∧ Start E B T ℓ p none .unit ∧ Fits sem x g ∧
      Pool.StuckAt M sem E B x .unit .unit ∧ Pool.StuckAt M sem E B y .unit .unit ∧
      ¬ Observations.PoolOrder M sem Observations.byTable E B x y .unit :=
  Proofs.mixed_test ne pr pr' ok k lt

end Refutations

section Moves

variable {T : Tbl A W F} {tk : FMap A F} {out : FMap A (X × Part A W F)}
  {rest p' v : Part A W F}

/-- Taking a whole lock preserves whether the environment has a move of each mark. -/
theorem moves (held : Held sem ℓ R v p' p) (tab : T.lk.val ℓ = some (R, .held))
    (full : Join a (cell W ℓ (LCell.full false R')) p) (b : Bool) :
    let before : Cfg A S W F X := ⟨T.lkIns ℓ (R, .free v), FMap.single t (c, p), tk, out, rest⟩
    let after : Cfg A S W F X := ⟨T, FMap.single t (d, p'), tk, out, rest⟩
    (∃ w, (sys M sem E).move (D, before, q) b w) ↔
      (∃ w, (sys M sem E).move (D, after, q) b w) :=
  Proofs.moves held tab full b

end Moves

variable [∀ k, Nominal A (S.Arg k)] [Nominal A X]
  {Sp : Finset A → Set (Part A W F)} {s : Finset A}

section Named

variable [MulAction (FinPerm A) E.Q]

/-- At a known start the thread can take the lock without extending the known names. -/
theorem take (hk : Known E D σ q) (fit : Fits sem σ (E.part q))
    (val : σ.pool.val t = some (acquireN ℓ r, p))
    (full : Join a (cell W ℓ (LCell.full false R)) p) :
    ∃ v p', σ.lk.val ℓ = some (R, .free v) ∧ Held sem ℓ R v p' p ∧
      (sys M sem E).step (D, σ, q) (D, (σ.withTbl (σ.toTbl.lkIns ℓ (R, .held))).setThr t r p', q) :=
  Proofs.take hk fit val full

/-- There is an exact two-step return to the same names, table, part, token and environment state. -/
theorem cycle (hW : NomSepAlg.W1 A W) {T : Tbl A W F} {o : Option F}
    (hk : Known E D (Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o) q)
    (fit : Fits sem (Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o) (E.part q))
    (full : Join a (cell W ℓ (LCell.full false R)) p) :
    ∃ u, (sys M sem E).step (D, Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o, q) u ∧
      (sys M sem E).step u (D, Cfg.one T t r p o, q) :=
  Proofs.cycle hW hk fit full

end Named

/-- Two distinct acquires commute on the no-fault domain if **either** cell is whole.
The continuation and stop post are arbitrary. -/
theorem acquire_acquire (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (x : Part A W F), x ∈ sem φ → π • x ∈ sem (π • φ))
    (ne : ℓ ≠ m)
    (one : Join a (cell W ℓ (LCell.full false R)) p ∨ Join a (cell W m (LCell.full false R)) p)
    (left : NoFault.Domain M sem Sp s (pair ℓ m r) p)
    (right : NoFault.Domain M sem Sp s (pair m ℓ r) p) :
    NoFault.EquivS M sem Sp s (pair ℓ m r) (pair m ℓ r) p :=
  Proofs.acquire_acquire hW hE hsem ne one left right

/-- A whole-cell round trip preserves all five observations on the no-fault domain. -/
theorem acquire_release (hW : NomSepAlg.W1 A W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm A) (φ : F) (x : Part A W F), x ∈ sem φ → π • x ∈ sem (π • φ))
    (full : Join a (cell W ℓ (LCell.full false R)) p)
    (left : NoFault.Domain M sem Sp s (acquireN ℓ (releaseN ℓ r)) p)
    (right : NoFault.Domain M sem Sp s r p) :
    NoFault.EquivS M sem Sp s (acquireN ℓ (releaseN ℓ r)) r p :=
  Proofs.acquire_release hW hE hsem full left right

end SSA.Refinement.OpenLock.Whole
