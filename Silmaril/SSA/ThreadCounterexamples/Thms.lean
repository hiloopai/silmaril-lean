module

public import Silmaril.SSA.ThreadCounterexamples.Defs
public import Silmaril.SSA.Krishnaswami.Conc.CtxTy.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqPool.Thms
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms
import Silmaril.Proofs.SSA.ThreadCounterexamples.Typing
import Silmaril.Proofs.SSA.ThreadCounterexamples.Shared
import Silmaril.Proofs.SSA.ThreadCounterexamples.Names
import Silmaril.Proofs.SSA.ThreadCounterexamples.IDs
import Silmaril.Proofs.SSA.ThreadCounterexamples.Observed
import Silmaril.Proofs.SSA.ThreadCounterexamples.Equations

/-!
# Two invalid equations in Neel Krishnaswami's concurrent SSA

New proofs for *ssa-v2*, `notes/concurrent/equations.md` §4.13.
The pool calculations apply to both standard ghost machines. The
`output` results use the original scheduler of the full model.
See `docs/ssa/guides/ssa-thread-counterexamples.md` for public client examples.
-/

public section

namespace SSA.ThreadCounterexamples

open Nom Ref SSA.Std ClosedPoolSafety DeadlockOutcomes
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Ax : CAx (thr 𝔸)}
  {M : Machine 𝔸 (model 𝔸).sig (Heap 𝔸)}

/-! ## Shared acquire–release -/

/-- The child returns its half-share. Either fragment is typable in either mode. -/
theorem borrower_der (take : Bool) (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect
      (.reg μ (borrowerType 𝔸) (borrower take) (borrowerPre 𝔸) Fx.none) :=
  Proofs.borrower_der take μ

/-- A typed context holds the other half-share across the join. -/
theorem sharedCtx_der :
    CCtxDer (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect (borrowerType 𝔸) (borrowerPre 𝔸)
      (.reg (returns 𝔸 .unit) sharedCtx (root 𝔸 [])) :=
  Proofs.sharedCtx_der

theorem shared_der (take : Bool) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect
      (.reg .part (returns 𝔸 .unit) (shared take) (root 𝔸 []) Fx.none) :=
  Proofs.shared_der take

/-- The only outcome is deadlock with the acquisition and a clean exit without it. -/
theorem shared_pool (hE : M.Equivariant) (hI : M.NoInvent) (take : Bool) (w : Heap 𝔸) :
    pool M (closedPool (shared take)) w =
      {if take then .deadlock else .exit (Res.mk ∅ (PUnit.unit, w))} :=
  Proofs.shared_pool hE hI take w

/-- Even after blocked runs are erased, the right side has an exit that the left lacks. -/
theorem shared_output (take : Bool) (w : Heap 𝔸) :
    output (shared take) w = if take then some ∅ else some {some (Res.mk ∅ (PUnit.unit, w))} :=
  Proofs.shared_out (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) take w

theorem shared_counterexample (w : Heap 𝔸) : output (shared true) w ≠ output (shared false) w :=
  Proofs.shared_ne (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) w

/-- No total derivation of the deadlocking closed program at this contract and any effect. -/
theorem shared_not_total (ε : Fx) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .tot (returns 𝔸 .unit) (shared true) (root 𝔸 []) ε) :=
  Proofs.shared_not_total ε

/-- Open pool equality at the half-share precondition fails. -/
theorem borrower_not_poolEqAt :
    ¬ PoolEqAt (borrower true) (borrower false) (borrowerPre 𝔸) :=
  Proofs.borrower_not_poolEqAt

/-- Neither flag of the full standard calculus derives the equation at this precondition. -/
theorem borrower_not_derivable (flag : Bool) (K : LTyR (thr 𝔸).parts [.base .lck] (.arr .unit)) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqReg flag K (borrower true) (borrower false) (borrowerPre 𝔸)) :=
  Proofs.borrower_not_derivable flag K

/-! ## Comparable thread identifiers -/

variable {a b c d : 𝔸}

/-- The same handle is consumed directly or passed to a relay. -/
theorem relay_der (proxy : Bool) (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect (.reg μ (returns 𝔸 idsTy).wk
      (relay proxy) (relayPre 𝔸) Fx.none) :=
  Proofs.relay_der proxy μ

theorem idsCtx_der :
    CCtxDer (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect (returns 𝔸 idsTy).wk (relayPre 𝔸)
      (.reg (returns 𝔸 idsTy) idsCtx (root 𝔸 [])) :=
  Proofs.idsCtx_der

/-- The closed programs are typable in both partial and total mode. -/
theorem ids_der (proxy : Bool) (μ : Mode) :
    CDerOn (specs 𝔸) (eff 𝔸) Ax CRule.NoEqEffect
      (.reg μ (returns 𝔸 idsTy) (ids proxy) (root 𝔸 []) Fx.none) :=
  Proofs.ids_der proxy μ

/-- Comparison does not depend on the representative of a nominal result. -/
theorem sameID_mk (B : Finset 𝔸) (a b : 𝔸) (w : Heap 𝔸) :
    SameID (Res.mk B ((a, b), w)) ↔ a = b :=
  Proofs.sameID_mk B a b w

/-- For two private names fresh for the same heap, equality is the only distinction. -/
theorem private_pair_eq {w : Heap 𝔸} (ha : a ∉ supp w) (hb : b ∉ supp w)
    (hc : c ∉ supp w) (hd : d ∉ supp w) :
    Res.mk {b, a} ((a, b), w) = Res.mk {d, c} ((c, d), w) ↔ (a = b ↔ c = d) :=
  Proofs.private_pair_eq ha hb hc hd

/-- Every scheduling and allocation choice gives the same nominal exit. -/
theorem ids_pool (hE : M.Equivariant) (hI : M.NoInvent) (proxy : Bool) (w : Heap 𝔸)
    (ha : a ∉ supp w) (hb : b ∉ supp w) (he : a = b ↔ proxy = false) :
    pool M (closedPool (ids proxy)) w = {.exit (Res.mk {b, a} ((a, b), w))} :=
  Proofs.ids_pool hE hI proxy w ha hb he

theorem ids_output (proxy : Bool) (w : Heap 𝔸)
    (ha : a ∉ supp w) (hb : b ∉ supp w) (he : a = b ↔ proxy = false) :
    output (ids proxy) w = some {some (Res.mk {b, a} ((a, b), w))} :=
  Proofs.ids_out (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) proxy w ha hb he

/-- A unique result exists at every heap. Its components agree exactly for direct join. -/
theorem ids_observation (proxy : Bool) (w : Heap 𝔸) :
    ∃ r, output (ids proxy) w = some {some r} ∧ (SameID r ↔ proxy = false) :=
  Proofs.ids_observation (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) proxy w

theorem ids_counterexample (w : Heap 𝔸) : output (ids true) w ≠ output (ids false) w :=
  Proofs.ids_ne (Machine.withGhost_equivariant equivariant)
    (Machine.withGhost_noInvent noInvent Heap.w1) w

/-- The open relay equation fails at the handle precondition. -/
theorem relay_not_poolEqAt : ¬ PoolEqAt (relay true) (relay false) (relayPre 𝔸) :=
  Proofs.relay_not_poolEqAt

/-- Both flags and every result contract of the indicated shape are covered. -/
theorem relay_not_derivable (flag : Bool) (K : LTyR (thr 𝔸).parts [.base .tid] (.arr idsTy)) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.eqReg flag K (relay true) (relay false) (relayPre 𝔸)) :=
  Proofs.relay_not_derivable flag K

end SSA.ThreadCounterexamples
