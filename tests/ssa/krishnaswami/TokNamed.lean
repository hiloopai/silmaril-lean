module

import Silmaril.SSA.KrishnaswamiTokNamed.Thms
import Silmaril.SSA.RoundNames.Repair.Thms

/-! Applications of Neel Krishnaswami's SC token and heap laws at cd7d3314
to the frame and repair questions of §4.15 in `notes/concurrent/refinement.md`. -/

namespace SSA.TokNamedClient

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A]

-- The permutation need not fix the other heap. Even a finite address space suffices.
example {h g z : Heap A} (π : FinPerm A) (j : Join h g z) (fixDom : ∀ a ∈ g.dom, π a = a) :
    ∃ z', Join h (π • g) z' :=
  SC.Std.heap_valSwap h g z π j fixDom

variable [Infinite A] {T : Pool.Tbl A (Heap A) (Std.Fml A)}
  {a : A} {Q : Std.Fml A} {r : Part A (Heap A) (Std.Fml A)}

-- A name absent from the postcondition cannot occur in the stopped thread's tokens.
example (good : T.Good (Designated.SC.Std.thr A).sem) (e : T.th.val a = some (Q, .stopped r))
    {w : A} (absent : w ∉ supp Q) : w ∉ supp r.2 :=
  fun hw => absent (SC.Pool.TokNamed.stopped (Std.tokNamed A) good e hw)

-- Combine the two laws on an entire satisfying part. The new whole
-- may differ on the heap but has exactly the old tokens.
example {f z : Part A (Heap A) (Std.Fml A)} {φ : Std.Body A} (hr : r ∈ φ.sem)
    (j : Join f r z) (π : FinPerm A) (fixBody : π • φ = φ) (fixDom : ∀ b ∈ r.1.dom, π b = b) :
    ∃ z', Join f (π • r) z' ∧ z'.2 = z.2 := by
  obtain ⟨w, hw⟩ := Std.heap_valSwap f.1 r.1 z.1 π j.1 fixDom
  have eq := SC.Std.Body.toks_smul π φ fixBody r hr
  refine ⟨(w, z.2), ⟨hw, ?_⟩, rfl⟩
  change Join f.2 (π • r.2) z.2
  rw [eq]
  exact j.2

-- For this value change, repair by acquire, edit and release is possible
-- exactly when the outside part holds a share of the lock.
example {S : ActSig} {X : Type} {σ : Pool.Cfg A S (Heap A) (Std.Fml A) X}
    {g : Part A (Heap A) (Std.Fml A)} (fit : Pool.Fits (Designated.SC.Std.thr A).sem σ g)
    (e : σ.lk.val a = some (Q, .free r)) (π : FinPerm A)
    (fixQ : ∀ b ∈ supp Q, π b = b) (fixDom : ∀ b ∈ r.1.dom, π b = b) :
    Pool.RoundNames.Repair (Designated.SC.Std.thr A).sem σ g a Q r (π • r) ↔ a ∈ g.2.2.1.dom := by
  obtain ⟨z, hz⟩ := fit
  have tok := Pool.TokNamed.free (SC.Std.tokNamed A) hz.good e
  have same : Pool.RoundNames.SameLayout r (π • r) := by
    constructor
    · change (π • r.1).dom = r.1.dom
      rw [Heap.smul_dom, FinPerm.map_eq_of_fixes fixDom]
    · exact supp_supports r.2 π (fun b hb => fixQ b (tok hb))
  have sat := (Designated.SC.Std.thr A).sem_smul π Q r (hz.good.free a Q r e)
  rw [supp_supports Q π fixQ] at sat
  rw [Pool.RoundNames.repair_iff ⟨z, hz⟩ e same]
  exact and_iff_left sat

end SSA.TokNamedClient
