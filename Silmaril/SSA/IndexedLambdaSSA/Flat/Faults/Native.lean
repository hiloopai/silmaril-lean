module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Local
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Reach

/-! # Native faults, including the state produced by the failing call -/

public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat

open Silmaril.Isotope Flat.Infinite Flat.Faults
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {p : Profile} {b B C e n l m : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop}
  {faults : Φ → Value α → σ → σ → Prop} {env : Env α} {s t : σ}
  {x : Point α σ} {g : FiniteCFG p Φ b e n} {h : LambdaSSA.FiniteCFG Φ B e n}

namespace Faults

/-- In a flat tree the primitive test cannot be satisfied by an
unrelated infinite loop. -/
theorem local_fault_iff (ι : Fin l → Fin m) (target : Fin m) (r : Flat p Φ l n) :
    LambdaSSA.Semantics.Region.Fault instr faults env (r.expandTo ι target).erase s t ↔
      LocalDivergence instr (fun f a m => faults f a m t) env r s :=
  (Proofs.SSA.IndexedLambdaSSA.Flat.Faults.flat_probe _).trans (local_iff ι target r)

theorem cfg_fault_iff {entry : LambdaSSA.Region Φ} {rows : Fin b → LambdaSSA.Region Φ} :
    LambdaSSA.Semantics.Region.Fault instr faults env (.cfg entry b rows) s t ↔
      ∃ x, Reach (Next instr env entry rows s) x ∧ FaultAt instr faults env entry rows s t x :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.cfg_fault_iff

theorem native_next (g : LambdaSSA.FiniteCFG Φ b e n) :
    Next instr env g.entry.erase (fun i => (g.block i).erase) s = NativeTransfer instr env g s :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.native_next g

theorem native_faultAt (g : LambdaSSA.FiniteCFG Φ b e n) :
    FaultAt instr faults env g.entry.erase (fun i => (g.block i).erase) s t x ↔
      NativeLocal instr (fun f a m => faults f a m t) env g s x :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.native_faultAt g

end Faults

namespace Infinite.Padding

/-- A faulting run has a finite reachable endpoint and a matching
primitive fault there. Either direction retains the final state. -/
theorem fault_iff (d : Padding g h) :
    LambdaSSA.Semantics.Region.Fault instr faults env h.erase s t ↔ Fails instr faults env g s t := by
  simp only [LambdaSSA.FiniteCFG.erase, cfg_fault_iff, native_next, native_faultAt,
    d.reached_primitive_iff, Fails, ReachesPrimitive]

/-- Any two legal lowerings agree in Isotope's existing observation
relation for every instruction, fault and divergence model. -/
theorem obs (d : Padding g h) {j : LambdaSSA.FiniteCFG Φ C e n} (other : Padding g j) :
    LambdaSSA.Region.Obs.{u, v, w} h.erase j.erase where
  eval := d.eval_iff.trans other.eval_iff.symm
  fault := d.fault_iff.trans other.fault_iff.symm
  diverges := d.external_iff.trans other.external_iff.symm

/-- The original binary table is a legal lowering of its own quotation.
The existence of an entry tree already guarantees a label. -/
def quote (p : Profile) (h : LambdaSSA.FiniteCFG Φ B e n) : Padding (FiniteCFG.quote p h) h :=
  let target : Fin (B + e) := ⟨0, native_labels h.entry⟩
  cast (congrArg (Padding (FiniteCFG.quote p h)) (FiniteCFG.expand_quote p target h))
    (expand (FiniteCFG.quote p h) target)

/-- Direct entry point when the starting graph is already binary. -/
theorem native_append_obs (h : LambdaSSA.FiniteCFG Φ B e n) {k : Nat}
    (target : Fin (B + k + e)) (extra : Fin k → LambdaSSA.Flat Φ (B + k + e) (n + 1)) :
    LambdaSSA.Region.Obs.{u, v, w} h.erase
      (Infinite.appendBlocks (FiniteCFG.quote .binary h) target extra).erase :=
  (quote .binary h).obs (appendBlocks _ target extra)

end Infinite.Padding
end Silmaril.SSA.IndexedLambdaSSA.Flat
