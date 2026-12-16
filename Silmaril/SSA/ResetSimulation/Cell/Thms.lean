module

public import Silmaril.SSA.ResetSimulation.Cell.Defs
import Silmaril.Proofs.SSA.ResetSimulation.Heap

/-! Check both §4.8 schemas before admitting them to the standard heap signature. -/

public section

namespace SSA.ResetSimulation.Cell

open Nom SepAlg Machine Ref SSA.Std BaseStructure Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : sig.LTy}
  (a : Tm sig .pure Γ (.base .loc)) {L : LTyR (model N) Γ k}
  {P : Assn (model N) Γ} {r : RTm (model N) Γ k .reg}

/-- At most one subheap at this address in a given whole. -/
theorem cell_precise : Silmaril.SSA.FixIgnores.Precise (ptAny (𝔸 := N) a) :=
  Proofs.cell_precise a

/-- A frame can already own the cell. -/
theorem not_available (γ : (model N).env Γ) : ¬ ((ptAny (𝔸 := N) a).wk (A := .unit)).Avail :=
  Proofs.not_available a γ

/-- Both endpoint typings and agreement in every frame. -/
theorem schema_valid {s : RTm (model N) Γ k .reg} (h : Cell.Schema L r s P) : EqReg L r s P :=
  Proofs.schema_valid h

/-- All derivations with the two source schemas are valid on the standard heap. -/
theorem sound {j : Judg (model N) (HeapTypicality.effects N)}
    (h : Der (Cell.signature N) (HeapTypicality.effects N) j) : j.Valid :=
  Proofs.sound h

/-- Cancel a refill before removing the same cell, with a typed continuation. -/
theorem absorb {ε : Fx} (h : Der (Std.specs N) (HeapTypicality.effects N) (.reg .part L r P ε)) :
    Der (Cell.signature N) (HeapTypicality.effects N)
      (.eqReg L (RTm.havoc (ptAny a) (.exhale .unit (ptAny a).wk r.wk))
        (.exhale .unit (ptAny a).wk r.wk) (P.star (ptAny a))) :=
  Proofs.absorb a h

/-- The recursive removal label ignores the cell contents. No availability premise. -/
theorem cell_cancel {A : sig.Ty} (v : Tm sig .pure (A :: Γ) (.base .loc))
    (hA : ∀ x : (model N).ty A, supp (𝔸 := N) x = ∅) (R : Assn (model N) (A :: Γ)) :
    Der (Cell.signature N) (HeapTypicality.effects N)
      (.eqLab (rest R) (hv (ptAny v) (remove (ptAny v) .stoup))
        (remove (ptAny v) .stoup) (inv R (ptAny v))) :=
  Proofs.cell_cancel v hA R

/-- The base M9 premise alone supplies the equation for a scoped round on a cell.
The exit handler is arbitrary, and both typings can be partial. -/
theorem fix_ignores {A : sig.Ty} {j : sig.LTy} {K : LTyR (model N) Γ j}
    {s : RTm (model N) Γ k (.lab j)}
    {t : RTm (model N) Γ (.prod j (.arr A)) (.lab (.arr A))}
    (v : Tm sig .pure (A :: Γ) (.base .loc)) (R : Assn (model N) (A :: Γ))
    (hA : ∀ x : (model N).ty A, supp (𝔸 := N) x = ∅)
    (hs : Der (signature N) (HeapTypicality.effects N) (.lab .part L s K))
    (ht : Scoped (signature N) (HeapTypicality.effects N) True
      (.lab .part (.prod K (inv R (ptAny v))) t (inv R (ptAny v))))
    (eq : Der (signature N) (HeapTypicality.effects N)
      (.eqLab (.prod K (inv R (ptAny v))) (onBack (ptAny v) t)
        (hv (ptAny v) (onBack (ptAny v) t)) (inv R (ptAny v)))) :
    Der (signature N) (HeapTypicality.effects N)
      (.eqLab L (.fix s t) (hv (ptAny v) (.fix s t)) (inv R (ptAny v))) := by
  obtain ⟨a⟩ := heap_structural N
  exact fix_scoped (cell_precise v) hA (cell_cancel v hA R) a ⟨trivial, trivial⟩ hs ht eq

end SSA.ResetSimulation.Cell
