module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Route
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Select

/-! # Outcomes of the literal packed entry and each selected dispatcher block -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed

open Silmaril.Isotope
open LambdaSSA.Semantics (Env extend)
open LambdaSSA.Region (packedExitValue)

universe u v w x
variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ] {α : Type w} {σ : Type x}
  {b e n j : Nat} {R : Fin b → τ} {D : Fin e → τ} {β : BoundCtx τ n}
  {h : LambdaSSA.FiniteCFG Φ b e n} {instr : Φ → Value α → σ → Value α → σ → Prop}
  {faults : Φ → Value α → σ → σ → Prop} {env : Env α} {s t : σ} {a z : Value α}

/-- In the single-block CFG, zero recurs and one leaves via exit zero. -/
def Routed (b i : Nat) (v : Value α) (j : Nat) (z : Value α) : Prop :=
  if i < b then j = 0 ∧ z = packedExitValue i v else j = 1 ∧ z = packedExitValue (i - b) v

theorem entry_eval (h : LambdaSSA.FiniteCFG Φ b e n) :
    LambdaSSA.Semantics.Region.Eval instr env (entry h) s j z t ↔
      ∃ i v, LambdaSSA.Semantics.Region.Eval instr env h.entry.erase s i v t ∧ Routed b i v j z :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.body_eval h.entry

theorem row_eval (typed : h.HasType β R D) (i : Fin b) :
    LambdaSSA.Semantics.Region.Eval instr (extend env (packedExitValue i.val a)) (rows typed 0) s j z t ↔
      ∃ l v, LambdaSSA.Semantics.Region.Eval instr (extend env a) (h.block i).erase s l v t ∧
        Routed b l v j z :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.row_eval typed i

theorem entry_fault (h : LambdaSSA.FiniteCFG Φ b e n) :
    LambdaSSA.Semantics.Region.Fault instr faults env (entry h) s t ↔
      LambdaSSA.Semantics.Region.Fault instr faults env h.entry.erase s t :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.body_fault h.entry

theorem row_fault (typed : h.HasType β R D) (i : Fin b) :
    LambdaSSA.Semantics.Region.Fault instr faults (extend env (packedExitValue i.val a)) (rows typed 0) s t ↔
      LambdaSSA.Semantics.Region.Fault instr faults (extend env a) (h.block i).erase s t :=
  Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Packed.row_fault typed i

end Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed
