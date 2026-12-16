module

public import Silmaril.Machine.MemInterface.V2.Sail.CASStage.Thms
public import Silmaril.SSA.CASStage.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.CASStage.Protocol.Replies

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.CASStage

open scoped SSA.ProdAlg
open Futex (Word)
open _root_.SSA (Val Ctx Tm LPart)
open _root_.SSA.Nom (Nominal FinPerm)
open _root_.SSA.RAV.Atomic (sig src StW)
open _root_.SSA.Designated.RAV.Atomic (interp casSpec)
open _root_.SSA.Designated.Ref (ThrModel CAssn OpSpec)

variable {A : Type}

/-- SSA reconstructs the same old value that Sail reports directly. -/
theorem observed_reply (expected old : Word) :
    SSA.CASStage.observed (encode (A := A) expected) (reply expected old) = encode old :=
  Proofs.observed_reply expected old

variable [DecidableEq A] [Infinite A] {Fam : Type} [Nominal A Fam]
    {N : sig.ThrDes} {T : ThrModel (interp A Fam) N} {Γ : Ctx sig}
    {app : Fam → Val A → T.Fml}
    {ha : ∀ (π : FinPerm A) (Q : Fam) (y : Val A), app (π • Q) (π • y) = π • app Q y}

/-- Read the typed CAS postcondition at the translated Sail reply. This
decodes an assertion. It does not manufacture protocol ownership from bytes. -/
theorem readback_reply (a : (casSpec T app ha).AnnIn Γ) (v : Tm sig .pure Γ (src .cas))
    (e : Tm sig .pure Γ .unit) (F G : CAssn T Γ) (γ : (interp A Fam).env Γ)
    (expected old : Word) (hw : ((interp A Fam).val v γ).2.1 = encode expected)
    (p : LPart A (StW A Fam) T.Fml) :
    p ∈ (SSA.CASStage.readback a v e F G).sat (γ, reply expected old) ↔
      p ∈ ((OpSpec.preAt a v e).star (if old = expected then G else F)).sat γ ∧
        (T.sem (app (a.at γ).fam (encode old))).Nonempty :=
  Proofs.readback_reply a v e F G γ expected old hw p

end Silmaril.Machine.MemInterface.V2.Sail.CASStage
