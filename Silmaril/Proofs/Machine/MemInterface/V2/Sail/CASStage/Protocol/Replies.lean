module

public import Silmaril.Machine.MemInterface.V2.Sail.CASStage.Thms
public import Silmaril.SSA.CASStage.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.CASStage.Proofs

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
    SSA.CASStage.observed (encode (A := A) expected) (reply expected old) = encode old := by
  by_cases h : old = expected <;> simp [SSA.CASStage.observed, reply, h]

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
        (T.sem (app (a.at γ).fam (encode old))).Nonempty := by
  rw [SSA.CASStage.readback_iff, hw, observed_reply]
  by_cases h : old = expected
  · rw [reply, ite_eq_left h, ite_eq_left h, SSA.CASStage.hit_iff a v e F G γ p]
  · rw [reply, ite_eq_right h, ite_eq_right h, SSA.CASStage.miss_iff a v e F G γ (encode old) p, hw]
    exact ⟨fun hp => ⟨hp.1.1, hp.2⟩,
      fun hp => ⟨⟨hp.1, fun eq => h (encode_injective eq), hp.2⟩, hp.2⟩⟩

end Silmaril.Machine.MemInterface.V2.Sail.CASStage.Proofs
