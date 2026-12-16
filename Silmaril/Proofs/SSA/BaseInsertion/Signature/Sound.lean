module

public import Silmaril.Proofs.SSA.BaseInsertion.Signature.Inferences
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Havoc
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Heap
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Machine
import Silmaril.SSA.RuleCorrespondence.Control

/-!
# Soundness on both the original and redirected programs

Every application of a heap equation is justified twice, using the two
endpoint typings in each interpretation. No premise about redirected
endpoints occurs in the inference system.
-/

public section
noncomputable section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {j : Judg (model N) (effects N)}

theorem ofDer (h : Der (specs N) (effects N) j) : WithHeap j :=
  induction_step (fun _ _ _ hs => .infer hs (fun _ a => a.2)) (toOn h)

theorem ofHeap (d : WithHeap j) : WithActions j := by
  induction d with
  | infer s _ ih => exact .infer s ih
  | heap h _ _ hr hs => exact .equation (.inl h) hr hs

private theorem rich_sound (h : Der (rich N) (effects N) j) : j.Valid :=
  Der.sound (Sg := rich N) equivariant noInvent Heap.w1 Std.w2 valid (fun _ _ _ _ h => h) h

private theorem lift_equation {Γ : Ctx sig} {k : sig.LTy} {L : LTyR (model N) Γ k}
    {P : Assn (model N) Γ} {r s : RTm (model N) Γ k .reg} {a b : Fx}
    (h : HeapRule P r s ∨ HavocRule P r s)
    (hr : Der (rich N) (effects N) (.reg .part L r P a))
    (hs : Der (rich N) (effects N) (.reg .part L s P b)) :
    Der (rich N) (effects N) (.eqReg L r s P) := by
  have hx : (rich N).ax L r s P := h.elim
    (fun he => heap_valid he (ValidReg.typ (rich_sound hr)) (ValidReg.typ (rich_sound hs)))
    (fun he => havoc_valid he (ValidReg.typ (rich_sound hr)))
  have e := Der.ax (Sg := rich N) (𝓔 := effects N) (Subst.id Γ) Assn.emp hx
  simpa only [LTyR.substS_id, Assn.substS_id, RuleCorrespondence.subst_identity, Std.star_emp, LTyR.star_emp] using e

theorem both (h : WithActions j) : Both j := by
  induction h with
  | infer hs _ ih =>
    exact ⟨lift_step (step_mono (fun i d => (ih i d).original) hs), red_step (step_mono ih hs)⟩
  | equation h _ _ hr hs =>
    exact ⟨lift_equation h hr.original hs.original,
      fun x => lift_equation (h.imp (fun e => heap_redirect e x) (fun e => havoc_redirect e x))
        (hr.changed x) (hs.changed x)⟩

theorem withActions_sound (h : WithActions j) : j.Valid := rich_sound (both h).original

theorem withHeap_sound (h : WithHeap j) : j.Valid := withActions_sound (ofHeap h)

theorem red_sound (h : WithActions j) (x : Var (ctx j) loc) : (redirected j x).Valid :=
  rich_sound ((both h).changed x)

end SSA.BaseInsertion.Signature.Proofs
