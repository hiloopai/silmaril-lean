module

public import Silmaril.SSA.BaseInsertion.Signature.ActionRules
public import Silmaril.SSA.LocalOutcomes.Typing.Defs
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Machine
import Silmaril.SSA.ResourceLaws.Rules.Thms
import Silmaril.SSA.LocalOutcomes.Examples.Thms

/-!
# The additional instruction is local and never frees

For Neel Krishnaswami's (I5) and (I9), use the exact primitive steps.
The weak postcondition of the extra action does not change these steps.
-/

public section

namespace SSA.BaseInsertion.Signature.Proofs

open Nom Ref ResourceLaws

variable {N : Type} [DecidableEq N] [Infinite N]

theorem localActions : LocalOutcomes.I9 (specs N) := by
  intro f a b w hw
  cases f with
  | builtin g => exact LocalOutcomes.standard_i9 (sg := Std.specs N) Std.specs_valid g a b w hw
  | reserve => exact LocalOutcomes.standard_i9 (sg := Std.specs N) Std.specs_valid .alloc a b w hw

private theorem fit (f : Op) (hf : f.impl ≠ .free) (v : (model N).ty (sig.esrc f)) :
    ReflectsFit (model N) ⟨.inl f, v⟩ := by
  intro w B x u hx q z hj
  apply standard_fit f.impl v hf (w := w) (B := B) (x := x) (u := u) _ hj
  obtain ⟨O, ho, h, hb⟩ := Machine.exits_op_iff.mp hx
  refine Machine.exits_op_iff.mpr ⟨O, ho, h, hb.1, ?_, hb.2.2⟩
  rw [ActSig.supp_act] at hb ⊢
  exact hb.2.1

theorem havoc_agree {Γ : Ctx sig} {k : sig.LTy} {P : Assn (model N) Γ}
    {r s : RTm (model N) Γ k .reg} (h : HavocRule P r s) : AgreeReg r s P := by
  cases h with
  | commute f _ v e r hf hq hp =>
    exact exchange_op equivariant noInvent Heap.w1 localActions (valid f) hq v e (fun _ => fit f hf _) hp r
  | past f _ v e r hq hp =>
    exact past_op equivariant noInvent Heap.w1 Std.w2 localActions (valid f) hq v e hp r

theorem havoc_valid {Γ : Ctx sig} {k : sig.LTy} {P : Assn (model N) Γ}
    {L : LTyR (model N) Γ k} {r s : RTm (model N) Γ k .reg}
    (h : HavocRule P r s) (hr : TypReg L r P) : EqReg L r s P :=
  (typed_agreement (havoc_agree h)).mpr (.inl hr)

end SSA.BaseInsertion.Signature.Proofs
