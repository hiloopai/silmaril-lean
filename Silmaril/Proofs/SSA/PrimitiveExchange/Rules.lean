module

public import Silmaril.SSA.PrimitiveExchange.Defs
import Silmaril.Proofs.SSA.PrimitiveExchange.Model
import Silmaril.Proofs.SSA.PrimitiveExchange.Havoc
import Silmaril.Proofs.SSA.PrimitiveExchange.Heap
import Silmaril.Proofs.SSA.PrimitiveExchange.Swap

public section

namespace SSA.PrimitiveExchange.Proofs

open Nom Ref SepAlg

variable {Γ : Ctx sig} {z : sig.LTy} {L : LTyR model Γ z} {P Q : Assn model Γ} {k : Op}

theorem rules_valid (L : LTyR model Γ z) (r s : RTm model Γ z .reg) (P : Assn model Γ)
    (h : specs.ax L r s P) : EqReg L r s P := by
  obtain ⟨rule, ht⟩ := h
  have ha : AgreeReg r s P := by
    cases rule with
    | commute v u t => exact (commute v u t ht).2.2
    | read v u t => exact read_eq v u t
    | unitStep h v => exact unit_step h v _
    | allocWrite v u a t => exact alloc_write v u a t
    | allocFree v => exact alloc_free v _
    | allocNew v t => exact alloc_inhale v t
    | freeExhale v t => exact free_exhale v t
    | writeRefill v t => exact write_refill v t
    | readObserve v t => exact read_observe v t
    | havocEmp => exact havoc_emp _
    | commuteHavoc hd v e h t => exact commute_havoc hd v e h t
    | havocPast hd v h t => exact havoc_past hd v h t
  exact ⟨validReg_none_iff.mpr ht, validReg_none_iff.mpr (fun γ => (ht γ).of_agree (ha γ)), ha⟩

end SSA.PrimitiveExchange.Proofs
