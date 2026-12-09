module

public import Silmaril.Cerberus.Bmc.BaseWitness.Defs
import Silmaril.Cerberus.Bmc.Cat.Closure.Thms

@[expose] public section

namespace Silmaril.Cerberus.Bmc.BaseWitness

open Cat Preexec PreexecCat

variable {n : Nat}

theorem rf_iff (w : Witness n) (a b : Fin n) :
    w.rf a b = true ↔ (w.kind b).isRead = true ∧ w.rfInv b = a := by
  simp [Witness.rf]

theorem co_iff (w : Witness n) (a b : Fin n) :
    w.co a b = true ↔ w.clock a < w.clock b ∧ (w.kind a).isWrite = true ∧
      (w.kind b).isWrite = true ∧ w.sameLoc a b = true := by
  simp [Witness.co, and_assoc]

theorem value_iff (f : ValueFacts n) (r s : Fin n) :
    f.check r s = true ↔ f.Allows r s := by
  cases h : f.integerRange r <;> simp [ValueFacts.check, ValueFacts.Allows,
    ValueFacts.unspecified, Bool.ite_eq_true_distrib, h]

theorem checkRead_iff (w : Witness n) (active : Fin n → Bool) (r : Fin n) :
    w.checkRead active r = true ↔ ((w.kind r).isRead = true ∧ active r = true →
      let s := w.rfInv r
      (w.kind s).isWrite = true ∧ w.sameLoc r s = true ∧ w.value.Allows r s ∧ active s = true) := by
  simp [Witness.checkRead, Decidable.imp_iff_not_or, value_iff, and_assoc, or_assoc]

theorem checkPair_iff (w : Witness n) (active : Fin n → Bool) (a b : Fin n) :
    w.checkPair active a b = true ↔ ((w.kind a).isWrite = true ∧ (w.kind b).isWrite = true ∧
      active a = true ∧ active b = true ∧ a ≠ b ∧ w.sameLoc a b = true →
      w.clock a ≠ w.clock b) := by
  simp [Witness.checkPair, Decidable.imp_iff_not_or, and_assoc, or_assoc]

theorem checkClock_iff (w : Witness n) (initial : Fin n → Bool) (a : Fin n) :
    w.checkClock initial a = true ↔ (if initial a then w.clock a = 0 else 0 < w.clock a) := by
  simp [Witness.checkClock, Bool.ite_eq_true_distrib]

theorem check_iff (w : Witness n) (active initial : Fin n → Bool) :
    w.check active initial = true ↔ w.Valid active initial := by
  simp [Witness.check, Witness.Valid, checkRead_iff, checkPair_iff, checkClock_iff, and_assoc]

theorem checkPreexec_iff {σ : Type} (p : Preexecution σ) (v : σ) (w : Witness (ids p).length) :
    checkPreexec p v w = true ↔
      w.Valid (fun a => activeB p v (actionId p a))
        (fun a => p.initialActions.any fun i => i.id == actionId p a) :=
  check_iff w _ _

theorem env_rf_iff (w : Witness n) (η : Env n) (a b : Fin n) :
    (w.extendEnv η).baseRel .rf a b = true ↔ (w.kind b).isRead = true ∧ w.rfInv b = a :=
  rf_iff w a b

theorem env_rfInv_iff (w : Witness n) (η : Env n) (r s : Fin n) :
    (w.extendEnv η).baseRel .rfInv r s = true ↔ (w.kind r).isRead = true ∧ w.rfInv r = s :=
  rf_iff w s r

theorem env_co_iff (w : Witness n) (η : Env n) (a b : Fin n) :
    (w.extendEnv η).baseRel .co a b = true ↔ w.clock a < w.clock b ∧ (w.kind a).isWrite = true ∧
      (w.kind b).isWrite = true ∧ w.sameLoc a b = true :=
  co_iff w a b

end Silmaril.Cerberus.Bmc.BaseWitness
