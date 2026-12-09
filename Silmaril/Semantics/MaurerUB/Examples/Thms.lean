module

public import Silmaril.Semantics.MaurerUB.Examples.Defs
public import Silmaril.Semantics.MaurerUB.Refinement.Thms
public import Silmaril.Semantics.MaurerUB.Sink.Thms

/-! Regression witnesses for UB, a recoverable error, aliases and masking. -/

public section

namespace Silmaril.Semantics.MaurerUB.Examples

open Action

theorem signal_fault : machine.step signal ok = some fault := rfl

theorem signal_reply : machine.reply signal ok = some false :=
  (machine.reply_eq_iff ..).mpr ⟨fault, rfl, rfl⟩

theorem alias_reply : machine.reply signalAndCheckError ok = some true :=
  (machine.reply_eq_iff ..).mpr ⟨fault, rfl, rfl⟩

theorem recover_fault : machine.run [signal, clear] ok = some ok := rfl

theorem undefined_clear : machine.reply clear ok = none := rfl

theorem no_recovery_from_ub (w : List machine.A) :
    machine.run (clear :: w) ok = none ∧ machine.replies (clear :: w) ok = none :=
  machine.ub_append (v := [clear]) (s := ok) rfl w

theorem request_satisfied : MaurerWP.Satisfies machine.step request :=
  fun _ => ⟨fault, rfl, rfl⟩

/-- The unused alias is defined in the least operation model. -/
theorem least_alias : (machine.least request).step signalAndCheckError ok = some fault := by
  obtain ⟨t, e, rfl⟩ := machine.least_satisfies request request_satisfied ()
  exact (MaurerWP.run_singleton _ _ _).symm.trans e

/-- An independently masked action table need not come from any operation table. -/
theorem independent_mask_incoherent :
    ¬machine.Coherent (MaurerWP.mask machine.step (· = signal)) := by
  intro h
  have e := congrFun (h signal signalAndCheckError rfl) ok
  simp [MaurerWP.mask, MaurerWP.restrict, signal_fault] at e

theorem distinct_before_mask : computer.step Op.signal ≠ computer.step Op.clear :=
  fun h => Option.some_ne_none fault (congrFun h ok)

/-- The identities persist even when their masked functions agree everywhere. -/
theorem collision :
    let C := computer.mask (fun _ => False)
    (Op.signal : C.Op) ≠ Op.clear ∧ C.step Op.signal = C.step Op.clear := by
  refine ⟨(by intro h; cases h), funext fun s => ?_⟩
  simp [Computer.mask, Computer.restrict, Computer.withStep, MaurerWP.restrict]

theorem aliases_visible : ¬machine.interpret.Faithful := by
  intro h
  have e := machine.interpret_faithful_iff.mp h signal signalAndCheckError ok fault rfl rfl
  cases e

/-- Masking the aliases everywhere hides them from successful paths only. -/
theorem aliases_hidden : (machine.withStep fun _ _ => none).interpret.Faithful :=
  ((machine.withStep fun _ _ => none).interpret_faithful_iff).mpr
    (fun _ _ _ _ h => by cases h)

theorem aliases_visible_at_sink : ¬(machine.withStep fun _ _ => none).interpretSink.Faithful := by
  intro h
  have inj := ((machine.withStep fun _ _ => none).interpretSink_faithful_iff).mp h
  cases inj (a₁ := signal) (a₂ := signalAndCheckError) rfl

end Silmaril.Semantics.MaurerUB.Examples
