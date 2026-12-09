module

public import Silmaril.Wasm.Wax.Full.Compile.Emit.Defs

public section

/-! # Checked emission: what a success establishes -/

namespace Silmaril.Wasm.Wax.Full

/-- `runChecks` succeeds exactly when every check succeeds. -/
theorem runChecks_ok_iff {m : Target.Module} {cs : List TargetCheck} :
    runChecks m cs = .ok () ↔ ∀ c ∈ cs, c.check m = .ok () := by
  induction cs with
  | nil => simp [runChecks]
  | cons c cs ih =>
    simp only [runChecks, List.mem_cons, forall_eq_or_imp]
    cases h : c.check m <;> simp [ih]

/-- A successful emission passed every supplied check on its payload, and its bytes are
the writer's. -/
theorem emit_ok {cs : List TargetCheck} {o : Target.Output} {e : Emitted}
    (h : emit cs o = .ok e) :
    (∀ c ∈ cs, c.check o.payload = .ok ()) ∧ e.output = o ∧
      Binary.outputBytes o = .ok e.wasm := by
  unfold emit at h
  split at h
  · cases h
  · rename_i hc
    split at h
    · cases h; exact ⟨runChecks_ok_iff.mp hc, rfl, by assumption⟩
    · cases h

end Silmaril.Wasm.Wax.Full
