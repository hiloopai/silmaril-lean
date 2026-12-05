module

public import Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context.Run
public import Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context.Machine
public import Silmaril.Elf.Corpus.SqliteGlobalVersion.Thms
public import Silmaril.Elf.Corpus.SqliteGlobalVersion.Source.Elaboration.Thms

/-! # The contextual obligation of `sqlite3_libversion`

`prepare_eq` decides `Initialization.prepare` from the forced initializer run,
and `Run.runs` gives the getter's safety and final state for every payload. The
machine side is `Machine.returns`, and `Machine.witness` gives every payload a
joint entry. The elaboration fact unpacks `actual`, and `cbv` checks that the
function information is recorded under the procedure's own symbol.
-/

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context

open Silmaril.Project.CompilesTo (forcedRun forcedRun_sound safe_of_forced)
open Silmaril.Proofs.Elf.Corpus.SqliteBuildQueries.Context (forcedSteps forcedSteps_reaches)
open Silmaril.Elf.Corpus.SqliteGlobalVersion
open Silmaril.Cerberus Silmaril.Cerberus.Core Silmaril.Cerberus.Core.Dynamics

attribute [local cbv_eval] Silmaril.Cerberus.Elaboration.Expressions.expression.eq_def
attribute [local cbv_eval] List.mergeSort_pair List.mergeSort_nil List.mergeSort_singleton

/-- The run of the actual elaboration. -/
theorem run_eq_core : Source.inputs.run Source.ail = .ok Source.Elaboration.core := by
  have success := Source.Elaboration.succeeds
  cases h : Source.inputs.run Source.ail with
  | error error =>
    rw [h] at success
    change false = true at success
    contradiction
  | ok bindings =>
    simp only [Source.Elaboration.core, h]
    rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
set_option cbv.maxSteps 16000000 in
/-- The global is a seven-byte, byte-aligned `char` array. -/
theorem layout :
    match Mem.Concrete.typeLayout 64 Source.Elaboration.core.toFile.tagDefs actual.2.1 with
    | .ok l => l.size = 7 ∧ l.align = 1
    | .error _ => False := by
  -- `cbv` leaves the sizes equal up to the integer literal's form.
  cbv
  exact ⟨rfl, rfl⟩

/-- **`prepare` enters the getter in the initialized memory.** -/
theorem prepare_eq (p : Initialization.Payload) {h : State}
    (hH : forcedRun Source.Elaboration.core.toFile ∅ 2000 (initEntry p) = some h)
    (hc : h.control = .halt (.defined (.object (.pointer (.allocated 1 (globalAddress : Int)))))) :
    Initialization.prepare p = .ok (getterEntry h.memory) := by
  obtain ⟨hfin, o, ho, hend⟩ := run_of_forced 2000 _ _ hH
  rw [hc] at ho
  cases ho
  have hl := layout
  unfold Initialization.prepare
  split at hl
  · rename_i l hlay
    obtain ⟨hsize, halign⟩ := hl
    simp only [initEntry] at hend hfin
    simp only [hlay, Except.mapError, bind, Except.bind, hend, hfin]
    simp [hsize, halign, getterEntry, globalAddress, pure, Except.pure]
  · cases hl

/-- **The source side for every payload**: `prepare` enters the getter in the
initialized memory, the entry is safe, and the run reaches a final state with
the pointer to the global and the entry memory but for the current location. -/
theorem source (p : Initialization.Payload) : ∃ h : State,
    Initialization.prepare p = .ok (getterEntry h.memory) ∧
    (Source.Elaboration.function.source []).Safe (getterEntry h.memory) ∧
    ∃ u, Relation.ReflTransGen (Source.Elaboration.function.source []).step
        (getterEntry h.memory) u ∧
      u.control = .value (.loaded (.specified (.pointer (.allocated 1 (globalAddress : Int))))) ∧
      u.stack = [.procedureReturn Source.Elaboration.function.bodyLabels] ∧
      Context.memoryUnchanged h.memory u.memory := by
  have hr := runs p
  split at hr
  · rename_i h hH
    obtain ⟨hc, hdef, hfin⟩ := hr
    refine ⟨h, prepare_eq p hH hc, ?_, ?_⟩
    · unfold endsDefined at hdef
      split at hdef
      · rename_i g hrun
        split at hdef
        · rename_i v hv
          exact safe_of_forced (F := ⟨_, Source.Elaboration.function, 0, [], 0, []⟩)
            (forcedRun_sound _ _ _ hrun).1 hv
        · cases hdef
      · cases hdef
    · split at hfin
      · rename_i u hu
        obtain ⟨uc, us, um⟩ := hfin
        exact ⟨u, forcedSteps_reaches 29 hu, uc, us, um⟩
      · cases hfin
  · cases hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
set_option cbv.maxSteps 16000000 in
/-- The elaborated file records the procedure's function information under its
own symbol. -/
theorem funInfo_symbol :
    match Silmaril.Project.Shapes.C.procedureNamed Source.Elaboration.core "sqlite3_libversion" with
    | some (sym, _) =>
      (Source.Elaboration.core.funInfo.find? fun e => e.1.key == sym.key).map Prod.fst = some sym
    | none => False := by
  cbv

/-- `sqlite3_libversion` elaborates to `Source.Elaboration.function`. -/
theorem elaborates :
    Silmaril.Project.Shapes.C.ElaboratesWith Source.inputs Source.ail "sqlite3_libversion"
      Source.Elaboration.function := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp Source.Elaboration.actual_exists
  have hbody : Source.Elaboration.function.body = b.2.2.2 := by
    simp [Source.Elaboration.function, hb]
  refine ⟨Source.Elaboration.core, run_eq_core, rfl, ?_⟩
  rw [hbody]
  have hsym := funInfo_symbol
  unfold Source.Elaboration.actual at hb
  cases hp : Silmaril.Project.Shapes.C.procedureNamed Source.Elaboration.core
      "sqlite3_libversion" with
  | none =>
    rw [hp] at hb
    cases hb
  | some q =>
    obtain ⟨sym, decl⟩ := q
    rw [hp] at hb hsym
    simp only at hsym
    simp only [Option.bind_eq_bind, Option.bind_some] at hb
    split at hb
    · rename_i _ symbol loc marker body heq
      obtain ⟨hs, hd⟩ := Prod.mk.inj heq
      subst hs hd
      cases hf : List.find? (fun entry => entry.1.key == sym.key)
          Source.Elaboration.core.funInfo with
      | none =>
        rw [hf] at hb
        cases hb
      | some e =>
        obtain ⟨sym', info⟩ := e
        rw [hf] at hb hsym
        simp only [Option.map_some, Option.some.injEq] at hsym
        subst hsym
        simp only [Option.bind_some] at hb
        split at hb
        · split at hb
          · rename_i hcond
            split at hb
            · split at hb
              · simp only [pure, Option.some.injEq] at hb
                subst hb
                simp only [Bool.and_eq_true, List.isEmpty_iff, Bool.not_eq_true'] at hcond
                exact ⟨sym', loc, marker, _, rfl, info, hf,
                  by simp [Source.Elaboration.function, hcond.1.1]⟩
              · cases hb
            · cases hb
          · simp at hb
        · cases hb
    · cases hb

/-- **The contextual obligation**: every payload has a joint entry, every joint
entry is safe, and the machine reaches one first return with the ABI restored,
memory unchanged and the global's address in RAX, while the Core run returns the
pointer to the global and leaves the memory unchanged but for the current
location. -/
theorem obligation :
    Silmaril.Project.Shapes.Contextual.Obligation Source.Elaboration.function
      Silmaril.X86.Open.isa Context.placement Context.context := by
  refine ⟨fun p => ?_, fun p s m ⟨hs, hm, _⟩ => ?_, fun c hc => (by cases hc),
    fun p s m ⟨hs, hm, hrel, hl, habi⟩ => ?_⟩
  · obtain ⟨h, hprep, -, -⟩ := source p
    exact ⟨getterEntry h.memory, witness p, hprep, witness_machineEntry p,
      witness_related p _, trivial, witness_abi p⟩
  · obtain ⟨h, hprep, hsafe, -⟩ := source p
    have hs' : Initialization.prepare p = .ok s := hs
    rw [hprep] at hs'
    cases hs'
    obtain ⟨call, -⟩ := hm
    exact ⟨call.entered, hsafe⟩
  · obtain ⟨h, hprep, -, u, hu, uc, us, um⟩ := source p
    have hs' : Initialization.prepare p = .ok s := hs
    rw [hprep] at hs'
    cases hs'
    obtain ⟨call, -⟩ := hm
    obtain ⟨slot, -⟩ := hrel
    obtain ⟨t, first, abiRet, hmem, hrax⟩ := returns call habi slot
    refine ⟨⟨t, first⟩, fun t' first' => ?_⟩
    obtain rfl : t = t' := Silmaril.X86.FnContract.firstReturn_unique first first'
    refine ⟨abiRet, ?_, u, _, hu, ⟨uc, us⟩, ?_⟩
    · show m.memory.WritesWithin t.memory _
      rw [hmem]
      exact Silmaril.Process.Memory.WritesWithin.refl _ _
    · refine Prod.ext ?_ (eq_true um)
      change Context.returnedAddress
          (.loaded (.specified (.pointer (.allocated 1 (globalAddress : Int))))) =
        some ((t.core.read .rax).toNat : Int)
      rw [hrax]
      decide +kernel

/-- **The contextual statement of `sqlite3_libversion`**: the code bytes, the
version and relocation bytes in the shared object, the elaboration and the
obligation. -/
theorem holds : Silmaril.Elf.Corpus.SqliteGlobalVersion.Context.statement := by
  unfold Silmaril.Elf.Corpus.SqliteGlobalVersion.Context.statement
  exact ⟨function_at, global_file_bytes, relocation_file_bytes, elaborates, obligation⟩

end Silmaril.Proofs.Elf.Corpus.SqliteGlobalVersion.Context
