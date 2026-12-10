module

public import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Defs
import Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Operational.Thms
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Thms
import Silmaril.Cerberus.Core.MemoryTrace.Thms

public section
namespace Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Proofs

open Core Core.Dynamics Core.MemoryTrace GlobalScalarInit Silmaril.Logic.Smt

variable (p : Profile Unit) (file : Program) (labels : Labels) (m : Mem.Concrete.State)

private theorem silent {file : Program} {labels : Labels} {m : Mem.Concrete.State}
    {c : Control} {k : List Frame} {t : State} (next : Control) (stack : List Frame)
    (h : requestAux file labels m c k false = .next next stack) (plain : Interleave.Plain next)
    (rest : Local file labels false ⟨next, stack, m⟩ [] t) :
    Local file labels false ⟨c, k, m⟩ [] t :=
  .head (.next h plain) rest

theorem select (env : Env) (stack : List Frame) (flag : Sym) (ann : List Annot)
    (yes no : EE) (b : Bool) (hf : env.lookup flag = some (boolean b)) :
    Local file labels false
      ⟨.effectExpr (.mk [] (.if_ (.mk ann () (.sym flag)) yes no)) env, stack, m⟩ []
      ⟨.effectExpr (if b then yes else no) env, stack, m⟩ := by
  refine silent (.pureExpr (.mk ann () (.sym flag)) env) (.effectIf yes no env :: stack) ?_ ?_ ?_
  · simp [requestAux, awaitsScheduling]
  · simp [Interleave.Plain]
  refine silent (.value (boolean b)) (.effectIf yes no env :: stack) ?_ ?_ ?_
  · simp [requestAux, awaitsScheduling, hf]
  · simp [Interleave.Plain]
  refine silent (.effectExpr (if b then yes else no) env) stack ?_ ?_ .refl
  · cases b <;> simp [requestAux, awaitsScheduling, boolean]
  · simp [Interleave.Plain]

private def load : EE := .mk [] (.action (.mk .pos (.mk p.loc () (.load
  (.mk [] () (.val (.ctype intTy))) (.mk p.ptrAnn () (.sym p.ptr)) .na))))

private def alternative : EE := .mk [] (.pure (.mk [] () (.val (.loaded (.unspecified intTy)))))

-- The two arm expressions are fixed by definitional reduction of the
-- entire erased source at entry. The guard lookup comes from the final insert.
private theorem branch (b : Bool) : Local file labels false (entry p b m) []
    ⟨.effectExpr (if b then load p else alternative) (p.env b), [], m⟩ :=
  select file labels m (p.env b) [] p.flag p.guardAnn (load p) alternative b (Map.lookup_insert _ _ _)

theorem ready : Local file labels false (entry p true m) []
    ((IntSlot.Op.read.ready p.input.allocation p.input.base.index [] []).at m) := by
  have hp : (p.env true).lookup p.ptr =
      some (.object (.pointer (.allocated p.input.allocation p.input.base.index))) := by
    have eq := congrArg (fun key => Finmap.lookup key (p.env true)) p.same
    exact eq.trans ((Map.lookup_insert_of_key_ne _ _ p.distinct).trans (Map.lookup_insert _ _ _))
  let ty : PE := .mk [] () (.val (.ctype intTy))
  let ptr : PE := .mk p.ptrAnn () (.sym p.ptr)
  let k : List Frame := [.arguments (.memory .load) [] [ptr] (p.env true)]
  let k' : List Frame := [.arguments (.memory .load) [.ctype intTy] [] (p.env true)]
  refine (branch p file labels m true).thenSilent ?_
  change Local file labels false ⟨.effectExpr (load p) (p.env true), [], m⟩ [] _
  refine silent (.pureExpr ty (p.env true)) k ?_ ?_ ?_
  · simp [load, requestAux, awaitsScheduling, arguments, k, ty, ptr]
  · simp [Interleave.Plain]
  refine silent (.value (.ctype intTy)) k ?_ ?_ ?_
  · simp [ty, requestAux, awaitsScheduling, runtimeValue]
  · simp [Interleave.Plain]
  refine silent (.pureExpr ptr (p.env true)) k' ?_ ?_ ?_
  · simp [k, k', requestAux, awaitsScheduling]
  · simp [Interleave.Plain]
  let v : Dynamics.Val := .object (.pointer (.allocated p.input.allocation p.input.base.index))
  refine silent (.value v) k' ?_ ?_ ?_
  · simp [ptr, v, requestAux, awaitsScheduling, hp]
  · simp [Interleave.Plain]
  refine silent (.apply (.memory .load) [.ctype intTy, v]) [] ?_ ?_ .refl
  · simp [k', requestAux, awaitsScheduling]
  · simp [Interleave.Plain]

theorem inactive : Run file labels (entry p false m) [] ⟨.value (.loaded (.unspecified intTy)), [], m⟩ := by
  apply Local.sound
  refine (branch p file labels m false).thenSilent ?_
  change Local file labels false ⟨.effectExpr alternative (p.env false), [], m⟩ [] _
  let k : List Frame := [.diagnosticLocation m.currentLocation]
  refine silent (.pureExpr (.mk [] () (.val (.loaded (.unspecified intTy)))) (p.env false)) k ?_ ?_ ?_
  · simp [alternative, k, requestAux, awaitsScheduling]
  · simp [Interleave.Plain]
  refine silent (.value (.loaded (.unspecified intTy))) k ?_ ?_ ?_
  · simp [requestAux, awaitsScheduling, runtimeValue, runtimeLoaded]
  · simp [Interleave.Plain]
  refine silent (.value (.loaded (.unspecified intTy))) [] ?_ ?_ .refl
  · simp [k, requestAux, awaitsScheduling]
  · simp [Interleave.Plain]

-- Op.step supplies the labeled step. Compare its request with loadReady
-- to identify the entire output memory, including the last-used allocation.
private theorem load_memory {s t : State}
    (h : MemoryTrace.Step file labels false s (some "Load") t) :
    request file labels s = .memory "Load" t.memory t.control t.stack := by
  cases h with
  | memory req =>
    unfold request
    simp only [req]

theorem active (slot : Slot p m) :
    Run file labels (entry p true m) ["Load"] (result p true p.input.specifiedInteger m) ∧
    Slot p {m with lastUsed := some p.input.allocation} := by
  obtain ⟨m', step, held⟩ := IntSlot.Op.read.step (file := file) (labels := labels) [] [] slot
  have mem : m' = {m with lastUsed := some p.input.allocation} := by
    have actual := load_memory file labels step
    have expected := TypedBranch.loadReady file labels [] [] slot
    have eq := actual.symm.trans expected
    exact (Request.memory.inj eq).2.1
  subst m'
  exact ⟨((ready p file labels m).tail step).sound, held⟩

theorem agreement {z : Int} {b : Bool} {ρ : Model} (hm : p.atInput z b ρ)
    (slot : b = true → Slot p m) :
    (∃ hr : @WitnessSmt.InRange 2 ρ, Initialized.Outcome p z b ρ (WitnessSmt.decode ρ hr)) ∧
    Run file labels (entry p b m) (if b then ["Load"] else []) (result p b z m) := by
  obtain ⟨hr, out⟩ := outcome p hm
  refine ⟨⟨hr, out⟩, ?_⟩
  cases b
  · exact inactive p file labels m
  · rw [(out.selected rfl).2]
    exact (active p file labels m (slot rfl)).1

theorem active_witness (slot : Slot p m) (width : p.target.bytes = 4) :
    (∀ i : Fin 2, p.spans i = ⟨p.input.base, ⟨p.input.base.index + 3⟩⟩) ∧
    ∃ ρ, p.atInput p.input.specifiedInteger true ρ ∧ SourceFacts p file 1 true ρ ∧
      ∃ hr : @WitnessSmt.InRange 2 ρ, WitnessSmt.decode ρ hr = choices ∧
        Initialized.Outcome p p.input.specifiedInteger true ρ (WitnessSmt.decode ρ hr) ∧
        Run file labels (entry p true m) ["Load"] (result p true p.input.specifiedInteger m) := by
  obtain ⟨ρ, hm, src, hr, hw, out⟩ := Initialized.active_witness p file 0
  refine ⟨?_, ρ, hm, src, hr, hw, out, (active p file labels m slot).1⟩
  intro i
  match i with
  | 0 =>
    change SameLoc.Span.mk p.input.base ⟨p.input.base.index + ↑p.input.byteSize - 1⟩ = _
    rw [← p.width, width, Int.add_sub_assoc]
    rfl
  | 1 =>
    change SameLoc.Span.mk p.input.base ⟨p.input.base.index + (↑p.target.bytes - 1)⟩ = _
    rw [width]
    rfl

end Silmaril.Cerberus.Bmc.CoreBoolSpine.Effectful.SelectedRead.Initialized.Operational.Proofs
