module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Limits.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Ready
public import Silmaril.Wasm.Execution.ForthEngine.Session.Adequacy
public import Silmaril.Wasm.Execution.ForthEngine.Step.Execution.Thms
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Build.Limits.Store
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Build.Limits.Grant
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Build.Limits.Push

/-! # Physical allocation limits after repeated use of a resident module -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module

open Core Numerics SingleThreaded SingleThreaded.Det

/-- Any valid extension of the allocated store retains the declared maximum,
even if the current minimum and bytes have changed. -/
theorem Allocated.pageLimit {H : Type} {s t u : Store H} {inst : ModuleInst} {as : List Nat}
    {ws : Words.Table} {fs : Bodies} {x : Extra} (al : Allocated s t inst as ws fs x)
    (hw : x.maxPages.getD 65536 ≤ 65536) (ok : StoreOk u) (ext : Extend t u) :
    ∃ mi, inst.mems = [s.mems.length] ∧ u.mems[s.mems.length]? = some mi ∧ PageLimit mi x.maxPages :=
  Proofs.allocated_limit al hw ok ext

theorem limit_of_extend {H : Type} {P : Numerics.Profile} {host : HostSemantics H} {s t : Store H}
    {as : List Nat} {v : Entry.Ready H} {b : Bounds} {ws : Words.Table} {reg : Bool}
    {cap : Option Nat} {m : Wasm.Module} (hb : build b ws reg cap = .ok m)
    (hv : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ v)
    (ok : StoreOk t) (ext : Extend v.store t) :
    ∃ mi, v.instance_.mems = [s.mems.length] ∧ t.mems[s.mems.length]? = some mi ∧ PageLimit mi cap :=
  Proofs.limit_of_extend hb hv ok ext

variable {H : Type} {P : Profile} {ma : Nat} {mi : MemInst} {i : Cell} {out : Option MemInst}
  {cap : Option Nat} {b : Bounds} {im : Image} {s t u : Store H} {ws : Words.Table}
  {reg : Bool} {as : List Nat} {m : Wasm.Module} {v : Entry.Ready H}
  {o : GrowOracle} {qs : List Session.Request} {rs : List Session.Reply} {r : Session.Reply}

theorem limit_after_run (hb : build b ws reg cap = .ok m)
    (load : Session.Loaded P noHost ⟨s, m, as.map .func⟩ v)
    (run : Session.Run (Session.Call P noHost v.instance_) v.store qs t rs) :
    ∃ mi, v.instance_.mems = [s.mems.length] ∧ t.mems[s.mems.length]? = some mi ∧ PageLimit mi cap := by
  obtain ⟨ok, ext⟩ := run.preserves_noHost load.after
  exact limit_of_extend hb load.initialized ok ext

/-- Refusal is possible only if more pages are needed. -/
theorem PageLimit.refusal_iff (h : PageLimit mi cap) (hi : i < maxSlots) :
    Room.Grant P ma mi i none ↔ mi.pages < Room.required i ∧
      (P.growMayFail .memory ma mi.pages (Room.required i - mi.pages) ∨
        cap.getD 65536 < Room.required i) :=
  Proofs.refusal_iff h hi

/-- Exceeding the cap forces refusal even with nondeterministic growth. -/
theorem PageLimit.over_limit (h : PageLimit mi cap) (hi : i < maxSlots)
    (full : cap.getD 65536 < Room.required i) :
    Room.Grant P ma mi i out ↔ out = none :=
  Proofs.over_limit h hi full

/-- Every ordinary commit over the cap leaves the memory and image unchanged. -/
theorem PageLimit.commit_over_limit (h : PageLimit mi cap) (hi : i < maxSlots)
    (full : cap.getD 65536 < Room.required i)
    {writes : List (Loc × Cell)} {im next : Image} {mem : MemInst} {st : Status} :
    Step.Effect P ma mi im (.commit (some i) writes) mem next st ↔
      mem = mi ∧ next = im ∧ st = .allocation :=
  Proofs.commit_over_limit h hi full

/-- At the boundary, the logical data guard has priority. This statement
concerns the real named export and the entire post-call store. -/
theorem push_after_run (hb : build b ws reg cap = .ok m)
    (load : Session.Loaded (profile o) noHost ⟨s, m, as.map .func⟩ v)
    (run : Session.Run (Session.Call (profile o) noHost v.instance_) v.store qs t rs)
    (ht : t.mems[s.mems.length]? = some mi) (hr : Memory.Rep mi im)
    (full : b.data ≤ im (.hdr .sp) ∨ cap.getD 65536 < Room.required (im (.hdr .sp))) (x : Cell) :
    Session.Call (profile o) noHost v.instance_ t ⟨"push", [.i32 x]⟩ u r ↔ u = t ∧
      r = .done (.values [.i32 (if im (.hdr .sp) < b.data then Status.allocation else .dataLimit).code]) :=
  Proofs.push_after_run hb load run ht hr full x

example (h : PageLimit mi (some 1)) : Room.Grant P ma mi 4095 out ↔ out = none :=
  h.over_limit (by decide) (by decide)

example (h : PageLimit mi (some 1)) : Room.Grant P ma mi 4094 (some mi) :=
  .enough h.positive

end Silmaril.Wasm.Execution.ForthEngine.Module
